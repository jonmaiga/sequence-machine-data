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
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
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
import Seq.B001.C011
import Seq.B001.C013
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
# A279200: Number of square permutations of 2n things.

The programs for A279200, there is no canonical definition to state claims against.
-/

/-! ## A279200.P5409723814633312617

`A076409(n+1)*A122423(A161704(n))`
-/

namespace A279200.P5409723814633312617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076409 (n + 1) * A122423 (A161704 n).toNat

end

end A279200.P5409723814633312617

/-!
# A279201: Number of Wilf-equivalence classes of square permutations of 2n things that avoid 123.

The programs for A279201, there is no canonical definition to state claims against.
-/

/-! ## A279201.P12798125832917928069

`A038722(∑[A236962(n+1)])`
-/

namespace A279201.P12798125832917928069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236962 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A279201.P12798125832917928069

/-!
# A279202: Number of Wilf-equivalence classes of square permutations of 2n things that avoid 132.

The programs for A279202, there is no canonical definition to state claims against.
-/

/-! ## A279202.P4231323040197170751

`A299167(∑[A219644(n)])+A055861(n)`
-/

namespace A279202.P4231323040197170751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219644 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299167 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A055861 n

end

end A279202.P4231323040197170751

/-!
# A279203: Number of square permutations of 2n things modulo the operations of mirror image, complement, and inverse.

The programs for A279203, there is no canonical definition to state claims against.
-/

/-! ## A279203.P11640933414351878202

`A257019(A144004(n))-2`
-/

namespace A279203.P11640933414351878202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257019 (A144004 n).toNat - 2

end

end A279203.P11640933414351878202

/-!
# A279204: Numbers whose decimal expansion is a concatenation of 4 consecutive increasing nonnegative numbers.

The programs for A279204, there is no canonical definition to state claims against.
-/

/-! ## A279204.P4769970859870639623

`A360287(A020714(n+1))`
-/

namespace A279204.P4769970859870639623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360287 (A020714 (n + 1)).toNat

end

end A279204.P4769970859870639623

/-! ## A279204.P6764355583572381432

`A048794(15*2^n)`
-/

namespace A279204.P6764355583572381432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048794 (15 * 2 ^ n)

end

end A279204.P6764355583572381432

/-! ## A279204.P9793985389853349644

`A285807(A034856(n+2))`
-/

namespace A279204.P9793985389853349644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285807 (A034856 (n + 2)).toNat

end

end A279204.P9793985389853349644

/-!
# A279205: Length of second run of 1's in binary representation of Catalan(n).

The programs for A279205, there is no canonical definition to state claims against.
-/

/-! ## A279205.P969083039642100414

`A005087(or(A000046(n), A003056(n)))`
-/

namespace A279205.P969083039642100414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005087 (Int.lor (A000046 n) (A003056 n)).toNat

end

end A279205.P969083039642100414

/-! ## A279205.P15995491892130066718

`A102673(A025487(A008619(∑[n])))`
-/

namespace A279205.P15995491892130066718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102673 (A025487 (A008619 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat).toNat

end

end A279205.P15995491892130066718

/-! ## A279205.P6928873178438453405

`A065339(A000123(n)*A018819(n))`
-/

namespace A279205.P6928873178438453405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065339 (A000123 n * A018819 n).toNat

end

end A279205.P6928873178438453405

/-! ## A279205.P3761321256068756338

`A008578(A114923(n+1))%A340134(n+3)`
-/

namespace A279205.P3761321256068756338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008578 (A114923 (n + 1)).toNat) (A340134 (n + 3))

end

end A279205.P3761321256068756338

/-! ## A279205.P8621915278936145877

`A370942(A272934(n+2))`
-/

namespace A279205.P8621915278936145877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370942 (A272934 (n + 2)).toNat

end

end A279205.P8621915278936145877

/-!
# A279207: Number of analytic chord diagrams with n chords.

The programs for A279207, there is no canonical definition to state claims against.
-/

/-! ## A279207.P4414006631702710402

`∑[A027923(A155806(n))]`
-/

namespace A279207.P4414006631702710402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027923 (A155806 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279207.P4414006631702710402

/-! ## A279207.P3577958972403597481

`A005378(∑[∑[A211210(n)]])`
-/

namespace A279207.P3577958972403597481
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211210 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005378 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A279207.P3577958972403597481

/-!
# A279208: Number of analytic chord diagrams with n chords, up to symmetry.

The programs for A279208, there is no canonical definition to state claims against.
-/

/-! ## A279208.P14193373085060777950

`A032544(a(n-1))+n*a(n-1)` with `a(0)=1`
-/

namespace A279208.P14193373085060777950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A032544 (a (n - 1)).toNat + (n : ℤ) * a (n - 1)

end

end A279208.P14193373085060777950

/-! ## A279208.P4927203584647395855

`A247911(A159596(n))+n`
-/

namespace A279208.P4927203584647395855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247911 (A159596 n).toNat + (n : ℤ)

end

end A279208.P4927203584647395855

/-!
# A279209: Length of first run of 0's in binary expansion of n.

The programs for A279209, the canonical program `A279209.P393407883981076372` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279209 has offset 0).

The definition of A279209 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A279209.P307218153618053532

`A089309(A036044(n))`
-/

namespace A279209.P307218153618053532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (A036044 n).toNat

end

end A279209.P307218153618053532

namespace A279209

/-- `A089309(A036044(n))` -/
def P307218153618053532.Spec : Prop :=
  ∀ n, P307218153618053532.a n = A279209 n

end A279209

/-! ## A279209.P393407883981076372

`A090996(A035327(n))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A279209

/-- `A090996(A035327(n))` -/
def P393407883981076372.Spec : Prop :=
  ∀ n, P393407883981076372.a n = A279209 n

theorem P393407883981076372.correct : P393407883981076372.Spec := by
  intro n
  simp only [A279209]

end A279209

/-! ## A279209.P15835739115290846502

`A023416(n)-A023416(A005408(A087734(n)))`
-/

namespace A279209.P15835739115290846502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 n - A023416 (A005408 (A087734 n).toNat).toNat

end

end A279209.P15835739115290846502

namespace A279209

/-- `A023416(n)-A023416(A005408(A087734(n)))` -/
def P15835739115290846502.Spec : Prop :=
  ∀ n, P15835739115290846502.a n = A279209 n

end A279209

/-! ## A279209.P2040066196310506560

`A023416(A087734(A035327(n))+n)`
-/

namespace A279209.P2040066196310506560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A087734 (A035327 n).toNat + (n : ℤ)).toNat

end

end A279209.P2040066196310506560

namespace A279209

/-- `A023416(A087734(A035327(n))+n)` -/
def P2040066196310506560.Spec : Prop :=
  ∀ n, P2040066196310506560.a n = A279209 n

end A279209

/-! ## A279209.P5529983063233642897

`A000120(A342126(A035327(n))²)`
-/

namespace A279209.P5529983063233642897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A342126 (A035327 n).toNat ^ 2).toNat

end

end A279209.P5529983063233642897

namespace A279209

/-- `A000120(A342126(A035327(n))²)` -/
def P5529983063233642897.Spec : Prop :=
  ∀ n, P5529983063233642897.a n = A279209 n

end A279209

/-!
# A279210: Length of second run of 1's in binary expansion of n.

The programs for A279210, the canonical program `A279210.P556875708574037845` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279210 has offset 0).

The definition of A279210 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A279210.P556875708574037845

`A090996(A087734(n))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A279210

/-- `A090996(A087734(n))` -/
def P556875708574037845.Spec : Prop :=
  ∀ n, P556875708574037845.a n = A279210 n

theorem P556875708574037845.correct : P556875708574037845.Spec := by
  intro n
  simp only [A279210]

end A279210

/-! ## A279210.P11524137635257889155

`A089309(A342126(n-A342126(n)))`
-/

namespace A279210.P11524137635257889155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (A342126 ((n : ℤ) - A342126 n).toNat).toNat

end

end A279210.P11524137635257889155

namespace A279210

/-- `A089309(A342126(n-A342126(n)))` -/
def P11524137635257889155.Spec : Prop :=
  ∀ n, P11524137635257889155.a n = A279210 n

end A279210

/-! ## A279210.P8983366301418500043

`A089310(A030101(n))`
-/

namespace A279210.P8983366301418500043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089310 (A030101 n).toNat

end

end A279210.P8983366301418500043

namespace A279210

/-- `A089310(A030101(n))` -/
def P8983366301418500043.Spec : Prop :=
  ∀ n, P8983366301418500043.a n = A279210 n

end A279210

/-! ## A279210.P15528689437799019135

`A285097(A385889(n))`
-/

namespace A279210.P15528689437799019135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 (A385889 n).toNat

end

end A279210.P15528689437799019135

namespace A279210

/-- `A285097(A385889(n))` -/
def P15528689437799019135.Spec : Prop :=
  ∀ n, P15528689437799019135.a n = A279210 n

end A279210

/-! ## A279210.P12947974020065107177

`A000120(A342126(A087734(2*n)))`
-/

namespace A279210.P12947974020065107177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A342126 (A087734 (2 * n)).toNat).toNat

end

end A279210.P12947974020065107177

namespace A279210

/-- `A000120(A342126(A087734(2*n)))` -/
def P12947974020065107177.Spec : Prop :=
  ∀ n, P12947974020065107177.a n = A279210 n

end A279210

/-! ## A279210.P622215387069631668

`val(A057335(xor(n, floor(n/2))), 5)`
-/

namespace A279210.P622215387069631668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A057335 (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋).toNat).toNat 5

end

end A279210.P622215387069631668

namespace A279210

/-- `val(A057335(xor(n, floor(n/2))), 5)` -/
def P622215387069631668.Spec : Prop :=
  ∀ n, (P622215387069631668.a n : ℤ) = A279210 n

end A279210

/-! ## A279210.P3357812850189328991

`A279209(A080079(2*n+1))`
-/

namespace A279210.P3357812850189328991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279209 (A080079 (2 * n + 1)).toNat

end

end A279210.P3357812850189328991

namespace A279210

/-- `A279209(A080079(2*n+1))` -/
def P3357812850189328991.Spec : Prop :=
  ∀ n, P3357812850189328991.a n = A279210 n

end A279210

/-! ## A279210.P2738257538345300865

`A000120(A342126(A087734(n))²)`
-/

namespace A279210.P2738257538345300865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A342126 (A087734 n).toNat ^ 2).toNat

end

end A279210.P2738257538345300865

namespace A279210

/-- `A000120(A342126(A087734(n))²)` -/
def P2738257538345300865.Spec : Prop :=
  ∀ n, P2738257538345300865.a n = A279210 n

end A279210

/-!
# A279211: Fill an array by antidiagonals upwards; in the n-th cell, enter the number of earlier cells that can be seen from that cell.

The programs for A279211, the canonical program `A279211.P1571467183785403492` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279211 has offset 0).

The definition of A279211 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A279211.P1571467183785403492

`row(n)-col(n)+2*col(n)+min(row(n)-col(n), col(n))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279211

/-- `row(n)-col(n)+2*col(n)+min(row(n)-col(n), col(n))` -/
def P1571467183785403492.Spec : Prop :=
  ∀ n, P1571467183785403492.a n = A279211 n

theorem P1571467183785403492.correct : P1571467183785403492.Spec := by
  intro n
  simp only [A279211]

end A279211

/-! ## A279211.P13238255012913098939

`row(n)+col(n)+A004197(n)`
-/

namespace A279211.P13238255012913098939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) + ((SequenceMachineLib.triCol n : ℤ) + A004197 n)

end

end A279211.P13238255012913098939

namespace A279211

/-- `row(n)+col(n)+A004197(n)` -/
def P13238255012913098939.Spec : Prop :=
  ∀ n, P13238255012913098939.a n = A279211 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13238255012913098939.correct : P13238255012913098939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279211] [A279211.P13238255012913098939.a, A279211.P1571467183785403492.a] [A004197, A004197.P2905520585302697030.a, A003983, A003983.P7727487912887196060.a]

end A279211

/-! ## A279211.P10470660658076614059

`A204006(1+n)-(1-col(n))`
-/

namespace A279211.P10470660658076614059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204006 (1 + n) - (1 - (SequenceMachineLib.triCol n : ℤ))

end

end A279211.P10470660658076614059

namespace A279211

/-- `A204006(1+n)-(1-col(n))` -/
def P10470660658076614059.Spec : Prop :=
  ∀ n, P10470660658076614059.a n = A279211 n

end A279211

/-! ## A279211.P1051678117324340490

`log2(A144464(n))+col(n)+row(n)`
-/

namespace A279211.P1051678117324340490
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A144464 n : ℝ) + (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n : ℝ)

end

end A279211.P1051678117324340490

namespace A279211

/-- `log2(A144464(n))+col(n)+row(n)` -/
def P1051678117324340490.Spec : Prop :=
  ∀ n, P1051678117324340490.a n = (A279211 n : ℝ)

end A279211

/-! ## A279211.P18092157991191778788

`A051162(A004197(n)+n)`
-/

namespace A279211.P18092157991191778788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 (A004197 n + (n : ℤ)).toNat

end

end A279211.P18092157991191778788

namespace A279211

/-- `A051162(A004197(n)+n)` -/
def P18092157991191778788.Spec : Prop :=
  ∀ n, P18092157991191778788.a n = A279211 n

end A279211

/-! ## A279211.P17997586478323005954

`A003056(n)+col(A004197(n)+n)`
-/

namespace A279211.P17997586478323005954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n + (SequenceMachineLib.triCol (A004197 n + (n : ℤ)).toNat : ℤ)

end

end A279211.P17997586478323005954

namespace A279211

/-- `A003056(n)+col(A004197(n)+n)` -/
def P17997586478323005954.Spec : Prop :=
  ∀ n, P17997586478323005954.a n = A279211 n

end A279211

/-! ## A279211.P2964174558101308595

`A134483(n+1)-A051125(n+1)`
-/

namespace A279211.P2964174558101308595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134483 (n + 1) - A051125 (n + 1)

end

end A279211.P2964174558101308595

namespace A279211

/-- `A134483(n+1)-A051125(n+1)` -/
def P2964174558101308595.Spec : Prop :=
  ∀ n, P2964174558101308595.a n = A279211 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2964174558101308595.correct : P2964174558101308595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279211] [A279211.P2964174558101308595.a, A279211.P1571467183785403492.a] [A051125, A051125.P8878317143976606174.a, A134483, A134483.P6787010063290850942.a]

end A279211

/-! ## A279211.P7398691551511503509

`A108872(n+1)+A004197(n)-2`
-/

namespace A279211.P7398691551511503509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108872 (n + 1) + (A004197 n - 2)

end

end A279211.P7398691551511503509

namespace A279211

/-- `A108872(n+1)+A004197(n)-2` -/
def P7398691551511503509.Spec : Prop :=
  ∀ n, P7398691551511503509.a n = A279211 n

end A279211

/-! ## A279211.P6609687660226102696

`A002260(n+1)+A204002(n+1)-4`
-/

namespace A279211.P6609687660226102696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) + (A204002 (n + 1) - 4)

end

end A279211.P6609687660226102696

namespace A279211

/-- `A002260(n+1)+A204002(n+1)-4` -/
def P6609687660226102696.Spec : Prop :=
  ∀ n, P6609687660226102696.a n = A279211 n

end A279211

/-! ## A279211.P1495528404614939973

`A002262(n)+A004197(n)+A003056(n)`
-/

namespace A279211.P1495528404614939973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n + (A004197 n + A003056 n)

end

end A279211.P1495528404614939973

namespace A279211

/-- `A002262(n)+A004197(n)+A003056(n)` -/
def P1495528404614939973.Spec : Prop :=
  ∀ n, P1495528404614939973.a n = A279211 n

end A279211

/-! ## A279211.P16776618071714385958

`A003984(A292564(n)-A003984(n))`
-/

namespace A279211.P16776618071714385958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003984 (A292564 n - A003984 n).toNat

end

end A279211.P16776618071714385958

namespace A279211

/-- `A003984(A292564(n)-A003984(n))` -/
def P16776618071714385958.Spec : Prop :=
  ∀ n, P16776618071714385958.a n = A279211 n

end A279211

/-!
# A279212: Fill an array by antidiagonals upwards; in the top left cell enter a(0)=1; thereafter, in the n-th cell, enter the sum of the entries of those earlier cells that can be seen from that cell.

The programs for A279212, there is no canonical definition to state claims against.
-/

/-! ## A279212.P13230666860358614873

`A000119(A291000(n)-A245196(2*n+1))`
-/

namespace A279212.P13230666860358614873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000119 (A291000 n - A245196 (2 * n + 1)).toNat

end

end A279212.P13230666860358614873

/-!
# A279213: Primes formed by concatenating n with n-3.

The programs for A279213, there is no canonical definition to state claims against.
-/

/-! ## A279213.P18039979210488043036

`p?[A127423(n+3)-2]`
-/

namespace A279213.P18039979210488043036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127423 (n + 3) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A279213.P18039979210488043036

/-! ## A279213.P5426170561240840700

`p?[A248378(2*n+3)-2]`
-/

namespace A279213.P5426170561240840700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248378 (2 * n + 3) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A279213.P5426170561240840700

/-! ## A279213.P698716166473140856

`p?[A111708(n+2)+2*n+3]`
-/

namespace A279213.P698716166473140856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111708 (n + 2) + (2 * n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A279213.P698716166473140856

/-! ## A279213.P13137176464269554226

`p?[abs(A248378(A005131(n)+3)-2)]`
-/

namespace A279213.P13137176464269554226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A248378 (A005131 n + 3).toNat - 2|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A279213.P13137176464269554226

/-! ## A279213.P17236088111930737516

`p?[A000035(n)+A248378(n+3)-2]`
-/

namespace A279213.P17236088111930737516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + (A248378 (n + 3) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A279213.P17236088111930737516

/-!
# A279214: Number of permutations sigma such that |sigma(i+1)-sigma(i)| >= 3 for 1 <= i <= n - 1 and |sigma(i+2)-sigma(i)| >= 3 for 1 <= i <= n - 2.

The programs for A279214, there is no canonical definition to state claims against.
-/

/-! ## A279214.P8731023747198790413

`A098854(T(n-1,k-1)+2*n)` with `a(0)=1, a(1)=1`
-/

namespace A279214.P8731023747198790413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A098854 (SequenceMachineLib.triUpLeft a n + (2 * n : ℤ)).toNat

end

end A279214.P8731023747198790413

/-! ## A279214.P17490074837379131144

`A098852(lcm(n, 1-a(n-1))+n)` with `a(0)=1, a(1)=1`
-/

namespace A279214.P17490074837379131144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A098852 (Int.lcm (n : ℤ) (1 - a (n - 1)) + n)

end

end A279214.P17490074837379131144

/-! ## A279214.P16600765041252510743

`A002264(ceil(a(n-1)+(2*n+1)/9)!)` with `a(0)=1, a(1)=1`
-/

namespace A279214.P16600765041252510743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A002264 (Nat.factorial ⌈(a (n - 1) : ℚ) + (2 * n + 1 : ℚ) / 9⌉.toNat)

end

end A279214.P16600765041252510743

/-! ## A279214.P7872637167927517721

`A051907(A054473(n))`
-/

namespace A279214.P7872637167927517721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051907 (A054473 n).toNat

end

end A279214.P7872637167927517721

/-! ## A279214.P3686898381357174207

`A094315(A290632(n+2))`
-/

namespace A279214.P3686898381357174207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094315 (A290632 (n + 2)).toNat

end

end A279214.P3686898381357174207

/-!
# A279215: Expansion of Product_{k>=1} 1/(1 - x^k)^(k*(k+1)*(2*k+1)/6).

The programs for A279215, there is no canonical definition to state claims against.
-/

/-! ## A279215.P1038299467370594247

`A294651(A000088(n))`
-/

namespace A279215.P1038299467370594247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294651 (A000088 n).toNat

end

end A279215.P1038299467370594247

/-!
# A279216: Expansion of Product_{k>=1} 1/(1 - x^k)^(k^2*(k+1)/2).

The programs for A279216, there is no canonical definition to state claims against.
-/

/-! ## A279216.P10335270144962713881

`A058809(n)+A000943(A035481(n))`
-/

namespace A279216.P10335270144962713881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058809 n + A000943 (A035481 n).toNat

end

end A279216.P10335270144962713881

/-! ## A279216.P9618217384837976657

`A124820(n)-A001222(A371776(n))`
-/

namespace A279216.P9618217384837976657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124820 n - A001222 (A371776 n).toNat

end

end A279216.P9618217384837976657

/-!
# A279217: Expansion of Product_{k>=1} 1/(1 - x^k)^(k*(k+1)*(4*k-1)/6).

The programs for A279217, there is no canonical definition to state claims against.
-/

/-! ## A279217.P17562421878571698896

`A330226(A304677(n))+A304629(n)`
-/

namespace A279217.P17562421878571698896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330226 (A304677 n).toNat + A304629 n

end

end A279217.P17562421878571698896

/-! ## A279217.P247928236666493233

`A261585(A018826(2*(n+1))*A087803(n+1))`
-/

namespace A279217.P247928236666493233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 (A018826 (2 * (n + 1)) * A087803 (n + 1)).toNat

end

end A279217.P247928236666493233

/-!
# A279218: Expansion of Product_{k>=1} 1/(1 - x^k)^(k*(k+1)*(5*k-2)/6).

The programs for A279218, there is no canonical definition to state claims against.
-/

/-! ## A279218.P11153444844188454724

`A162223(A118096(n+1)+A082138(n))`
-/

namespace A279218.P11153444844188454724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162223 (A118096 (n + 1) + A082138 n).toNat

end

end A279218.P11153444844188454724

/-! ## A279218.P7529346366804402902

`A340764(A036239(n+2)-A064544(n))`
-/

namespace A279218.P7529346366804402902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340764 (A036239 (n + 2) - A064544 n).toNat

end

end A279218.P7529346366804402902

/-!
# A279219: Expansion of Product_{k>=1} 1/(1 - x^k)^(k*(k+1)*(2*k-1)/2).

The programs for A279219, there is no canonical definition to state claims against.
-/

/-! ## A279219.P6278797167962997677

`A097916(A077442(n))`
-/

namespace A279219.P6278797167962997677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097916 (A077442 n).toNat

end

end A279219.P6278797167962997677

/-!
# A279220: Expansion of Product_{k>=1} 1/(1 - x^(k*(k+1)*(2*k+1)/6)).

The programs for A279220, there is no canonical definition to state claims against.
-/

/-! ## A279220.P8357199182265070335

`A167661(A265227(n+1))-A167688(A212122(n+1))`
-/

namespace A279220.P8357199182265070335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167661 (A265227 (n + 1)).toNat - A167688 (A212122 (n + 1)).toNat

end

end A279220.P8357199182265070335

/-!
# A279221: Expansion of Product_{k>=1} 1/(1 - x^(k^2*(k+1)/2)).

The programs for A279221, there is no canonical definition to state claims against.
-/

/-! ## A279221.P7214804238090079944

`A062051(∑{e}[2^floor(n/2), #])`
-/

namespace A279221.P7214804238090079944
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062051 (∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p)

end

end A279221.P7214804238090079944

/-! ## A279221.P2787240704147320201

`A008649(∑{e}[A016116(n), #])`
-/

namespace A279221.P2787240704147320201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008649 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A279221.P2787240704147320201

/-! ## A279221.P6086925224294561700

`A008650(∑{e}[A016116(n), #])`
-/

namespace A279221.P6086925224294561700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008650 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A279221.P6086925224294561700

/-! ## A279221.P7139059023828819082

`A023135(A243758(n))`
-/

namespace A279221.P7139059023828819082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023135 (A243758 n).toNat

end

end A279221.P7139059023828819082

/-!
# A279222: Expansion of Product_{k>=1} 1/(1 - x^(k*(k+1)*(4*k-1)/6)).

The programs for A279222, there is no canonical definition to state claims against.
-/

/-! ## A279222.P7022327760437795955

`∑[A003849(A303590(A004277(n)))]`
-/

namespace A279222.P7022327760437795955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (A303590 (A004277 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279222.P7022327760437795955

/-! ## A279222.P9200006481578434259

`A025770(A090702(n+2))`
-/

namespace A279222.P9200006481578434259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025770 (A090702 (n + 2)).toNat

end

end A279222.P9200006481578434259

/-! ## A279222.P1601557746742262053

`A279757(A224998(n+1)%A324697(2*n+1))`
-/

namespace A279222.P1601557746742262053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279757 (Int.tmod (A224998 (n + 1)) (A324697 (2 * n + 1))).toNat

end

end A279222.P1601557746742262053

/-!
# A279223: Expansion of Product_{k>=1} 1/(1 - x^(k*(k+1)*(5*k-2)/6)).

The programs for A279223, there is no canonical definition to state claims against.
-/

/-! ## A279223.P2357960442817648003

`A003108(or(n, A074937(2*n+5)))`
-/

namespace A279223.P2357960442817648003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003108 (Int.lor (n : ℤ) (A074937 (2 * n + 5))).toNat

end

end A279223.P2357960442817648003

/-! ## A279223.P16785671886353940335

`A003108(or(n, A138904(2*n)))`
-/

namespace A279223.P16785671886353940335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003108 (Int.lor (n : ℤ) (A138904 (2 * n))).toNat

end

end A279223.P16785671886353940335

/-! ## A279223.P3150134546826664955

`A329320(A286833(n))`
-/

namespace A279223.P3150134546826664955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329320 (A286833 n).toNat

end

end A279223.P3150134546826664955

/-!
# A279224: Expansion of Product_{k>=1} 1/(1 - x^(k*(k+1)*(2*k-1)/2)).

The programs for A279224, there is no canonical definition to state claims against.
-/

/-! ## A279224.P4616416175426174608

`∑[ceil(A369640(A085450(2*(n+1))+11)/8)]`
-/

namespace A279224.P4616416175426174608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A369640 (A085450 (2 * (n + 1)) + 11).toNat : ℚ) / 8⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279224.P4616416175426174608

/-!
# A279225: Expansion of Product_{k>=1} 1/(1 - x^(k^2))^2.

The programs for A279225, there is no canonical definition to state claims against.
-/

/-! ## A279225.P6283702952098835958

`∑{#}[n, A001156(#)*A001156(n-#)]`
-/

namespace A279225.P6283702952098835958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A001156 k * A001156 (n - k)

end

end A279225.P6283702952098835958

/-! ## A279225.P8708985182201123189

`∑[A280453(n)-A185284(A026810(n))]`
-/

namespace A279225.P8708985182201123189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280453 n - A185284 (A026810 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279225.P8708985182201123189

/-!
# A279226: Expansion of Product_{k>=1} (1 + x^(k^2))^2.

The programs for A279226, there is no canonical definition to state claims against.
-/

/-! ## A279226.P10615410710719216429

`∑{#}[n, A033461(#)*A033461(n-#)]`
-/

namespace A279226.P10615410710719216429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A033461 k * A033461 (n - k)

end

end A279226.P10615410710719216429

/-!
# A279227: Expansion of Product_{k>=1} (1 + x^(k^2))^2/(1 - x^(k^2))^2.

The programs for A279227, there is no canonical definition to state claims against.
-/

/-! ## A279227.P2103121111608715922

`∑{#}[n, A103265(#)*A103265(n-#)]`
-/

namespace A279227.P2103121111608715922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A103265 k * A103265 (n - k)

end

end A279227.P2103121111608715922

/-!
# A279228: Number of unit steps that are shared by the smallest and largest Dyck path of the symmetric representation of sigma(n).

The programs for A279228, there is no canonical definition to state claims against.
-/

/-! ## A279228.P648264683614885018

`2*(n+1-A244361(n+1))`
-/

namespace A279228.P648264683614885018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) - A244361 (n + 1))

end

end A279228.P648264683614885018

/-! ## A279228.P17270704594541422600

`2*(n+1)-A244363(n+1)`
-/

namespace A279228.P17270704594541422600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A244363 (n + 1)

end

end A279228.P17270704594541422600

/-! ## A279228.P4050116808061805639

`A008586(n+1)-A348705(n+1)`
-/

namespace A279228.P4050116808061805639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (n + 1) - A348705 (n + 1)

end

end A279228.P4050116808061805639

/-! ## A279228.P4618593131112926571

`4*(n+1)-A348705(n+1)`
-/

namespace A279228.P4618593131112926571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) - A348705 (n + 1)

end

end A279228.P4618593131112926571

/-! ## A279228.P10028260087727738864

`(4*(n+1))%A348854(n+1)`
-/

namespace A279228.P10028260087727738864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (4 * (n + 1) : ℤ) (A348854 (n + 1))

end

end A279228.P10028260087727738864

/-!
# A279229: Odd orders n for which a complete dihedral Hamiltonian cycle system of the cocktail graph exists.

The programs for A279229, there is no canonical definition to state claims against.
-/

/-! ## A279229.P9281227942359374465

`filter[A175614(n+1), A143731(#)]`
-/

namespace A279229.P9281227942359374465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175614 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A279229.P9281227942359374465

/-! ## A279229.P12096910285426869017

`filter[A175614(n+1), A402589(#)]`
-/

namespace A279229.P12096910285426869017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175614 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A279229.P12096910285426869017

/-! ## A279229.P15203934941462438227

`filter[A175614(n+2), A354108(#)]`
-/

namespace A279229.P15203934941462438227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175614 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354108 (f1 j).toNat = 1) n)

end

end A279229.P15203934941462438227

/-! ## A279229.P7037817332655273722

`∩[A077425(n+1), A093513(n+1)]`
-/

namespace A279229.P7037817332655273722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A279229.P7037817332655273722

/-! ## A279229.P7062411241278624134

`∩[A077425(n+1), A345945(n+1)]`
-/

namespace A279229.P7062411241278624134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A279229.P7062411241278624134

/-!
# A279230: Expansion of 1/((1-x)^2*(1-2*x+2*x^2)).

The programs for A279230, the canonical program `A279230.P14083479386099499548` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279230 has offset 0).

The definition of A279230 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+7x^2-6x^3+2x^4))` (program `A279230.P14083479386099499548`, by `A279230.P14083479386099499548.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A279230.P11469983194315792241

`2*a(n-1)-2*a(n-2)+n+1` with `a(0)=1, a(1)=4`
-/

namespace A279230.P11469983194315792241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * a (n - 1) - 2 * a (n - 2) + (n : ℤ) + 1

end

end A279230.P11469983194315792241

namespace A279230

/-- `2*a(n-1)-2*a(n-2)+n+1` -/
def P11469983194315792241.Spec : Prop :=
  ∀ n, P11469983194315792241.a n = A279230 n

/-- Found by the tactic `generating_function`. -/
theorem P11469983194315792241.correct : P11469983194315792241.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P11469983194315792241.a, A279230.P14083479386099499548.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A279230

/-! ## A279230.P14083479386099499548

`ogf(1/(1-4x+7x^2-6x^3+2x^4))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279230

/-- `ogf(1/(1-4x+7x^2-6x^3+2x^4))` -/
def P14083479386099499548.Spec : Prop :=
  ∀ n, P14083479386099499548.a n = A279230 n

theorem P14083479386099499548.correct : P14083479386099499548.Spec := by
  intro n
  simp only [A279230]

end A279230

/-! ## A279230.P5556799651658381939

`∑{#}[floor(n/2), (-1)^#*C(n+3, 2*#+3)]`
-/

namespace A279230.P5556799651658381939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1) ^ k * (Nat.choose (n + 3) (2 * k + 3) : ℤ)

end

end A279230.P5556799651658381939

namespace A279230

/-- `∑{#}[floor(n/2), (-1)^#*C(n+3, 2*#+3)]` -/
def P5556799651658381939.Spec : Prop :=
  ∀ n, P5556799651658381939.a n = A279230 n

end A279230

/-! ## A279230.P4726064757835473277

`∑[∑[ogf(1/(1-2x+2x^2))]]`
-/

namespace A279230.P4726064757835473277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 2] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P4726064757835473277

namespace A279230

/-- `∑[∑[ogf(1/(1-2x+2x^2))]]` -/
def P4726064757835473277.Spec : Prop :=
  ∀ n, P4726064757835473277.a n = A279230 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4726064757835473277.correct : P4726064757835473277.Spec := by
  sequence_tactic Tactics.keepers_merged [A279230] [A279230.P4726064757835473277.f2, A279230.P4726064757835473277.f1, A279230.P4726064757835473277.a, A279230.P14083479386099499548.a] []

end A279230

/-! ## A279230.P15025416136373446401

`∑[5-4*a(n-4)]` with `a(0)=1, a(1)=3, a(2)=5, a(3)=5`
-/

namespace A279230.P15025416136373446401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 5] fun n f1 =>
  5 - 4 * f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P15025416136373446401

namespace A279230

/-- `∑[5-4*a(n-4)]` -/
def P15025416136373446401.Spec : Prop :=
  ∀ n, P15025416136373446401.a n = A279230 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15025416136373446401.correct : P15025416136373446401.Spec := by
  sequence_tactic Tactics.keepers_merged [A279230] [A279230.P15025416136373446401.f1, A279230.P15025416136373446401.a, A279230.P14083479386099499548.a] []

end A279230

/-! ## A279230.P6015574533420880303

`2*(a(n-1)-a(n-2))+1+n` with `a(0)=1, a(1)=4`
-/

namespace A279230.P6015574533420880303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * (a (n - 1) - a (n - 2)) + 1 + (n : ℤ)

end

end A279230.P6015574533420880303

namespace A279230

/-- `2*(a(n-1)-a(n-2))+1+n` -/
def P6015574533420880303.Spec : Prop :=
  ∀ n, P6015574533420880303.a n = A279230 n

/-- Found by the tactic `generating_function`. -/
theorem P6015574533420880303.correct : P6015574533420880303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P6015574533420880303.a, A279230.P14083479386099499548.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A279230

/-! ## A279230.P15994690639597255842

`1-(2*(a(n-2)-a(n-1))-n)` with `a(0)=1, a(1)=4`
-/

namespace A279230.P15994690639597255842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  1 - (2 * (a (n - 2) - a (n - 1)) - (n : ℤ))

end

end A279230.P15994690639597255842

namespace A279230

/-- `1-(2*(a(n-2)-a(n-1))-n)` -/
def P15994690639597255842.Spec : Prop :=
  ∀ n, P15994690639597255842.a n = A279230 n

/-- Found by the tactic `generating_function`. -/
theorem P15994690639597255842.correct : P15994690639597255842.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P15994690639597255842.a, A279230.P14083479386099499548.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A279230

/-! ## A279230.P9666134601693613111

`∑[∑[a(n-1)-a(n-3)-a(n-3)]]` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A279230.P9666134601693613111
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n f2 =>
  f2 (n - 1) - f2 (n - 3) - f2 (n - 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P9666134601693613111

namespace A279230

/-- `∑[∑[a(n-1)-a(n-3)-a(n-3)]]` -/
def P9666134601693613111.Spec : Prop :=
  ∀ n, P9666134601693613111.a n = A279230 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9666134601693613111.correct : P9666134601693613111.Spec := by
  sequence_tactic Tactics.keepers_merged [A279230] [A279230.P9666134601693613111.f2, A279230.P9666134601693613111.f1, A279230.P9666134601693613111.a, A279230.P14083479386099499548.a] []

end A279230

/-! ## A279230.P12239453863329299841

`∑[∑[A099087(n)]]`
-/

namespace A279230.P12239453863329299841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099087 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P12239453863329299841

namespace A279230

/-- `∑[∑[A099087(n)]]` -/
def P12239453863329299841.Spec : Prop :=
  ∀ n, P12239453863329299841.a n = A279230 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12239453863329299841.correct : P12239453863329299841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279230] [A279230.P12239453863329299841.f2, A279230.P12239453863329299841.f1, A279230.P12239453863329299841.a, A279230.P14083479386099499548.a] [A099087, A099087.P2365621033626007359.a]

end A279230

/-! ## A279230.P13762897179118194422

`∑[∑[∑[A146559(n)]]]`
-/

namespace A279230.P13762897179118194422
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146559 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P13762897179118194422

namespace A279230

/-- `∑[∑[∑[A146559(n)]]]` -/
def P13762897179118194422.Spec : Prop :=
  ∀ n, P13762897179118194422.a n = A279230 n

end A279230

/-! ## A279230.P5567377281384926106

`∑[∑[A009545(n+1)]]`
-/

namespace A279230.P5567377281384926106
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009545 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P5567377281384926106

namespace A279230

/-- `∑[∑[A009545(n+1)]]` -/
def P5567377281384926106.Spec : Prop :=
  ∀ n, P5567377281384926106.a n = A279230 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5567377281384926106.correct : P5567377281384926106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279230] [A279230.P5567377281384926106.f2, A279230.P5567377281384926106.f1, A279230.P5567377281384926106.a, A279230.P14083479386099499548.a] [A009545, A009545.P3649878572304201088.a]

end A279230

/-! ## A279230.P1749161543878066031

`3-A099087(n+2)+n`
-/

namespace A279230.P1749161543878066031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A099087 (n + 2) + (n : ℤ)

end

end A279230.P1749161543878066031

namespace A279230

/-- `3-A099087(n+2)+n` -/
def P1749161543878066031.Spec : Prop :=
  ∀ n, P1749161543878066031.a n = A279230 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1749161543878066031.correct : P1749161543878066031.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P1749161543878066031.a, A279230.P14083479386099499548.a, A099087, A099087.P2365621033626007359.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 7, -6, 2] [1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -2, 2] [1, -2, 1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279230

/-! ## A279230.P10828337077571008410

`3-A009545(n+3)+n`
-/

namespace A279230.P10828337077571008410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A009545 (n + 3) + (n : ℤ)

end

end A279230.P10828337077571008410

namespace A279230

/-- `3-A009545(n+3)+n` -/
def P10828337077571008410.Spec : Prop :=
  ∀ n, P10828337077571008410.a n = A279230 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10828337077571008410.correct : P10828337077571008410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P10828337077571008410.a, A279230.P14083479386099499548.a, A009545, A009545.P3649878572304201088.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 7, -6, 2] [1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279230

/-! ## A279230.P11269590482781099123

`Δ[A146559(n+3)]+n+3`
-/

namespace A279230.P11269590482781099123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146559 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n + 3 : ℤ)

end

end A279230.P11269590482781099123

namespace A279230

/-- `Δ[A146559(n+3)]+n+3` -/
def P11269590482781099123.Spec : Prop :=
  ∀ n, P11269590482781099123.a n = A279230 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11269590482781099123.correct : P11269590482781099123.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P11269590482781099123.f1, A279230.P11269590482781099123.a, A279230.P14083479386099499548.a, A146559, A146559.P10823798363315330489.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 7, -6, 2] [1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1] [1, -2, 2] [1, -2, 1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1] [1, -2, 2] [1, -2, 1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279230

/-! ## A279230.P9613247654479754704

`n+3-2*A146559(n+1)`
-/

namespace A279230.P9613247654479754704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - 2 * A146559 (n + 1)

end

end A279230.P9613247654479754704

namespace A279230

/-- `n+3-2*A146559(n+1)` -/
def P9613247654479754704.Spec : Prop :=
  ∀ n, P9613247654479754704.a n = A279230 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9613247654479754704.correct : P9613247654479754704.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P9613247654479754704.a, A279230.P14083479386099499548.a, A146559, A146559.P10823798363315330489.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 7, -6, 2] [1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1] [1, -2, 2] [1, -2, 1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279230

/-! ## A279230.P14875764683977032017

`∑[A077860(n)]`
-/

namespace A279230.P14875764683977032017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P14875764683977032017

namespace A279230

/-- `∑[A077860(n)]` -/
def P14875764683977032017.Spec : Prop :=
  ∀ n, P14875764683977032017.a n = A279230 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14875764683977032017.correct : P14875764683977032017.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P14875764683977032017.f1, A279230.P14875764683977032017.a, A279230.P14083479386099499548.a, A077860, A077860.P14235584798553615257.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 7, -6, 2] [1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -3, 4, -2] [1] [1, -3, 4, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279230

/-! ## A279230.P13651078865137772916

`n+3-A132723(n+2)/2`
-/

namespace A279230.P13651078865137772916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) - (A132723 (n + 2) : ℚ) / 2

end

end A279230.P13651078865137772916

namespace A279230

/-- `n+3-A132723(n+2)/2` -/
def P13651078865137772916.Spec : Prop :=
  ∀ n, P13651078865137772916.a n = (A279230 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13651078865137772916.correct : P13651078865137772916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P13651078865137772916.a, A279230.P14083479386099499548.a, A132723, A132723.P1763007134650330569.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 7, -6, 2] [1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279230

/-! ## A279230.P16928902880339562155

`n+3-Δ[A077860(n+1)]`
-/

namespace A279230.P16928902880339562155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077860 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - (f1 (n + 1) - f1 n)

end

end A279230.P16928902880339562155

namespace A279230

/-- `n+3-Δ[A077860(n+1)]` -/
def P16928902880339562155.Spec : Prop :=
  ∀ n, P16928902880339562155.a n = A279230 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16928902880339562155.correct : P16928902880339562155.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279230, Nat.add_sub_cancel, A279230.P16928902880339562155.f1, A279230.P16928902880339562155.a, A279230.P14083479386099499548.a, A077860, A077860.P14235584798553615257.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 7, -6, 2] [1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -3, 4, -2] [1, -1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -3, 4, -2] [1, -1] [1, -4, 7, -6, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279230

/-! ## A279230.P2929486624872820949

`∑[∑[∑[A138231(2*n+1)]]]`
-/

namespace A279230.P2929486624872820949
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138231 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P2929486624872820949

namespace A279230

/-- `∑[∑[∑[A138231(2*n+1)]]]` -/
def P2929486624872820949.Spec : Prop :=
  ∀ n, P2929486624872820949.a n = A279230 n

end A279230

/-! ## A279230.P12306966360598833729

`∑[∑[A138231(2*(n+1))]]`
-/

namespace A279230.P12306966360598833729
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138231 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279230.P12306966360598833729

namespace A279230

/-- `∑[∑[A138231(2*(n+1))]]` -/
def P12306966360598833729.Spec : Prop :=
  ∀ n, P12306966360598833729.a n = A279230 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12306966360598833729.correct : P12306966360598833729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279230] [A279230.P12306966360598833729.f2, A279230.P12306966360598833729.f1, A279230.P12306966360598833729.a, A279230.P14083479386099499548.a] [A138231, A138231.P7497834536378262550.a]

end A279230

/-!
# A279231: Expansion of g.f. 1/((1 - x)^2*(1 - 3*x + 3*x^2)).

The programs for A279231, the canonical program `A279231.P478188268719128082` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279231 has offset 0).

The definition of A279231 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-5x+10x^2-9x^3+3x^4))` (program `A279231.P478188268719128082`, by `A279231.P478188268719128082.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A279231.P12787588769464812347

`3*a(n-1)-3*a(n-2)+n+1` with `a(0)=1, a(1)=5`
-/

namespace A279231.P12787588769464812347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + (n : ℤ) + 1

end

end A279231.P12787588769464812347

namespace A279231

/-- `3*a(n-1)-3*a(n-2)+n+1` -/
def P12787588769464812347.Spec : Prop :=
  ∀ n, P12787588769464812347.a n = A279231 n

/-- Found by the tactic `generating_function`. -/
theorem P12787588769464812347.correct : P12787588769464812347.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279231, Nat.add_sub_cancel, A279231.P12787588769464812347.a, A279231.P478188268719128082.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A279231

/-! ## A279231.P478188268719128082

`ogf(1/(1-5x+10x^2-9x^3+3x^4))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279231

/-- `ogf(1/(1-5x+10x^2-9x^3+3x^4))` -/
def P478188268719128082.Spec : Prop :=
  ∀ n, P478188268719128082.a n = A279231 n

theorem P478188268719128082.correct : P478188268719128082.Spec := by
  intro n
  simp only [A279231]

end A279231

/-! ## A279231.P16048839826319741116

`∑{#}[floor(n/3), (-1)^#*C(n+4, 3*#+4)]`
-/

namespace A279231.P16048839826319741116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1) ^ k * (Nat.choose (n + 4) (3 * k + 4) : ℤ)

end

end A279231.P16048839826319741116

namespace A279231

/-- `∑{#}[floor(n/3), (-1)^#*C(n+4, 3*#+4)]` -/
def P16048839826319741116.Spec : Prop :=
  ∀ n, P16048839826319741116.a n = A279231 n

end A279231

/-! ## A279231.P11147196668228411238

`∑[∑[ogf(1/(1-3x+3x^2))]]`
-/

namespace A279231.P11147196668228411238
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, 3] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279231.P11147196668228411238

namespace A279231

/-- `∑[∑[ogf(1/(1-3x+3x^2))]]` -/
def P11147196668228411238.Spec : Prop :=
  ∀ n, P11147196668228411238.a n = A279231 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11147196668228411238.correct : P11147196668228411238.Spec := by
  sequence_tactic Tactics.keepers_merged [A279231] [A279231.P11147196668228411238.f2, A279231.P11147196668228411238.f1, A279231.P11147196668228411238.a, A279231.P478188268719128082.a] []

end A279231

/-! ## A279231.P6526922861141392652

`∑[∑[3*(a(n-1)-a(n-2))]]` with `a(0)=1, a(1)=3`
-/

namespace A279231.P6526922861141392652
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  3 * (f2 (n - 1) - f2 (n - 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279231.P6526922861141392652

namespace A279231

/-- `∑[∑[3*(a(n-1)-a(n-2))]]` -/
def P6526922861141392652.Spec : Prop :=
  ∀ n, P6526922861141392652.a n = A279231 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6526922861141392652.correct : P6526922861141392652.Spec := by
  sequence_tactic Tactics.keepers_merged [A279231] [A279231.P6526922861141392652.f2, A279231.P6526922861141392652.f1, A279231.P6526922861141392652.a, A279231.P478188268719128082.a] []

end A279231

/-! ## A279231.P10962428070203780495

`3*(a(n-1)-a(n-2))+n+1` with `a(0)=1, a(1)=5`
-/

namespace A279231.P10962428070203780495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  3 * (a (n - 1) - a (n - 2)) + (n + 1 : ℤ)

end

end A279231.P10962428070203780495

namespace A279231

/-- `3*(a(n-1)-a(n-2))+n+1` -/
def P10962428070203780495.Spec : Prop :=
  ∀ n, P10962428070203780495.a n = A279231 n

/-- Found by the tactic `generating_function`. -/
theorem P10962428070203780495.correct : P10962428070203780495.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279231, Nat.add_sub_cancel, A279231.P10962428070203780495.a, A279231.P478188268719128082.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A279231

/-! ## A279231.P16283609262027067714

`∑[A307395(n)]`
-/

namespace A279231.P16283609262027067714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307395 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279231.P16283609262027067714

namespace A279231

/-- `∑[A307395(n)]` -/
def P16283609262027067714.Spec : Prop :=
  ∀ n, P16283609262027067714.a n = A279231 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16283609262027067714.correct : P16283609262027067714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279231, Nat.add_sub_cancel, A279231.P16283609262027067714.f1, A279231.P16283609262027067714.a, A279231.P478188268719128082.a, A307395, A307395.P10687545351579536623.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -5, 10, -9, 3] [1] [1, -5, 10, -9, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 6, -3] [1] [1, -4, 6, -3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279231

/-! ## A279231.P1551263029827606738

`∑[∑[A057083(n)]]`
-/

namespace A279231.P1551263029827606738
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057083 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279231.P1551263029827606738

namespace A279231

/-- `∑[∑[A057083(n)]]` -/
def P1551263029827606738.Spec : Prop :=
  ∀ n, P1551263029827606738.a n = A279231 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1551263029827606738.correct : P1551263029827606738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279231] [A279231.P1551263029827606738.f2, A279231.P1551263029827606738.f1, A279231.P1551263029827606738.a, A279231.P478188268719128082.a] [A057083, A057083.P4678687838836719194.a]

end A279231

/-! ## A279231.P1174223441478280297

`∑[∑[∑[∑[A057681(n)]]]]`
-/

namespace A279231.P1174223441478280297
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057681 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279231.P1174223441478280297

namespace A279231

/-- `∑[∑[∑[∑[A057681(n)]]]]` -/
def P1174223441478280297.Spec : Prop :=
  ∀ n, P1174223441478280297.a n = A279231 n

end A279231

/-! ## A279231.P17677097207569425097

`∑[∑[∑[A057682(n+1)]]]`
-/

namespace A279231.P17677097207569425097
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279231.P17677097207569425097

namespace A279231

/-- `∑[∑[∑[A057682(n+1)]]]` -/
def P17677097207569425097.Spec : Prop :=
  ∀ n, P17677097207569425097.a n = A279231 n

end A279231

/-! ## A279231.P12935371126977851112

`∑[A307394(∑[n+3])]`
-/

namespace A279231.P12935371126977851112
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307394 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279231.P12935371126977851112

namespace A279231

/-- `∑[A307394(∑[n+3])]` -/
def P12935371126977851112.Spec : Prop :=
  ∀ n, P12935371126977851112.a n = A279231 n

end A279231

/-! ## A279231.P2280983983617117420

`∑[∑[A306914(∑[n+3])]]`
-/

namespace A279231.P2280983983617117420
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306914 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279231.P2280983983617117420

namespace A279231

/-- `∑[∑[A306914(∑[n+3])]]` -/
def P2280983983617117420.Spec : Prop :=
  ∀ n, P2280983983617117420.a n = A279231 n

end A279231

/-!
# A279233: Denominators of coefficients in expansion of 1/(2 + cos(sqrt(x))).

The programs for A279233, there is no canonical definition to state claims against.
-/

/-! ## A279233.P14472398249401383961

`3*A279234(n)`
-/

namespace A279233.P14472398249401383961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A279234 n

end

end A279233.P14472398249401383961

/-!
# A279234: Denominators of coefficients in expansion of 3/(2 + cos(sqrt(x))).

The programs for A279234, there is no canonical definition to state claims against.
-/

/-! ## A279234.P11651329710521140465

`A279233(n)/3`
-/

namespace A279234.P11651329710521140465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A279233 n : ℚ) / 3

end

end A279234.P11651329710521140465

/-! ## A279234.P5372568911416453005

`record[ratio[A279233(A279209(2*n+1))]]`
-/

namespace A279234.P5372568911416453005
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279233 (A279209 (2 * n + 1)).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A279234.P5372568911416453005

/-!
# A279235: Numerators of coefficients in expansion of 1/(2 - cos(sqrt(x))).

The programs for A279235, there is no canonical definition to state claims against.
-/

/-! ## A279235.P6835228459987505222

`A033999(n^6)*A094088(n)`
-/

namespace A279235.P6835228459987505222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (n ^ 6) * A094088 n

end

end A279235.P6835228459987505222

/-!
# A279236: Denominators of coefficients in expansion of 1/(2 - cos(sqrt(x))).

The programs for A279236, there is no canonical definition to state claims against.
-/

/-! ## A279236.P4015204641160683419

`(2*n)!/A051700(A154657(n))`
-/

namespace A279236.P4015204641160683419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n) : ℚ) / (A051700 (A154657 n).toNat : ℚ)

end

end A279236.P4015204641160683419

/-! ## A279236.P10802076124632647949

`A010050(n)/A345000(2*4^n-1)`
-/

namespace A279236.P10802076124632647949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010050 n : ℚ) / (A345000 (2 * 4 ^ n - 1) : ℚ)

end

end A279236.P10802076124632647949

/-! ## A279236.P13389005144024799207

`A010050(n)/A363329(A309619(n))`
-/

namespace A279236.P13389005144024799207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010050 n : ℚ) / (A363329 (A309619 n).toNat : ℚ)

end

end A279236.P13389005144024799207

/-! ## A279236.P8854897114661312259

`A010050(n)/A049559(A119752(n+1))`
-/

namespace A279236.P8854897114661312259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010050 n : ℚ) / (A049559 (A119752 (n + 1)).toNat : ℚ)

end

end A279236.P8854897114661312259

/-!
# A279237: Let k_i be the multiplicity of prime(i) in the prime factorization of the n-th composite number C_n, and let k_i=0 if prime(i) is not a factor of C_n. Then a(n)=1*k_1+10*k_2+100*k_3+...+10^N*k_N, where N is the index of the largest prime factor in C_n.

The programs for A279237, there is no canonical definition to state claims against.
-/

/-! ## A279237.P6746421014791114595

`A054841(A002808(n+1))`
-/

namespace A279237.P6746421014791114595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054841 (A002808 (n + 1)).toNat

end

end A279237.P6746421014791114595

/-! ## A279237.P5283312005656358405

`∑{d}[A002808(n+1), A276379(A014963(#))]`
-/

namespace A279237.P5283312005656358405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A276379 (A014963 d).toNat

end

end A279237.P5283312005656358405

/-! ## A279237.P13639782136113470574

`filter[A054841(n+2), A066829(#)]`
-/

namespace A279237.P13639782136113470574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054841 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A279237.P13639782136113470574

/-! ## A279237.P16702837246354615159

`filter[A054841(n+2), A117567(#)]`
-/

namespace A279237.P16702837246354615159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054841 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A117567 (f1 j).toNat = 1) n)

end

end A279237.P16702837246354615159

/-!
# A279239: Denominators of coefficients in expansion of (cos x)/(1 + cos(sqrt(x))).

The programs for A279239, there is no canonical definition to state claims against.
-/

/-! ## A279239.P8551171683471845997

`2*A279240(n)`
-/

namespace A279239.P8551171683471845997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A279240 n

end

end A279239.P8551171683471845997

/-! ## A279239.P1701108658070994734

`lcm(A046161(n+1), A279240(n))`
-/

namespace A279239.P1701108658070994734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A046161 (n + 1)) (A279240 n)

end

end A279239.P1701108658070994734

/-! ## A279239.P9010343945076503461

`A279240(A254109(n))+A279240(n)`
-/

namespace A279239.P9010343945076503461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279240 (A254109 n).toNat + A279240 n

end

end A279239.P9010343945076503461

/-! ## A279239.P17498042880708870547

`A279240(A002837(n+1))+A279240(n)`
-/

namespace A279239.P17498042880708870547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279240 (A002837 (n + 1)).toNat + A279240 n

end

end A279239.P17498042880708870547

/-! ## A279239.P5550758437631183887

`A279240(A258069(n+1))+A279240(n)`
-/

namespace A279239.P5550758437631183887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279240 (A258069 (n + 1)).toNat + A279240 n

end

end A279239.P5550758437631183887

/-!
# A279240: Denominators of coefficients in expansion of (2 cos x)/(1 + cos(sqrt(x))).

The programs for A279240, there is no canonical definition to state claims against.
-/

/-! ## A279240.P12715529028669805264

`A279239(n)/2`
-/

namespace A279240.P12715529028669805264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A279239 n : ℚ) / 2

end

end A279240.P12715529028669805264

/-! ## A279240.P16713919578295314256

`record[A328826(n)]*A006519(n+1)`
-/

namespace A279240.P16713919578295314256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328826 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A006519 (n + 1)

end

end A279240.P16713919578295314256

/-! ## A279240.P10119413556033483646

`A006519(A004467(2*(n+1)))*A010050(n)`
-/

namespace A279240.P10119413556033483646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A004467 (2 * (n + 1))).toNat * A010050 n

end

end A279240.P10119413556033483646

/-!
# A279241: Let f(n) = 4*n^2 + 2*n + 41. The values |f(n)| are primes for all n in the range -20 to 19 (but not for n=-21 or 20). The sequence lists this maximal run of primes in the order in which they appear.

The programs for A279241, there is no canonical definition to state claims against.
-/

/-! ## A279241.P8757681971681717006

`p?[or(1, n)+(40-n)²]`
-/

namespace A279241.P8757681971681717006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) + (40 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A279241.P8757681971681717006

/-! ## A279241.P15752665902510724033

`Δ[n²]+(2*(20-n))²`
-/

namespace A279241.P15752665902510724033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (2 * (20 - (n : ℤ))) ^ 2

end

end A279241.P15752665902510724033

/-! ## A279241.P1809508426994685931

`p?[(2*(20-n))²+2*n+1]`
-/

namespace A279241.P1809508426994685931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (20 - (n : ℤ))) ^ 2 + (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A279241.P1809508426994685931

/-! ## A279241.P15503152766466977899

`A060566(2*n)`
-/

namespace A279241.P15503152766466977899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060566 (2 * n)

end

end A279241.P15503152766466977899

/-!
# A279242: Numerators of coefficients in expansion of (sin x)/(1 + cos(sqrt(x))).

The programs for A279242, there is no canonical definition to state claims against.
-/

/-! ## A279242.P7787946494773740072

`Δ[n²]-∑[A037234(n!)]`
-/

namespace A279242.P7787946494773740072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037234 (Nat.factorial n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A279242.P7787946494773740072

/-!
# A279243: Denominators of coefficients in expansion of (sin x)/(1 + cos(sqrt(x))).

The programs for A279243, there is no canonical definition to state claims against.
-/

/-! ## A279243.P12998812786993602222

`A222089(∪[A068789(n+1), A055219(n)])`
-/

namespace A279243.P12998812786993602222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068789 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055219 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222089 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A279243.P12998812786993602222

/-! ## A279243.P1239431541772376565

`lcm(2^n*n!/A109007(2^n*n!), A306343(A005384(n+1)))`
-/

namespace A279243.P1239431541772376565
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((2 ^ n * Nat.factorial n : ℚ) / (A109007 (2 ^ n * Nat.factorial n) : ℚ))) (A306343 (A005384 (n + 1)).toNat)

end

end A279243.P1239431541772376565

/-!
# A279244: Numbers k with the property that both the smallest and the largest Dyck path of the symmetric representation of sigma(k) share some line segments.

The programs for A279244, there is no canonical definition to state claims against.
-/

/-! ## A279244.P10557839704518584838

`eq[0, A379968(1+n)]+1`
-/

namespace A279244.P10557839704518584838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379968 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A279244.P10557839704518584838

/-! ## A279244.P1552789942185955866

`lt[3, A318441(1+n)]+1`
-/

namespace A279244.P1552789942185955866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318441 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A279244.P1552789942185955866

/-! ## A279244.P1956751241122240506

`lt[A241558(1+n), n]+1`
-/

namespace A279244.P1956751241122240506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241558 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A279244.P1956751241122240506

/-! ## A279244.P8328820329736000156

`lt[A241838(1+n), n]+1`
-/

namespace A279244.P8328820329736000156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241838 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A279244.P8328820329736000156

/-! ## A279244.P10937571789564414114

`lt[n, 8*(A093411(n)-4)]`
-/

namespace A279244.P10937571789564414114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (A093411 n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A279244.P10937571789564414114

/-! ## A279244.P9877068403599688350

`comp[A279029(n+1)-1]+1`
-/

namespace A279244.P9877068403599688350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279029 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A279244.P9877068403599688350

/-! ## A279244.P10037815957562708803

`A237287(floor(sqrt(A104675(n))))`
-/

namespace A279244.P10037815957562708803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237287 (Int.sqrt (A104675 n)).toNat

end

end A279244.P10037815957562708803

/-! ## A279244.P12165708921571791045

`∩[A136447(n+1), A165513(n+1)]`
-/

namespace A279244.P12165708921571791045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A279244.P12165708921571791045

/-! ## A279244.P14620358452464571872

`∩[A136447(n+1), A175382(n+1)]`
-/

namespace A279244.P14620358452464571872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A279244.P14620358452464571872

/-! ## A279244.P3715249897979885419

`∩[A165513(n+1), A237287(n+1)]`
-/

namespace A279244.P3715249897979885419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237287 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A279244.P3715249897979885419

/-!
# A279245: Number of subsets of {1, 2, 3, ..., n} that include no consecutive odd integers.

The programs for A279245, the canonical program `A279245.P14443063640520345698` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279245 has offset 0).

The definition of A279245 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A279245.P17204642124405901082

`ogf((1+2x+2x^2+2x^3)/(1-2x^2-4x^4))`
-/

namespace A279245.P17204642124405901082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, 2] [1, 0, -2, 0, -4] n

end

end A279245.P17204642124405901082

namespace A279245

/-- `ogf((1+2x+2x^2+2x^3)/(1-2x^2-4x^4))` -/
def P17204642124405901082.Spec : Prop :=
  ∀ n, P17204642124405901082.a n = A279245 n

/-- Found by the tactic `generating_function`. -/
theorem P17204642124405901082.correct : P17204642124405901082.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279245, Nat.add_sub_cancel, A279245.P17204642124405901082.a, A279245.P14443063640520345698.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A279245

/-! ## A279245.P14443063640520345698

`2*a(n-2)+4*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=6`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279245

/-- `2*a(n-2)+4*a(n-4)` -/
def P14443063640520345698.Spec : Prop :=
  ∀ n, (P14443063640520345698.a n : ℤ) = A279245 n

theorem P14443063640520345698.correct : P14443063640520345698.Spec := by
  intro n
  simp only [A279245]

end A279245

/-! ## A279245.P13828911930917175782

`Δ[A238374(n)]*A016116(n)`
-/

namespace A279245.P13828911930917175782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238374 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A016116 n

end

end A279245.P13828911930917175782

namespace A279245

/-- `Δ[A238374(n)]*A016116(n)` -/
def P13828911930917175782.Spec : Prop :=
  ∀ n, P13828911930917175782.a n = A279245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13828911930917175782.correct : P13828911930917175782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279245] [A279245.P13828911930917175782.f1, A279245.P13828911930917175782.a, A279245.P14443063640520345698.a] [A016116, A016116.P661627231399665482.a, A238374, A238374.P9189055159534411752.a]

end A279245

/-! ## A279245.P16531185030388335569

`A016116(n)*A103609(n+5)`
-/

namespace A279245.P16531185030388335569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n * A103609 (n + 5)

end

end A279245.P16531185030388335569

namespace A279245

/-- `A016116(n)*A103609(n+5)` -/
def P16531185030388335569.Spec : Prop :=
  ∀ n, P16531185030388335569.a n = A279245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16531185030388335569.correct : P16531185030388335569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279245] [A279245.P16531185030388335569.a, A279245.P14443063640520345698.a] [A016116, A016116.P661627231399665482.a, A103609, A103609.P15544429394990847361.a]

end A279245

/-! ## A279245.P13379631100497746198

`A000045(ceil(n/2)+2)*A016116(n)`
-/

namespace A279245.P13379631100497746198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (⌈(n : ℚ) / 2⌉ + 2).toNat * A016116 n

end

end A279245.P13379631100497746198

namespace A279245

/-- `A000045(ceil(n/2)+2)*A016116(n)` -/
def P13379631100497746198.Spec : Prop :=
  ∀ n, P13379631100497746198.a n = A279245 n

end A279245

/-! ## A279245.P1335337796312666287

`A000045(A008619(n+3))*Δ[A164090(n+1)]`
-/

namespace A279245.P1335337796312666287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A008619 (n + 3)).toNat * (f1 (n + 1) - f1 n)

end

end A279245.P1335337796312666287

namespace A279245

/-- `A000045(A008619(n+3))*Δ[A164090(n+1)]` -/
def P1335337796312666287.Spec : Prop :=
  ∀ n, P1335337796312666287.a n = A279245 n

end A279245

/-! ## A279245.P11256567623222099370

`A000045(A008619(n+3))*A000079(A004526(n))`
-/

namespace A279245.P11256567623222099370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A008619 (n + 3)).toNat * A000079 (A004526 n).toNat

end

end A279245.P11256567623222099370

namespace A279245

/-- `A000045(A008619(n+3))*A000079(A004526(n))` -/
def P11256567623222099370.Spec : Prop :=
  ∀ n, P11256567623222099370.a n = A279245 n

end A279245

/-! ## A279245.P17435427538825480235

`A279312(n+1)/2`
-/

namespace A279245.P17435427538825480235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A279312 (n + 1) : ℚ) / 2

end

end A279245.P17435427538825480235

namespace A279245

/-- `A279312(n+1)/2` -/
def P17435427538825480235.Spec : Prop :=
  ∀ n, P17435427538825480235.a n = (A279245 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17435427538825480235.correct : P17435427538825480235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279245] [A279245.P17435427538825480235.a, A279245.P14443063640520345698.a] [A279312, A279312.P18329410404252926570.a]

end A279245

/-! ## A279245.P2963401544926799432

`∪[A087206(n)+A063727(n), A087206(n)]`
-/

namespace A279245.P2963401544926799432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087206 n + A063727 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087206 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A279245.P2963401544926799432

namespace A279245

/-- `∪[A087206(n)+A063727(n), A087206(n)]` -/
def P2963401544926799432.Spec : Prop :=
  ∀ n, (P2963401544926799432.a n : ℤ) = A279245 n

end A279245

/-! ## A279245.P17059133029200139677

`A171648(n+4)/4`
-/

namespace A279245.P17059133029200139677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171648 (n + 4) : ℚ) / 4

end

end A279245.P17059133029200139677

namespace A279245

/-- `A171648(n+4)/4` -/
def P17059133029200139677.Spec : Prop :=
  ∀ n, P17059133029200139677.a n = (A279245 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17059133029200139677.correct : P17059133029200139677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279245] [A279245.P17059133029200139677.a, A279245.P14443063640520345698.a] [A171648, A171648.P6878134349275744200.a]

end A279245

/-! ## A279245.P2035912934257534194

`record[A059268(n)*A108035(n+1)]`
-/

namespace A279245.P2035912934257534194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A108035 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A279245.P2035912934257534194

namespace A279245

/-- `record[A059268(n)*A108035(n+1)]` -/
def P2035912934257534194.Spec : Prop :=
  ∀ n, P2035912934257534194.a n = A279245 n

end A279245

/-! ## A279245.P11686876893185290359

`record[A059268(n)*A128540(n+2)]`
-/

namespace A279245.P11686876893185290359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A128540 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A279245.P11686876893185290359

namespace A279245

/-- `record[A059268(n)*A128540(n+2)]` -/
def P11686876893185290359.Spec : Prop :=
  ∀ n, P11686876893185290359.a n = A279245 n

end A279245

/-! ## A279245.P9250855000156473488

`record[A059268(n)*A117501(n+2)]`
-/

namespace A279245.P9250855000156473488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A117501 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A279245.P9250855000156473488

namespace A279245

/-- `record[A059268(n)*A117501(n+2)]` -/
def P9250855000156473488.Spec : Prop :=
  ∀ n, P9250855000156473488.a n = A279245 n

end A279245

/-!
# A279246: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 150", based on the 5-celled von Neumann neighborhood.

The programs for A279246, there is no canonical definition to state claims against.
-/

/-! ## A279246.P14011257841832649088

`A007088(A279248(n))`
-/

namespace A279246.P14011257841832649088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A279248 n).toNat

end

end A279246.P14011257841832649088

/-! ## A279246.P10106052442431515733

`A185544(2*A279248(n))`
-/

namespace A279246.P10106052442431515733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A279248 n).toNat

end

end A279246.P10106052442431515733

/-!
# A279247: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 150", based on the 5-celled von Neumann neighborhood.

The programs for A279247, there is no canonical definition to state claims against.
-/

/-! ## A279247.P3996575366222253226

`A007088(A279249(n))`
-/

namespace A279247.P3996575366222253226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A279249 n).toNat

end

end A279247.P3996575366222253226

/-! ## A279247.P6565805171028050969

`A305989(A279248(n)/A179051(n))`
-/

namespace A279247.P6565805171028050969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (SequenceMachineLib.roundAway ((A279248 n : ℚ) / (A179051 n : ℚ))).toNat

end

end A279247.P6565805171028050969

/-! ## A279247.P15566138133286359783

`A305989(A279248(n))`
-/

namespace A279247.P15566138133286359783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A279248 n).toNat

end

end A279247.P15566138133286359783

/-! ## A279247.P11387878098164904578

`A185544(2*A279249(n))`
-/

namespace A279247.P11387878098164904578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A279249 n).toNat

end

end A279247.P11387878098164904578

/-!
# A279248: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 150", based on the 5-celled von Neumann neighborhood.

The programs for A279248, there is no canonical definition to state claims against.
-/

/-! ## A279248.P9585946389143429182

`A284538(n)+A070750(A149606(n))`
-/

namespace A279248.P9585946389143429182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284538 n + A070750 (A149606 n).toNat

end

end A279248.P9585946389143429182

/-!
# A279249: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 150", based on the 5-celled von Neumann neighborhood.

The programs for A279249, there is no canonical definition to state claims against.
-/

/-! ## A279249.P10779394470938334482

`A030101(A000265(A279248(n)))`
-/

namespace A279249.P10779394470938334482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A000265 (A279248 n).toNat).toNat

end

end A279249.P10779394470938334482

/-! ## A279249.P15408995757430304164

`A325401(A279248(n)/A055642(n))`
-/

namespace A279249.P15408995757430304164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (SequenceMachineLib.roundAway ((A279248 n : ℚ) / (A055642 n : ℚ))).toNat

end

end A279249.P15408995757430304164

/-! ## A279249.P2239719134175065954

`A325401(A279248(n))`
-/

namespace A279249.P2239719134175065954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (A279248 n).toNat

end

end A279249.P2239719134175065954

/-! ## A279249.P3868496097074853607

`A281589(lcm(2, A279248(n)))`
-/

namespace A279249.P3868496097074853607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281589 (Int.lcm 2 (A279248 n))

end

end A279249.P3868496097074853607

/-! ## A279249.P10380498375478891749

`A030101(A279248(n))`
-/

namespace A279249.P10380498375478891749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A279248 n).toNat

end

end A279249.P10380498375478891749

/-!
# A279250: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 155", based on the 5-celled von Neumann neighborhood.

The programs for A279250, there is no canonical definition to state claims against.
-/

/-! ## A279250.P12106110642675860994

`A007088(A279252(n))`
-/

namespace A279250.P12106110642675860994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A279252 n).toNat

end

end A279250.P12106110642675860994

/-! ## A279250.P11916130465694892823

`A185544(2*A279252(n))`
-/

namespace A279250.P11916130465694892823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A279252 n).toNat

end

end A279250.P11916130465694892823

/-!
# A279251: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 155", based on the 5-celled von Neumann neighborhood.

The programs for A279251, there is no canonical definition to state claims against.
-/

/-! ## A279251.P4064603697875764971

`A007088(A279253(n))`
-/

namespace A279251.P4064603697875764971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A279253 n).toNat

end

end A279251.P4064603697875764971

/-! ## A279251.P783043954439467788

`A185544(2*A279253(n))`
-/

namespace A279251.P783043954439467788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A279253 n).toNat

end

end A279251.P783043954439467788

/-!
# A279252: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 155", based on the 5-celled von Neumann neighborhood.

The programs for A279252, there is no canonical definition to state claims against.
-/

/-! ## A279252.P11057370676038817131

`xor(A284139(n+1), A285475(n+1))`
-/

namespace A279252.P11057370676038817131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A284139 (n + 1)) (A285475 (n + 1))

end

end A279252.P11057370676038817131

/-! ## A279252.P16383460193895036814

`A279957(n*(Δ[lt[(n+1)%∑{digits}[n+1, #], 1]]^8)²)`
-/

namespace A279252.P16383460193895036814
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279957 ((n : ℤ) * (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 8) ^ 2).toNat

end

end A279252.P16383460193895036814

/-!
# A279253: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 155", based on the 5-celled von Neumann neighborhood.

The programs for A279253, there is no canonical definition to state claims against.
-/

/-! ## A279253.P5616045693605663896

`A030109(A279252(n)+Δ[A126646(n)])`
-/

namespace A279253.P5616045693605663896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030109 (A279252 n + (f1 (n + 1) - f1 n)).toNat

end

end A279253.P5616045693605663896

/-! ## A279253.P2597634336193873921

`A279958(n*(Δ[lt[(n+1)%∑{digits}[n+1, #], 1]]^8)²)`
-/

namespace A279253.P2597634336193873921
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279958 ((n : ℤ) * (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 8) ^ 2).toNat

end

end A279253.P2597634336193873921

/-!
# A279254: Positive integers that have a record number of divisors in Gaussian integers.

The programs for A279254, there is no canonical definition to state claims against.
-/

/-! ## A279254.P4327146715596017049

`A302252(A302249(n+1))`
-/

namespace A279254.P4327146715596017049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302252 (A302249 (n + 1)).toNat

end

end A279254.P4327146715596017049

/-! ## A279254.P13600818390401607603

`record[A265541(A034851(n))]`
-/

namespace A279254.P13600818390401607603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265541 (A034851 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A279254.P13600818390401607603

/-! ## A279254.P2621971656357852055

`record[A265541(A275735(n))]`
-/

namespace A279254.P2621971656357852055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265541 (A275735 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A279254.P2621971656357852055

/-! ## A279254.P10744250527245080910

`A265541(A119737(n+1))`
-/

namespace A279254.P10744250527245080910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265541 (A119737 (n + 1)).toNat

end

end A279254.P10744250527245080910

/-! ## A279254.P14496948506342838646

`filter[A037407(n+1), A353766(#)]`
-/

namespace A279254.P14496948506342838646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037407 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353766 (f1 j).toNat = 1) n)

end

end A279254.P14496948506342838646

/-!
# A279255: Expansion of chi(x) * chi(-x^3) * chi(-x^8) * chi(-x^24) in powers of x where chi() is a Ramanujan theta function.

The programs for A279255, there is no canonical definition to state claims against.
-/

/-! ## A279255.P4023926497138031411

`∑[n+1]²%2*A134178(n)`
-/

namespace A279255.P4023926497138031411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 % 2 : ℕ) : ℤ) * A134178 n

end

end A279255.P4023926497138031411

/-! ## A279255.P5188084686229557145

`A133872(n)*A134178(n)`
-/

namespace A279255.P5188084686229557145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 n * A134178 n

end

end A279255.P5188084686229557145

/-! ## A279255.P17079883527625681991

`∑[A056594(n)]*A134178(n)`
-/

namespace A279255.P17079883527625681991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A134178 n

end

end A279255.P17079883527625681991

/-! ## A279255.P1249958008742000265

`A134178((n+1)*and(2, n)+n)`
-/

namespace A279255.P1249958008742000265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134178 ((n + 1) * Nat.land 2 n + n)

end

end A279255.P1249958008742000265

/-! ## A279255.P9061083692626056668

`A134178(n)%A286664(n)`
-/

namespace A279255.P9061083692626056668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A134178 n) (A286664 n)

end

end A279255.P9061083692626056668

/-!
# A279257: Numerators of coefficients in expansion of 1/(cos x - sin x).

The programs for A279257, there is no canonical definition to state claims against.
-/

/-! ## A279257.P6462947517749086464

`A001586(n)/gcd(A000165(n), A001586(n))`
-/

namespace A279257.P6462947517749086464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001586 n : ℚ) / (Int.gcd (A000165 n) (A001586 n) : ℚ)

end

end A279257.P6462947517749086464

/-! ## A279257.P8100046309309182175

`lcm(A000165(n), A212435(n))/A000165(n)`
-/

namespace A279257.P8100046309309182175
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000165 n) (A212435 n) : ℚ) / (A000165 n : ℚ)

end

end A279257.P8100046309309182175

/-! ## A279257.P12347421696311598527

`A001586(n)/A032552(A027642(n))`
-/

namespace A279257.P12347421696311598527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001586 n : ℚ) / (A032552 (A027642 n).toNat : ℚ)

end

end A279257.P12347421696311598527

/-! ## A279257.P6904700423647932695

`A001586(n)/A116445(A116395(n))`
-/

namespace A279257.P6904700423647932695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001586 n : ℚ) / (A116445 (A116395 n).toNat : ℚ)

end

end A279257.P6904700423647932695

/-!
# A279258: Denominators of coefficients in expansion of 1/(cos x - sin x).

The programs for A279258, there is no canonical definition to state claims against.
-/

/-! ## A279258.P9414053617392901568

`n!/gcd(A000165(n), A001586(n))`
-/

namespace A279258.P9414053617392901568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (Int.gcd (A000165 n) (A001586 n) : ℚ)

end

end A279258.P9414053617392901568

/-! ## A279258.P7825347076641117461

`lcm(A000165(n), A001586(n))/A079858(n)`
-/

namespace A279258.P7825347076641117461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000165 n) (A001586 n) : ℚ) / (A079858 n : ℚ)

end

end A279258.P7825347076641117461

/-! ## A279258.P5668314427396449038

`n!/A032552(A027642(n))`
-/

namespace A279258.P5668314427396449038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (A032552 (A027642 n).toNat : ℚ)

end

end A279258.P5668314427396449038

/-! ## A279258.P11750982637207452982

`A000142(n)/A032552(A027642(n))`
-/

namespace A279258.P11750982637207452982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A032552 (A027642 n).toNat : ℚ)

end

end A279258.P11750982637207452982

/-! ## A279258.P3780894875161923230

`A000142(n)/A116445(A116395(n))`
-/

namespace A279258.P3780894875161923230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A116445 (A116395 n).toNat : ℚ)

end

end A279258.P3780894875161923230

/-!
# A279260: Numbers which are cyclops palindromic in their binary reflected Gray code representation.

The programs for A279260, the canonical program `A279260.P12155716219962346154` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279260 has offset 0).

The definition of A279260 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A279260.P6940046065799609381

`ogf(6x/(1-3x-6x^2+8x^3))`
-/

namespace A279260.P6940046065799609381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -3, -6, 8] n

end

end A279260.P6940046065799609381

namespace A279260

/-- `ogf(6x/(1-3x-6x^2+8x^3))` -/
def P6940046065799609381.Spec : Prop :=
  ∀ n, P6940046065799609381.a n = A279260 n

end A279260

/-! ## A279260.P12155716219962346154

`6*A084175(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A279260

/-- `6*A084175(n)` -/
def P12155716219962346154.Spec : Prop :=
  ∀ n, P12155716219962346154.a n = A279260 n

theorem P12155716219962346154.correct : P12155716219962346154.Spec := by
  intro n
  simp only [A279260]

end A279260

/-! ## A279260.P9862949765625711971

`∑[4^n-(-2)^n]`
-/

namespace A279260.P9862949765625711971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - (-2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279260.P9862949765625711971

namespace A279260

/-- `∑[4^n-(-2)^n]` -/
def P9862949765625711971.Spec : Prop :=
  ∀ n, P9862949765625711971.a n = A279260 n

end A279260

/-! ## A279260.P4235252010688465920

`xor(∑[2^n], ∑[4^n])`
-/

namespace A279260.P4235252010688465920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (∑ j ∈ Finset.range (n + 1), f1 j) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A279260.P4235252010688465920

namespace A279260

/-- `xor(∑[2^n], ∑[4^n])` -/
def P4235252010688465920.Spec : Prop :=
  ∀ n, (P4235252010688465920.a n : ℤ) = A279260 n

end A279260

/-! ## A279260.P16605237013918963106

`6*C(ceil(2^(n+1)/3), 2)`
-/

namespace A279260.P16605237013918963106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose ⌈(2 ^ (n + 1) : ℚ) / 3⌉.toNat 2

end

end A279260.P16605237013918963106

namespace A279260

/-- `6*C(ceil(2^(n+1)/3), 2)` -/
def P16605237013918963106.Spec : Prop :=
  ∀ n, (P16605237013918963106.a n : ℤ) = A279260 n

end A279260

/-! ## A279260.P3972000607283563733

`2*(4^n-(a(n-1)+1))` with `a(0)=0`
-/

namespace A279260.P3972000607283563733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * ((4 ^ n : ℤ) - (a (n - 1) + 1))

end

end A279260.P3972000607283563733

namespace A279260

/-- `2*(4^n-(a(n-1)+1))` -/
def P3972000607283563733.Spec : Prop :=
  ∀ n, P3972000607283563733.a n = A279260 n

end A279260

/-! ## A279260.P3656287975891519471

`2*(4^n-1-a(n-1))` with `a(0)=0`
-/

namespace A279260.P3656287975891519471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * ((4 ^ n : ℤ) - 1 - a (n - 1))

end

end A279260.P3656287975891519471

namespace A279260

/-- `2*(4^n-1-a(n-1))` -/
def P3656287975891519471.Spec : Prop :=
  ∀ n, P3656287975891519471.a n = A279260 n

end A279260

/-! ## A279260.P18243853565376508157

`2*∑[A003674(n)]`
-/

namespace A279260.P18243853565376508157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003674 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A279260.P18243853565376508157

namespace A279260

/-- `2*∑[A003674(n)]` -/
def P18243853565376508157.Spec : Prop :=
  ∀ n, P18243853565376508157.a n = A279260 n

end A279260

/-! ## A279260.P10208936299658061849

`A245489(n+1)-1`
-/

namespace A279260.P10208936299658061849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245489 (n + 1) - 1

end

end A279260.P10208936299658061849

namespace A279260

/-- `A245489(n+1)-1` -/
def P10208936299658061849.Spec : Prop :=
  ∀ n, P10208936299658061849.a n = A279260 n

end A279260

/-! ## A279260.P16669066125472980057

`6*A084152(n+1)`
-/

namespace A279260.P16669066125472980057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A084152 (n + 1)

end

end A279260.P16669066125472980057

namespace A279260

/-- `6*A084152(n+1)` -/
def P16669066125472980057.Spec : Prop :=
  ∀ n, P16669066125472980057.a n = A279260 n

end A279260

/-! ## A279260.P9036435779072854996

`6*A138477(2*n)`
-/

namespace A279260.P9036435779072854996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A138477 (2 * n)

end

end A279260.P9036435779072854996

namespace A279260

/-- `6*A138477(2*n)` -/
def P9036435779072854996.Spec : Prop :=
  ∀ n, P9036435779072854996.a n = A279260 n

end A279260

/-! ## A279260.P2482586295772315838

`6*A138495(2*n)`
-/

namespace A279260.P2482586295772315838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A138495 (2 * n)

end

end A279260.P2482586295772315838

namespace A279260

/-- `6*A138495(2*n)` -/
def P2482586295772315838.Spec : Prop :=
  ∀ n, P2482586295772315838.a n = A279260 n

end A279260

/-! ## A279260.P7900980545258599567

`3*∑[A192382(n+1)]`
-/

namespace A279260.P7900980545258599567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192382 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A279260.P7900980545258599567

namespace A279260

/-- `3*∑[A192382(n+1)]` -/
def P7900980545258599567.Spec : Prop :=
  ∀ n, P7900980545258599567.a n = A279260 n

end A279260

/-! ## A279260.P11325862705269381703

`2*A136401(2*(n+1))`
-/

namespace A279260.P11325862705269381703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A136401 (2 * (n + 1))

end

end A279260.P11325862705269381703

namespace A279260

/-- `2*A136401(2*(n+1))` -/
def P11325862705269381703.Spec : Prop :=
  ∀ n, P11325862705269381703.a n = A279260 n

end A279260

/-! ## A279260.P3432379796531943826

`∑[2*A071930(n+1)]/2`
-/

namespace A279260.P3432379796531943826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A071930 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A279260.P3432379796531943826

namespace A279260

/-- `∑[2*A071930(n+1)]/2` -/
def P3432379796531943826.Spec : Prop :=
  ∀ n, P3432379796531943826.a n = (A279260 n : ℚ)

end A279260

/-! ## A279260.P11461688604352227499

`A002446(n)-(a(n-1)+a(n-1))` with `a(0)=0`
-/

namespace A279260.P11461688604352227499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A002446 n - (a (n - 1) + a (n - 1))

end

end A279260.P11461688604352227499

namespace A279260

/-- `A002446(n)-(a(n-1)+a(n-1))` -/
def P11461688604352227499.Spec : Prop :=
  ∀ n, P11461688604352227499.a n = A279260 n

end A279260

/-! ## A279260.P12506225455114576802

`A246030(n)-A047849(n)`
-/

namespace A279260.P12506225455114576802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246030 n - A047849 n

end

end A279260.P12506225455114576802

namespace A279260

/-- `A246030(n)-A047849(n)` -/
def P12506225455114576802.Spec : Prop :=
  ∀ n, P12506225455114576802.a n = A279260 n

end A279260

/-! ## A279260.P11348588604256830015

`A246036(n)-A151575(n)`
-/

namespace A279260.P11348588604256830015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246036 n - A151575 n

end

end A279260.P11348588604256830015

namespace A279260

/-- `A246036(n)-A151575(n)` -/
def P11348588604256830015.Spec : Prop :=
  ∀ n, P11348588604256830015.a n = A279260 n

end A279260

/-! ## A279260.P93375160019799086

`A002450(n+1)-A077925(n)`
-/

namespace A279260.P93375160019799086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002450 (n + 1) - A077925 n

end

end A279260.P93375160019799086

namespace A279260

/-- `A002450(n+1)-A077925(n)` -/
def P93375160019799086.Spec : Prop :=
  ∀ n, P93375160019799086.a n = A279260 n

end A279260

/-! ## A279260.P4273001828336340686

`A037576(n+1)-A249993(n)`
-/

namespace A279260.P4273001828336340686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037576 (n + 1) - A249993 n

end

end A279260.P4273001828336340686

namespace A279260

/-- `A037576(n+1)-A249993(n)` -/
def P4273001828336340686.Spec : Prop :=
  ∀ n, P4273001828336340686.a n = A279260 n

end A279260

/-!
# A279261: Expansion of q^(-1/3) * eta(q)^3 * eta(q^3)^3 / eta(q^2)^2 in powers of q.

The programs for A279261, there is no canonical definition to state claims against.
-/

/-! ## A279261.P9704271703380612698

`A260301(1+n*3)/3`
-/

namespace A279261.P9704271703380612698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260301 (1 + n * 3) : ℚ) / 3

end

end A279261.P9704271703380612698

/-! ## A279261.P3161254981635355328

`A266684(9*n+3)/3`
-/

namespace A279261.P3161254981635355328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266684 (9 * n + 3) : ℚ) / 3

end

end A279261.P3161254981635355328

/-!
# A279262: Number of n X 2 0..1 arrays with no element equal to a strict majority of its horizontal and vertical neighbors, with the exception of exactly one element, and with new values introduced in order 0 sequentially upwards.

The programs for A279262, the canonical program `A279262.P434213535527223328` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279262 has offset 1).

The definition of A279262 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 468 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A279262.P5101515328363869200

`ogf((4x-2x^2-6x^3)/(1-3x+x^2+3x^3-x^4-x^5))`
-/

namespace A279262.P5101515328363869200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -2, -6] [1, -3, 1, 3, -1, -1] n

end

end A279262.P5101515328363869200

namespace A279262

/-- `ogf((4x-2x^2-6x^3)/(1-3x+x^2+3x^3-x^4-x^5))` -/
def P5101515328363869200.Spec : Prop :=
  ∀ n, P5101515328363869200.a n = A279262 (n + 1)

end A279262

/-! ## A279262.P14839686588370469389

`3*a(n-1)-a(n-2)-3*a(n-3)+a(n-4)+a(n-5)` with `a(0)=0, a(1)=4, a(2)=10, a(3)=20, a(4)=38`
-/

namespace A279262.P14839686588370469389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 10, 20, 38] fun n a =>
  3 * a (n - 1) - a (n - 2) - 3 * a (n - 3) + a (n - 4) + a (n - 5)

end

end A279262.P14839686588370469389

namespace A279262

/-- `3*a(n-1)-a(n-2)-3*a(n-3)+a(n-4)+a(n-5)` -/
def P14839686588370469389.Spec : Prop :=
  ∀ n, P14839686588370469389.a n = A279262 (n + 1)

end A279262

/-! ## A279262.P434213535527223328

`2*(A029907(n)+A001911(n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A279262

/-- `2*(A029907(n)+A001911(n))` -/
def P434213535527223328.Spec : Prop :=
  ∀ n, P434213535527223328.a n = A279262 (n + 1)

theorem P434213535527223328.correct : P434213535527223328.Spec := by
  intro n
  simp only [A279262, Nat.add_sub_cancel]

end A279262

/-! ## A279262.P10315921483957292669

`∑[A022087(n)]+2*A001629(n)`
-/

namespace A279262.P10315921483957292669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * A001629 n

end

end A279262.P10315921483957292669

namespace A279262

/-- `∑[A022087(n)]+2*A001629(n)` -/
def P10315921483957292669.Spec : Prop :=
  ∀ n, P10315921483957292669.a n = A279262 (n + 1)

end A279262

/-! ## A279262.P6777249972073323807

`A279742(n+2)-A006355(n+2)`
-/

namespace A279262.P6777249972073323807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279742 (n + 2) - A006355 (n + 2)

end

end A279262.P6777249972073323807

namespace A279262

/-- `A279742(n+2)-A006355(n+2)` -/
def P6777249972073323807.Spec : Prop :=
  ∀ n, P6777249972073323807.a n = A279262 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6777249972073323807.correct : P6777249972073323807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A279262] [A279262.P6777249972073323807.a, A279262.P434213535527223328.a] [A001911, A001911.P2299546665043418976.a, A006355, A006355.P1385237304681338080.a, A029907, A029907.P6582962671373940873.a, A279742, A279742.P2431605558967303777.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A010049, A010049.P2470396957428042949.a, A152163, A152163.P15912959983015136417.a]

end A279262

/-! ## A279262.P17314798533624115134

`2*(A001629(n)+∑[A006355(n+1)])`
-/

namespace A279262.P17314798533624115134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001629 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A279262.P17314798533624115134

namespace A279262

/-- `2*(A001629(n)+∑[A006355(n+1)])` -/
def P17314798533624115134.Spec : Prop :=
  ∀ n, P17314798533624115134.a n = A279262 (n + 1)

end A279262

/-!
# A279263: Number of n X 3 0..1 arrays with no element equal to a strict majority of its horizontal and vertical neighbors, with the exception of exactly one element, and with new values introduced in order 0 sequentially upwards.

The programs for A279263, the canonical program `A279263.P7589784313904169616` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279263 has offset 1).

The definition of A279263 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 284 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A279263.P7589784313904169616

`ogf((2+2x-3x^2+6x^3-8x^5+5x^6-4x^7+2x^8)/(1-4x+4x^2-2x^3+4x^4+x^6))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279263

/-- `ogf((2+2x-3x^2+6x^3-8x^5+5x^6-4x^7+2x^8)/(1-4x+4x^2-2x^3+4x^4+x^6))` -/
def P7589784313904169616.Spec : Prop :=
  ∀ n, P7589784313904169616.a n = A279263 (n + 1)

theorem P7589784313904169616.correct : P7589784313904169616.Spec := by
  intro n
  simp only [A279263, Nat.add_sub_cancel]

end A279263

/-! ## A279263.P10848728183127685395

`A279268(∑[n+2]+4)`
-/

namespace A279263.P10848728183127685395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279268 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A279263.P10848728183127685395

namespace A279263

/-- `A279268(∑[n+2]+4)` -/
def P10848728183127685395.Spec : Prop :=
  ∀ n, P10848728183127685395.a n = A279263 (n + 1)

end A279263

/-!
# A279264: Number of nX4 0..1 arrays with no element equal to a strict majority of its horizontal and vertical neighbors, with the exception of exactly one element, and with new values introduced in order 0 sequentially upwards.

The programs for A279264, there is no canonical definition to state claims against.
-/

/-! ## A279264.P16596131887145002414

`A279268(∑[n+3]+7)`
-/

namespace A279264.P16596131887145002414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279268 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A279264.P16596131887145002414

/-!
# A279265: Number of nX5 0..1 arrays with no element equal to a strict majority of its horizontal and vertical neighbors, with the exception of exactly one element, and with new values introduced in order 0 sequentially upwards.

The programs for A279265, there is no canonical definition to state claims against.
-/

/-! ## A279265.P18162455641238961361

`A279268(A374005(n+1))`
-/

namespace A279265.P18162455641238961361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279268 (A374005 (n + 1)).toNat

end

end A279265.P18162455641238961361

/-!
# A279266: Number of nX6 0..1 arrays with no element equal to a strict majority of its horizontal and vertical neighbors, with the exception of exactly one element, and with new values introduced in order 0 sequentially upwards.

The programs for A279266, there is no canonical definition to state claims against.
-/

/-! ## A279266.P13663480022803098467

`A279268(A374007(n+1))`
-/

namespace A279266.P13663480022803098467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279268 (A374007 (n + 1)).toNat

end

end A279266.P13663480022803098467

/-!
# A279267: Number of nX7 0..1 arrays with no element equal to a strict majority of its horizontal and vertical neighbors, with the exception of exactly one element, and with new values introduced in order 0 sequentially upwards.

The programs for A279267, there is no canonical definition to state claims against.
-/

/-! ## A279267.P13835400440306364814

`A279268(A374008(n+1))`
-/

namespace A279267.P13835400440306364814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279268 (A374008 (n + 1)).toNat

end

end A279267.P13835400440306364814

/-!
# A279269: a(n) = floor( (4 + sqrt(11))^n ).

The programs for A279269, the canonical program `A279269.P16946962186833248170` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279269 has offset 0).

The definition of A279269 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A279269.P16946962186833248170

`ogf((1-2x+3x^2)/(1-9x+13x^2-5x^3))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279269

/-- `ogf((1-2x+3x^2)/(1-9x+13x^2-5x^3))` -/
def P16946962186833248170.Spec : Prop :=
  ∀ n, P16946962186833248170.a n = A279269 n

theorem P16946962186833248170.correct : P16946962186833248170.Spec := by
  intro n
  simp only [A279269]

end A279269

/-! ## A279269.P9788200859802379049

`8*a(n-1)-5*a(n-2)+2` with `a(0)=1, a(1)=7`
-/

namespace A279269.P9788200859802379049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  8 * a (n - 1) - 5 * a (n - 2) + 2

end

end A279269.P9788200859802379049

namespace A279269

/-- `8*a(n-1)-5*a(n-2)+2` -/
def P9788200859802379049.Spec : Prop :=
  ∀ n, P9788200859802379049.a n = A279269 n

/-- Found by the tactic `generating_function`. -/
theorem P9788200859802379049.correct : P9788200859802379049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279269, Nat.add_sub_cancel, A279269.P9788200859802379049.a, A279269.P16946962186833248170.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A279269

/-! ## A279269.P4925650713432928518

`∑[ogf((1-2x+3x^2)/(1-8x+5x^2))]`
-/

namespace A279269.P4925650713432928518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -8, 5] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279269.P4925650713432928518

namespace A279269

/-- `∑[ogf((1-2x+3x^2)/(1-8x+5x^2))]` -/
def P4925650713432928518.Spec : Prop :=
  ∀ n, P4925650713432928518.a n = A279269 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4925650713432928518.correct : P4925650713432928518.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279269, Nat.add_sub_cancel, A279269.P4925650713432928518.f1, A279269.P4925650713432928518.a, A279269.P16946962186833248170.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, 3] [1, -9, 13, -5] [1] [1, -9, 13, -5] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, 3] [1, -8, 5] [1] [1, -8, 5] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A279269

/-! ## A279269.P4810629986523999237

`floor(A138513(2*(n+1))/A138513(n+2))`
-/

namespace A279269.P4810629986523999237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A138513 (2 * (n + 1)) : ℚ) / (A138513 (n + 2) : ℚ)⌋

end

end A279269.P4810629986523999237

namespace A279269

/-- `floor(A138513(2*(n+1))/A138513(n+2))` -/
def P4810629986523999237.Spec : Prop :=
  ∀ n, P4810629986523999237.a n = A279269 n

end A279269

/-! ## A279269.P5507844603997094826

`floor((A000005(A143206(n+1))+sqrt(11))^n)`
-/

namespace A279269.P5507844603997094826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A000005 (A143206 (n + 1)).toNat : ℝ) + Real.sqrt (11 : ℝ)) ^ n⌋

end

end A279269.P5507844603997094826

namespace A279269

/-- `floor((A000005(A143206(n+1))+sqrt(11))^n)` -/
def P5507844603997094826.Spec : Prop :=
  ∀ n, P5507844603997094826.a n = A279269 n

end A279269

/-!
# A279270: Expansion of phi(-x) * chi(-x)^2 * f(-x^6)^3 in powers of x where phi(), chi(), f() are Ramanujan theta functions.

The programs for A279270, there is no canonical definition to state claims against.
-/

/-! ## A279270.P7814600816268418944

`A260301(2+n*3)/3`
-/

namespace A279270.P7814600816268418944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260301 (2 + n * 3) : ℚ) / 3

end

end A279270.P7814600816268418944

/-! ## A279270.P9968454954728908728

`A266684(9*n+6)/3`
-/

namespace A279270.P9968454954728908728
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266684 (9 * n + 6) : ℚ) / 3

end

end A279270.P9968454954728908728

/-!
# A279271: Exponential transform of the Pell numbers.

The programs for A279271, there is no canonical definition to state claims against.
-/

/-! ## A279271.P10918141752425742913

`A222241(A125276(n)-A000332(n))`
-/

namespace A279271.P10918141752425742913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222241 (A125276 n - A000332 n).toNat

end

end A279271.P10918141752425742913

/-! ## A279271.P1598278732680482410

`A321378(∑[4*n]+10)`
-/

namespace A279271.P1598278732680482410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321378 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A279271.P1598278732680482410

/-!
# A279272: Numbers k such that k^7 - 1 and k^7 + 1 are semiprimes.

The programs for A279272, there is no canonical definition to state claims against.
-/

/-! ## A279272.P4484273143779798991

`∩[A105041(n+1), A261436(n+1)]`
-/

namespace A279272.P4484273143779798991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105041 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A279272.P4484273143779798991

/-!
# A279273: Number of 2 X 2 matrices having entries in {0,1,...,n} and determinant in the open interval (-n,n) with no entry repeated.

The programs for A279273, there is no canonical definition to state claims against.
-/

/-! ## A279273.P17124177531966626705

`A279063(n)-A005843(A278377(n))`
-/

namespace A279273.P17124177531966626705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279063 n - A005843 (A278377 n).toNat

end

end A279273.P17124177531966626705

/-! ## A279273.P17900882834925309473

`and(-8, A342853(2*n+1))`
-/

namespace A279273.P17900882834925309473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-8) (A342853 (2 * n + 1))

end

end A279273.P17900882834925309473

/-! ## A279273.P18327729127951524818

`∑[and(n*(2*n²-3*n+4)/3, A115613(n+1))]`
-/

namespace A279273.P18327729127951524818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((n : ℚ) * (((2 * n ^ 2 : ℤ) - (3 * n : ℤ) + 4 : ℚ) / 3))) (A115613 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279273.P18327729127951524818

/-!
# A279277: Composition of Lucas numbers A000032 with Fibonacci numbers A000045.

The programs for A279277, the canonical program `A279277.P17274515351100874044` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279277 has offset 1).

The definition of A279277 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A279277.P17274515351100874044

`3*a(n-1)+a(n-2)-3*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=12, a(3)=37`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279277

/-- `3*a(n-1)+a(n-2)-3*a(n-3)-a(n-4)` -/
def P17274515351100874044.Spec : Prop :=
  ∀ n, P17274515351100874044.a n = A279277 (n + 1)

theorem P17274515351100874044.correct : P17274515351100874044.Spec := by
  intro n
  simp only [A279277, Nat.add_sub_cancel]

end A279277

/-! ## A279277.P1899507187110467646

`ogf((1+x-x^2)/(1-3x-x^2+3x^3+x^4))`
-/

namespace A279277.P1899507187110467646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -3, -1, 3, 1] n

end

end A279277.P1899507187110467646

namespace A279277

/-- `ogf((1+x-x^2)/(1-3x-x^2+3x^3+x^4))` -/
def P1899507187110467646.Spec : Prop :=
  ∀ n, P1899507187110467646.a n = A279277 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1899507187110467646.correct : P1899507187110467646.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279277, Nat.add_sub_cancel, A279277.P1899507187110467646.a, A279277.P17274515351100874044.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A279277

/-! ## A279277.P10182540418421967750

`A047565(A026164(n+1))`
-/

namespace A279277.P10182540418421967750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047565 (A026164 (n + 1)).toNat

end

end A279277.P10182540418421967750

namespace A279277

/-- `A047565(A026164(n+1))` -/
def P10182540418421967750.Spec : Prop :=
  ∀ n, P10182540418421967750.a n = A279277 (n + 1)

end A279277

/-!
# A279278: Expansion of Product_{k>=1} (1 + x^(k*(k+1)*(k+2)/6)).

The programs for A279278, there is no canonical definition to state claims against.
-/

/-! ## A279278.P1574545725930330270

`A034968(A331919(n))`
-/

namespace A279278.P1574545725930330270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (A331919 n).toNat

end

end A279278.P1574545725930330270

/-! ## A279278.P16544778327044231762

`A055091(A331919(n)%A001576(n))`
-/

namespace A279278.P16544778327044231762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055091 (Int.tmod (A331919 n) (A001576 n)).toNat

end

end A279278.P16544778327044231762

/-! ## A279278.P6977468579785770057

`and(A094853(n+1), A298247(n))`
-/

namespace A279278.P6977468579785770057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A094853 (n + 1)) (A298247 n)

end

end A279278.P6977468579785770057

/-! ## A279278.P5130785949455283371

`A276394(A117793(n+2))`
-/

namespace A279278.P5130785949455283371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276394 (A117793 (n + 2)).toNat

end

end A279278.P5130785949455283371

/-! ## A279278.P7558686211336049328

`gcd(A185255(n), A298247(n))`
-/

namespace A279278.P7558686211336049328
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A185255 n) (A298247 n)

end

end A279278.P7558686211336049328

/-!
# A279279: Expansion of Product_{k>=1} (1 + x^(k*(2*k-1))).

The programs for A279279, there is no canonical definition to state claims against.
-/

/-! ## A279279.P9079086768696283480

`ceil(∑{digits}[A332014(n), #]/6)`
-/

namespace A279279.P9079086768696283480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332014 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℚ) / 6⌉

end

end A279279.P9079086768696283480

/-! ## A279279.P14446054974013240680

`A034968(A332014(n))`
-/

namespace A279279.P14446054974013240680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (A332014 n).toNat

end

end A279279.P14446054974013240680

/-! ## A279279.P2251165097927002911

`A193330(A332014(n)²)`
-/

namespace A279279.P2251165097927002911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193330 (A332014 n ^ 2).toNat

end

end A279279.P2251165097927002911

/-! ## A279279.P7803915270906186483

`A060130(2*A332014(n))`
-/

namespace A279279.P7803915270906186483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 (2 * A332014 n).toNat

end

end A279279.P7803915270906186483

/-! ## A279279.P8994654579928720595

`A060502(lcm(4, A332014(n)))`
-/

namespace A279279.P8994654579928720595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (Int.lcm 4 (A332014 n))

end

end A279279.P8994654579928720595

/-! ## A279279.P5567389654348730402

`A055091(∑{digits}[A332014(n), #])`
-/

namespace A279279.P5567389654348730402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332014 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055091 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A279279.P5567389654348730402

/-! ## A279279.P10200820302575115508

`A001221(∑{digits}[A332014(n), #]²+1)`
-/

namespace A279279.P10200820302575115508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332014 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum ^ 2 + 1)

end

end A279279.P10200820302575115508

/-!
# A279280: Expansion of Product_{k>=1} (1 + x^(k*(5*k-3)/2)).

The programs for A279280, there is no canonical definition to state claims against.
-/

/-! ## A279280.P7212123343891633437

`ceil(A332015(n)/24)`
-/

namespace A279280.P7212123343891633437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A332015 n : ℚ) / 24⌉

end

end A279280.P7212123343891633437

/-! ## A279280.P10745195362422806920

`A060502(A332015(n))`
-/

namespace A279280.P10745195362422806920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A332015 n).toNat

end

end A279280.P10745195362422806920

/-! ## A279280.P14523089666177138769

`A030341(A332015(n)²)`
-/

namespace A279280.P14523089666177138769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030341 (A332015 n ^ 2).toNat

end

end A279280.P14523089666177138769

/-! ## A279280.P1272437314866791372

`A001221(A332015(n)+1)`
-/

namespace A279280.P1272437314866791372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A332015 n + 1).toNat

end

end A279280.P1272437314866791372

/-! ## A279280.P11305401704066512012

`A056924(A332015(n)+1)`
-/

namespace A279280.P11305401704066512012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056924 (A332015 n + 1).toNat

end

end A279280.P11305401704066512012

/-! ## A279280.P5242502680156672094

`A064547(A332015(n)+1)`
-/

namespace A279280.P5242502680156672094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (A332015 n + 1).toNat

end

end A279280.P5242502680156672094

/-! ## A279280.P278386056006007647

`A091222(A332015(n)+1)`
-/

namespace A279280.P278386056006007647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091222 (A332015 n + 1).toNat

end

end A279280.P278386056006007647

/-! ## A279280.P3285257723111373506

`A124010(A332015(n)+1)`
-/

namespace A279280.P3285257723111373506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (A332015 n + 1).toNat

end

end A279280.P3285257723111373506

/-! ## A279280.P9275552012280025722

`A287170(A332015(n)+1)`
-/

namespace A279280.P9275552012280025722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287170 (A332015 n + 1).toNat

end

end A279280.P9275552012280025722

/-! ## A279280.P10025255748981545115

`A302031(A332015(n)+1)`
-/

namespace A279280.P10025255748981545115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302031 (A332015 n + 1).toNat

end

end A279280.P10025255748981545115

/-!
# A279281: Expansion of Product_{k>=1} (1 + x^(k*(3*k-2))).

The programs for A279281, there is no canonical definition to state claims against.
-/

/-! ## A279281.P14253767546195689261

`ceil(A332016(n)/28)`
-/

namespace A279281.P14253767546195689261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A332016 n : ℚ) / 28⌉

end

end A279281.P14253767546195689261

/-! ## A279281.P1874714111861394500

`A034968(A332016(n))`
-/

namespace A279281.P1874714111861394500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (A332016 n).toNat

end

end A279281.P1874714111861394500

/-! ## A279281.P6269288239932595824

`A057427(A332016(n)²)`
-/

namespace A279281.P6269288239932595824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A332016 n ^ 2).toNat

end

end A279281.P6269288239932595824

/-! ## A279281.P12274481047611424356

`A090996(A332016(n)²)`
-/

namespace A279281.P12274481047611424356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090996 (A332016 n ^ 2).toNat

end

end A279281.P12274481047611424356

/-! ## A279281.P2031899530719557427

`A316831(A332016(n)²)`
-/

namespace A279281.P2031899530719557427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316831 (A332016 n ^ 2).toNat

end

end A279281.P2031899530719557427

/-! ## A279281.P7978098507274049566

`A001221(A332016(n)+1)`
-/

namespace A279281.P7978098507274049566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A332016 n + 1).toNat

end

end A279281.P7978098507274049566

/-! ## A279281.P7766636870796470235

`A014306(A332016(n)+1)`
-/

namespace A279281.P7766636870796470235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014306 (A332016 n + 1).toNat

end

end A279281.P7766636870796470235

/-! ## A279281.P14656786863958119805

`A064547(A332016(n)+1)`
-/

namespace A279281.P14656786863958119805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (A332016 n + 1).toNat

end

end A279281.P14656786863958119805

/-! ## A279281.P3617252140358808826

`A101040(A332016(n)+1)`
-/

namespace A279281.P3617252140358808826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101040 (A332016 n + 1).toNat

end

end A279281.P3617252140358808826

/-!
# A279282: Self-composition of the cubes; g.f.: A(x) = G(G(x)), where G(x) = g.f. of A000578.

The programs for A279282, there is no canonical definition to state claims against.
-/

/-! ## A279282.P7192408613251971463

`A276128(A000040(n!*∑[1/n!])-1)`
-/

namespace A279282.P7192408613251971463
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276128 (A000040 (SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j))).toNat - 1).toNat

end

end A279282.P7192408613251971463

/-!
# A279283: Self-composition of the tetrahedral (or triangular pyramidal) numbers; g.f.: A(x) = G(G(x)), where G(x) = g.f. of A000292.

The programs for A279283, there is no canonical definition to state claims against.
-/

/-! ## A279283.P13511066696179931747

`A326783(∑[n²]+1)`
-/

namespace A279283.P13511066696179931747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326783 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A279283.P13511066696179931747

/-!
# A279284: Self-composition of the pentagonal numbers; g.f.: A(x) = G(G(x)), where G(x) = g.f. of A000326.

The programs for A279284, the canonical program `A279284.P11536338889177473795` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279284 has offset 0).

The definition of A279284 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A279284.P11536338889177473795

`ogf((x-2x^2+5x^3-27x^5+40x^6-19x^7+2x^8)/(1-12x+51x^2-91x^3+75x^4-66x^5+28x^6-15x^7+3x^8-x^9))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279284

/-- `ogf((x-2x^2+5x^3-27x^5+40x^6-19x^7+2x^8)/(1-12x+51x^2-91x^3+75x^4-66x^5+28x^6-15x^7+3x^8-x^9))` -/
def P11536338889177473795.Spec : Prop :=
  ∀ n, P11536338889177473795.a n = A279284 n

theorem P11536338889177473795.correct : P11536338889177473795.Spec := by
  intro n
  simp only [A279284]

end A279284

/-!
# A279285: Self-composition of the Pell numbers; g.f.: A(x) = G(G(x)), where G(x) = g.f. of A000129.

The programs for A279285, the canonical program `A279285.P3450592709507168876` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279285 has offset 0).

The definition of A279285 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A279285.P7319135187886695288

`ogf((x-2x^2-x^3)/(1-6x+5x^2+6x^3+x^4))`
-/

namespace A279285.P7319135187886695288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, -1] [1, -6, 5, 6, 1] n

end

end A279285.P7319135187886695288

namespace A279285

/-- `ogf((x-2x^2-x^3)/(1-6x+5x^2+6x^3+x^4))` -/
def P7319135187886695288.Spec : Prop :=
  ∀ n, P7319135187886695288.a n = A279285 n

/-- Found by the tactic `generating_function`. -/
theorem P7319135187886695288.correct : P7319135187886695288.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A279285, Nat.add_sub_cancel, A279285.P7319135187886695288.a, A279285.P3450592709507168876.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A279285

/-! ## A279285.P3450592709507168876

`6*a(n-1)-5*a(n-2)-6*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=18`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A279285

/-- `6*a(n-1)-5*a(n-2)-6*a(n-3)-a(n-4)` -/
def P3450592709507168876.Spec : Prop :=
  ∀ n, P3450592709507168876.a n = A279285 n

theorem P3450592709507168876.correct : P3450592709507168876.Spec := by
  intro n
  simp only [A279285]

end A279285

/-! ## A279285.P3579513959467636056

`∑[A123108(∑[A186085(3*n)])]`
-/

namespace A279285.P3579513959467636056
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186085 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A279285.P3579513959467636056

namespace A279285

/-- `∑[A123108(∑[A186085(3*n)])]` -/
def P3579513959467636056.Spec : Prop :=
  ∀ n, P3579513959467636056.a n = A279285 n

end A279285

/-!
# A279286: a(n) = d if the point (d,d) is shared by a record of different Dyck paths in the main diagonal of the diagram of the symmetries of sigma described in A237593.

The programs for A279286, there is no canonical definition to state claims against.
-/

/-! ## A279286.P18136567076282459506

`A282197(∑[A028412(A186746(n))])`
-/

namespace A279286.P18136567076282459506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028412 (A186746 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282197 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A279286.P18136567076282459506

/-! ## A279286.P7251267434974620519

`A282197(∑[gcd(19, n+1)])`
-/

namespace A279286.P7251267434974620519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 19 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282197 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A279286.P7251267434974620519

/-! ## A279286.P1788471581047514093

`A240542(A280295(n+1))`
-/

namespace A279286.P1788471581047514093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240542 (A280295 (n + 1)).toNat

end

end A279286.P1788471581047514093

/-!
# A279287: a(n) = numerator of (phi(n)/tau(n)).

The programs for A279287, the canonical program `A279287.P12267829467651088072` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279287 has offset 1).

The definition of A279287 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A279287.P9126391368966701018

`A009279(1+n)/Δ[A006218(n)]`
-/

namespace A279287.P9126391368966701018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009279 (1 + n) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A279287.P9126391368966701018

namespace A279287

/-- `A009279(1+n)/Δ[A006218(n)]` -/
def P9126391368966701018.Spec : Prop :=
  ∀ n, P9126391368966701018.a n = (A279287 (n + 1) : ℚ)

end A279287

/-! ## A279287.P3229992509695282495

`A000010(n+1)/A009213(1+n)`
-/

namespace A279287.P3229992509695282495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A009213 (1 + n) : ℚ)

end

end A279287.P3229992509695282495

namespace A279287

/-- `A000010(n+1)/A009213(1+n)` -/
def P3229992509695282495.Spec : Prop :=
  ∀ n, P3229992509695282495.a n = (A279287 (n + 1) : ℚ)

end A279287

/-! ## A279287.P12221344394425062271

`A009279(n+1)/A000005(n+1)`
-/

namespace A279287.P12221344394425062271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009279 (n + 1) : ℚ) / (A000005 (n + 1) : ℚ)

end

end A279287.P12221344394425062271

namespace A279287

/-- `A009279(n+1)/A000005(n+1)` -/
def P12221344394425062271.Spec : Prop :=
  ∀ n, P12221344394425062271.a n = (A279287 (n + 1) : ℚ)

end A279287

/-! ## A279287.P7194400159232404277

`Δ[A100449(n)/4]/A009213(n+1)`
-/

namespace A279287.P7194400159232404277
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100449 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) / (A009213 (n + 1) : ℚ)

end

end A279287.P7194400159232404277

namespace A279287

/-- `Δ[A100449(n)/4]/A009213(n+1)` -/
def P7194400159232404277.Spec : Prop :=
  ∀ n, P7194400159232404277.a n = (A279287 (n + 1) : ℚ)

end A279287

/-! ## A279287.P3283276841391341761

`A009279(n+1)/(A048691(n+1)-A055205(n+1))`
-/

namespace A279287.P3283276841391341761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009279 (n + 1) : ℚ) / (A048691 (n + 1) - A055205 (n + 1) : ℚ)

end

end A279287.P3283276841391341761

namespace A279287

/-- `A009279(n+1)/(A048691(n+1)-A055205(n+1))` -/
def P3283276841391341761.Spec : Prop :=
  ∀ n, P3283276841391341761.a n = (A279287 (n + 1) : ℚ)

end A279287

/-! ## A279287.P10013318580142111086

`A173557(n+1)*A003557(n+1)/A009213(n+1)`
-/

namespace A279287.P10013318580142111086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173557 (n + 1) * A003557 (n + 1) : ℚ) / (A009213 (n + 1) : ℚ)

end

end A279287.P10013318580142111086

namespace A279287

/-- `A173557(n+1)*A003557(n+1)/A009213(n+1)` -/
def P10013318580142111086.Spec : Prop :=
  ∀ n, P10013318580142111086.a n = (A279287 (n + 1) : ℚ)

end A279287

/-! ## A279287.P17773580009462522999

`A000010(n+1)/A000005(n+1)*A279288(n+1)`
-/

namespace A279287.P17773580009462522999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A000005 (n + 1) : ℚ) * (A279288 (n + 1) : ℚ)

end

end A279287.P17773580009462522999

namespace A279287

/-- `A000010(n+1)/A000005(n+1)*A279288(n+1)` -/
def P17773580009462522999.Spec : Prop :=
  ∀ n, P17773580009462522999.a n = (A279287 (n + 1) : ℚ)

end A279287

/-! ## A279287.P12267829467651088072

`A062354(n+1)/gcd(A062354(n+1), A064840(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A279287

/-- `A062354(n+1)/gcd(A062354(n+1), A064840(n+1))` -/
def P12267829467651088072.Spec : Prop :=
  ∀ n, P12267829467651088072.a n = (A279287 (n + 1) : ℚ)

end A279287

/-! ## A279287.P300618134830661465

`A299822(n+1)/gcd(A299822(n+1), A304409(n+1))`
-/

namespace A279287.P300618134830661465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299822 (n + 1) : ℚ) / (Int.gcd (A299822 (n + 1)) (A304409 (n + 1)) : ℚ)

end

end A279287.P300618134830661465

namespace A279287

/-- `A299822(n+1)/gcd(A299822(n+1), A304409(n+1))` -/
def P300618134830661465.Spec : Prop :=
  ∀ n, P300618134830661465.a n = (A279287 (n + 1) : ℚ)

end A279287

/-!
# A279288: a(n) = denominator of (phi(n)/tau(n)).

The programs for A279288, the canonical program `A279288.P12363136388556004692` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279288 has offset 1).

The definition of A279288 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A279288.P3288549148698214214

`A009279(1+n)/Δ[A002088(n)]`
-/

namespace A279288.P3288549148698214214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009279 (1 + n) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A279288.P3288549148698214214

namespace A279288

/-- `A009279(1+n)/Δ[A002088(n)]` -/
def P3288549148698214214.Spec : Prop :=
  ∀ n, P3288549148698214214.a n = (A279288 (n + 1) : ℚ)

end A279288

/-! ## A279288.P875748247563105591

`A009279(n+1)/Δ[A005728(n)]`
-/

namespace A279288.P875748247563105591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009279 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A279288.P875748247563105591

namespace A279288

/-- `A009279(n+1)/Δ[A005728(n)]` -/
def P875748247563105591.Spec : Prop :=
  ∀ n, P875748247563105591.a n = (A279288 (n + 1) : ℚ)

end A279288

/-! ## A279288.P16410692811963292280

`Δ[A006218(n)]/A009213(n+1)`
-/

namespace A279288.P16410692811963292280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A009213 (n + 1) : ℚ)

end

end A279288.P16410692811963292280

namespace A279288

/-- `Δ[A006218(n)]/A009213(n+1)` -/
def P16410692811963292280.Spec : Prop :=
  ∀ n, P16410692811963292280.a n = (A279288 (n + 1) : ℚ)

end A279288

/-! ## A279288.P3699076839977855551

`A000005(n+1)/A009213(1+n)`
-/

namespace A279288.P3699076839977855551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A009213 (1 + n) : ℚ)

end

end A279288.P3699076839977855551

namespace A279288

/-- `A000005(n+1)/A009213(1+n)` -/
def P3699076839977855551.Spec : Prop :=
  ∀ n, P3699076839977855551.a n = (A279288 (n + 1) : ℚ)

end A279288

/-! ## A279288.P10887863961106815286

`A009279(n+1)/A000010(n+1)`
-/

namespace A279288.P10887863961106815286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009279 (n + 1) : ℚ) / (A000010 (n + 1) : ℚ)

end

end A279288.P10887863961106815286

namespace A279288

/-- `A009279(n+1)/A000010(n+1)` -/
def P10887863961106815286.Spec : Prop :=
  ∀ n, P10887863961106815286.a n = (A279288 (n + 1) : ℚ)

end A279288

/-! ## A279288.P6519770242389265248

`A001227(n+1)*A001511(n+1)/A009213(n+1)`
-/

namespace A279288.P6519770242389265248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001227 (n + 1) * A001511 (n + 1) : ℚ) / (A009213 (n + 1) : ℚ)

end

end A279288.P6519770242389265248

namespace A279288

/-- `A001227(n+1)*A001511(n+1)/A009213(n+1)` -/
def P6519770242389265248.Spec : Prop :=
  ∀ n, P6519770242389265248.a n = (A279288 (n + 1) : ℚ)

end A279288

/-! ## A279288.P6789509179979560456

`A000005(n+1)/A000010(n+1)*A279287(n+1)`
-/

namespace A279288.P6789509179979560456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A000010 (n + 1) : ℚ) * (A279287 (n + 1) : ℚ)

end

end A279288.P6789509179979560456

namespace A279288

/-- `A000005(n+1)/A000010(n+1)*A279287(n+1)` -/
def P6789509179979560456.Spec : Prop :=
  ∀ n, P6789509179979560456.a n = (A279288 (n + 1) : ℚ)

end A279288

/-! ## A279288.P12363136388556004692

`A064840(n+1)/gcd(A062354(n+1), A064840(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A279288

/-- `A064840(n+1)/gcd(A062354(n+1), A064840(n+1))` -/
def P12363136388556004692.Spec : Prop :=
  ∀ n, P12363136388556004692.a n = (A279288 (n + 1) : ℚ)

end A279288

/-! ## A279288.P12355520963645831932

`A304409(n+1)/gcd(A299822(n+1), A304409(n+1))`
-/

namespace A279288.P12355520963645831932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A304409 (n + 1) : ℚ) / (Int.gcd (A299822 (n + 1)) (A304409 (n + 1)) : ℚ)

end

end A279288.P12355520963645831932

namespace A279288

/-- `A304409(n+1)/gcd(A299822(n+1), A304409(n+1))` -/
def P12355520963645831932.Spec : Prop :=
  ∀ n, P12355520963645831932.a n = (A279288 (n + 1) : ℚ)

end A279288

/-!
# A279289: Numbers k such that phi(k) > tau(k).

The programs for A279289, there is no canonical definition to state claims against.
-/

/-! ## A279289.P6182405104006551255

`lt[A146292(n+1), A063070(n+1)]+1`
-/

namespace A279289.P6182405104006551255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146292 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063070 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A279289.P6182405104006551255

/-!
# A279290: Sum of cubes of nonprime divisors of n.

The programs for A279290, the canonical program `A279290.P4214688874557127316` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A279290 has offset 1).

The definition of A279290 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005064, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A279290.P4214688874557127316

`A001158(n+1)-A005064(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A279290

/-- `A001158(n+1)-A005064(n+1)` -/
def P4214688874557127316.Spec : Prop :=
  ∀ n, P4214688874557127316.a n = A279290 (n + 1)

theorem P4214688874557127316.correct : P4214688874557127316.Spec := by
  intro n
  simp only [A279290, Nat.add_sub_cancel]

end A279290

/-! ## A279290.P4566569746927034157

`∑{d}[n+1, (#-A061397(#))^3]`
-/

namespace A279290.P4566569746927034157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) - A061397 d) ^ 3

end

end A279290.P4566569746927034157

namespace A279290

/-- `∑{d}[n+1, (#-A061397(#))^3]` -/
def P4566569746927034157.Spec : Prop :=
  ∀ n, P4566569746927034157.a n = A279290 (n + 1)

end A279290

/-! ## A279290.P1252073961402931599

`∑{d}[n+1, A000578(A191558(#))]`
-/

namespace A279290.P1252073961402931599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000578 (A191558 d).toNat

end

end A279290.P1252073961402931599

namespace A279290

/-- `∑{d}[n+1, A000578(A191558(#))]` -/
def P1252073961402931599.Spec : Prop :=
  ∀ n, P1252073961402931599.a n = A279290 (n + 1)

end A279290

/-! ## A279290.P6674707594718450152

`∑{d}[n+1, A000578(#%A007918(#))]`
-/

namespace A279290.P6674707594718450152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000578 (Int.tmod (d : ℤ) (A007918 d)).toNat

end

end A279290.P6674707594718450152

namespace A279290

/-- `∑{d}[n+1, A000578(#%A007918(#))]` -/
def P6674707594718450152.Spec : Prop :=
  ∀ n, P6674707594718450152.a n = A279290 (n + 1)

end A279290

/-! ## A279290.P4656226586426879279

`A001158(n+1)-∑{p}[n+1, A000578(#)]`
-/

namespace A279290.P4656226586426879279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001158 (n + 1) - ∑ p ∈ Nat.primeFactors (f1 n), A000578 p

end

end A279290.P4656226586426879279

namespace A279290

/-- `A001158(n+1)-∑{p}[n+1, A000578(#)]` -/
def P4656226586426879279.Spec : Prop :=
  ∀ n, P4656226586426879279.a n = A279290 (n + 1)

end A279290

/-!
# A279291: a(n) = floor((k/phi(k) - (e^gamma)*loglog(k))*sqrt(log(k))) where k = A100966(n).

The programs for A279291, there is no canonical definition to state claims against.
-/

/-! ## A279291.P5331694467102188387

`A047654(A332673(3*(n+1))+2)`
-/

namespace A279291.P5331694467102188387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047654 (A332673 (3 * (n + 1)) + 2).toNat

end

end A279291.P5331694467102188387

/-! ## A279291.P12798340154969505169

`A000010(A143565(3*(n+1)))%4`
-/

namespace A279291.P12798340154969505169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A143565 (3 * (n + 1))).toNat) 4

end

end A279291.P12798340154969505169

/-! ## A279291.P11153262961325317172

`A133112(3*(n+1))%A194304(n+2)`
-/

namespace A279291.P11153262961325317172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133112 (3 * (n + 1))) (A194304 (n + 2))

end

end A279291.P11153262961325317172

/-! ## A279291.P5948863204433569993

`and(A204690(n), A335434(A250120(n)))`
-/

namespace A279291.P5948863204433569993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A204690 n) (A335434 (A250120 n).toNat)

end

end A279291.P5948863204433569993

/-! ## A279291.P3203640515933201727

`A114643(A052365(n+1))`
-/

namespace A279291.P3203640515933201727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114643 (A052365 (n + 1)).toNat

end

end A279291.P3203640515933201727

/-!
# A279292: Number of permutations of [n] having exactly three (possibly overlapping) doubledescents.

The programs for A279292, there is no canonical definition to state claims against.
-/

/-! ## A279292.P16167847729512876825

`A162975(A167499(2+n))`
-/

namespace A279292.P16167847729512876825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162975 (A167499 (2 + n)).toNat

end

end A279292.P16167847729512876825

/-!
# A279293: Number of permutations of [n] having exactly four (possibly overlapping) doubledescents.

The programs for A279293, there is no canonical definition to state claims against.
-/

/-! ## A279293.P12151917116633369327

`A162975(6+eq[4, row(n)-col(n)]-n)`
-/

namespace A279293.P12151917116633369327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162975 (6 + SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n - n)

end

end A279293.P12151917116633369327

/-!
# A279294: Number of permutations of [n] having exactly five (possibly overlapping) doubledescents.

The programs for A279294, there is no canonical definition to state claims against.
-/

/-! ## A279294.P14125279881291285645

`A162975(A056115(n)+22)`
-/

namespace A279294.P14125279881291285645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162975 (A056115 n + 22).toNat

end

end A279294.P14125279881291285645

/-!
# A279295: Number of permutations of [n] having exactly six (possibly overlapping) doubledescents.

The programs for A279295, there is no canonical definition to state claims against.
-/

/-! ## A279295.P4250166057861374013

`A162975(A000096(n+5)+9)`
-/

namespace A279295.P4250166057861374013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162975 (A000096 (n + 5) + 9).toNat

end

end A279295.P4250166057861374013

/-!
# A279296: Number of permutations of [n] having exactly seven (possibly overlapping) doubledescents.

The programs for A279296, there is no canonical definition to state claims against.
-/

/-! ## A279296.P4831986128948466211

`A162975(A167499(n+6)+4)`
-/

namespace A279296.P4831986128948466211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162975 (A167499 (n + 6) + 4).toNat

end

end A279296.P4831986128948466211

/-!
# A279297: Number of permutations of [n] having exactly eight (possibly overlapping) doubledescents.

The programs for A279297, there is no canonical definition to state claims against.
-/

/-! ## A279297.P7479935848429416552

`A162975(A000124(n+8)+9)`
-/

namespace A279297.P7479935848429416552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162975 (A000124 (n + 8) + 9).toNat

end

end A279297.P7479935848429416552

/-!
# A279298: Number of permutations of [n] having exactly nine (possibly overlapping) doubledescents.

The programs for A279298, there is no canonical definition to state claims against.
-/

/-! ## A279298.P17658893376074057284

`A162975(A000217(n+10)+1-n)`
-/

namespace A279298.P17658893376074057284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162975 (A000217 (n + 10) + 1 - (n : ℤ)).toNat

end

end A279298.P17658893376074057284

/-!
# A279299: Number of permutations of [n] having exactly ten (possibly overlapping) doubledescents.

The programs for A279299, there is no canonical definition to state claims against.
-/

/-! ## A279299.P5641485471891984279

`A162975(A166136(n+9)+6)`
-/

namespace A279299.P5641485471891984279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162975 (A166136 (n + 9) + 6).toNat

end

end A279299.P5641485471891984279

