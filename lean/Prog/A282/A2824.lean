import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A282400: Primes of the form n^2*2^n + 1.

The programs for A282400, there is no canonical definition to state claims against.
-/

/-! ## A282400.P4596626660263336725

`A248917(A058780(n+1))`
-/

namespace A282400.P4596626660263336725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248917 (A058780 (n + 1)).toNat

end

end A282400.P4596626660263336725

/-! ## A282400.P11456659505029957701

`A069291(n+1)+A007758(A058780(n+1))`
-/

namespace A282400.P11456659505029957701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069291 (n + 1) + A007758 (A058780 (n + 1)).toNat

end

end A282400.P11456659505029957701

/-! ## A282400.P7981122295057327159

`or(A007758(A058780(n+1)), A057078(3*n))`
-/

namespace A282400.P7981122295057327159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007758 (A058780 (n + 1)).toNat) (A057078 (3 * n))

end

end A282400.P7981122295057327159

/-! ## A282400.P7206552105707933194

`A057078(3*(n+1))+A007758(A058780(n+1))`
-/

namespace A282400.P7206552105707933194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057078 (3 * (n + 1)) + A007758 (A058780 (n + 1)).toNat

end

end A282400.P7206552105707933194

/-!
# A282408: Numbers k for which the number of odd members and the number of even members in the Collatz (3x+1) trajectory are both a perfect square.

The programs for A282408, there is no canonical definition to state claims against.
-/

/-! ## A282408.P16584007424670400299

`∑[A034886(A022167(2*n)²)]`
-/

namespace A282408.P16584007424670400299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034886 (A022167 (2 * n) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282408.P16584007424670400299

/-! ## A282408.P1643853179620618973

`∑[A266769(A014413(n+1)!)]`
-/

namespace A282408.P1643853179620618973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266769 (Nat.factorial (A014413 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282408.P1643853179620618973

/-!
# A282410: a(n) = binomial(2*p-1, p-1) modulo p^5, where p = prime(n).

The programs for A282410, there is no canonical definition to state claims against.
-/

/-! ## A282410.P8542982024390585964

`A001700(A006093(n+1))%A050997(n+1)`
-/

namespace A282410.P8542982024390585964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001700 (A006093 (n + 1)).toNat) (A050997 (n + 1))

end

end A282410.P8542982024390585964

/-! ## A282410.P7129741277860759098

`A088218(A095320(n+1))%A050997(n+1)`
-/

namespace A282410.P7129741277860759098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088218 (A095320 (n + 1)).toNat) (A050997 (n + 1))

end

end A282410.P7129741277860759098

/-! ## A282410.P11798610884476055239

`A088218(A216883(n+1))%A050997(n+1)`
-/

namespace A282410.P11798610884476055239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088218 (A216883 (n + 1)).toNat) (A050997 (n + 1))

end

end A282410.P11798610884476055239

/-! ## A282410.P7162663872638732622

`A088218(A216884(n+1))%A050997(n+1)`
-/

namespace A282410.P7162663872638732622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088218 (A216884 (n + 1)).toNat) (A050997 (n + 1))

end

end A282410.P7162663872638732622

/-! ## A282410.P677888679758038867

`A099908(A001248(n+1))%A050997(n+1)`
-/

namespace A282410.P677888679758038867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A099908 (A001248 (n + 1)).toNat) (A050997 (n + 1))

end

end A282410.P677888679758038867

/-!
# A282411: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the 5-celled von Neumann neighborhood.

The programs for A282411, the canonical program `A282411.P10088010066774626228` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282411 has offset 0).

The definition of A282411 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282411.P10571768037430441378

`ogf((1+x+10x^2-101x^3+100x^5)/(1-101x^2+100x^4))`
-/

namespace A282411.P10571768037430441378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 10, -101, 0, 100] [1, 0, -101, 0, 100] n

end

end A282411.P10571768037430441378

namespace A282411

/-- `ogf((1+x+10x^2-101x^3+100x^5)/(1-101x^2+100x^4))` -/
def P10571768037430441378.Spec : Prop :=
  ∀ n, P10571768037430441378.a n = A282411 n

end A282411

/-! ## A282411.P8718449642014675510

`A279118(n)+char[1]`
-/

namespace A282411.P8718449642014675510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279118 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A282411.P8718449642014675510

namespace A282411

/-- `A279118(n)+char[1]` -/
def P8718449642014675510.Spec : Prop :=
  ∀ n, P8718449642014675510.a n = A282411 n

end A282411

/-! ## A282411.P16276997405125596855

`A279118(n-char[1])`
-/

namespace A282411.P16276997405125596855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279118 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A282411.P16276997405125596855

namespace A282411

/-- `A279118(n-char[1])` -/
def P16276997405125596855.Spec : Prop :=
  ∀ n, P16276997405125596855.a n = A282411 n

end A282411

/-! ## A282411.P3604066524489034175

`A282412(n-char[1])`
-/

namespace A282411.P3604066524489034175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282412 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A282411.P3604066524489034175

namespace A282411

/-- `A282412(n-char[1])` -/
def P3604066524489034175.Spec : Prop :=
  ∀ n, P3604066524489034175.a n = A282411 n

end A282411

/-! ## A282411.P2033406721151703649

`A002275(C(n+1, lcm(2, n)))`
-/

namespace A282411.P2033406721151703649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (Nat.choose (n + 1) (Nat.lcm 2 n))

end

end A282411.P2033406721151703649

namespace A282411

/-- `A002275(C(n+1, lcm(2, n)))` -/
def P2033406721151703649.Spec : Prop :=
  ∀ n, P2033406721151703649.a n = A282411 n

end A282411

/-! ## A282411.P14778523577893787017

`floor(A290681(n)^(-1)^n)`
-/

namespace A282411.P14778523577893787017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A290681 n : ℚ) ^ ((-1) ^ n : ℤ)⌋

end

end A282411.P14778523577893787017

namespace A282411

/-- `floor(A290681(n)^(-1)^n)` -/
def P14778523577893787017.Spec : Prop :=
  ∀ n, P14778523577893787017.a n = A282411 n

end A282411

/-! ## A282411.P10088010066774626228

`∏{d}[1-n, #%2]*A002275(or(1, n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A282411

/-- `∏{d}[1-n, #%2]*A002275(or(1, n))` -/
def P10088010066774626228.Spec : Prop :=
  ∀ n, P10088010066774626228.a n = A282411 n

theorem P10088010066774626228.correct : P10088010066774626228.Spec := by
  intro n
  simp only [A282411]

end A282411

/-! ## A282411.P6997896442463872132

`A279118(n)^A057979(n)`
-/

namespace A282411.P6997896442463872132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A279118 n : ℚ) ^ (A057979 n : ℤ)

end

end A282411.P6997896442463872132

namespace A282411

/-- `A279118(n)^A057979(n)` -/
def P6997896442463872132.Spec : Prop :=
  ∀ n, P6997896442463872132.a n = (A282411 n : ℚ)

end A282411

/-! ## A282411.P16669629510606407599

`A282412(n)^A057979(n)`
-/

namespace A282411.P16669629510606407599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282412 n : ℚ) ^ (A057979 n : ℤ)

end

end A282411.P16669629510606407599

namespace A282411

/-- `A282412(n)^A057979(n)` -/
def P16669629510606407599.Spec : Prop :=
  ∀ n, P16669629510606407599.a n = (A282411 n : ℚ)

end A282411

/-! ## A282411.P15749913749969283116

`floor(ratio[A000042(A093178(n))])`
-/

namespace A282411.P15749913749969283116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A093178 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A282411.P15749913749969283116

namespace A282411

/-- `floor(ratio[A000042(A093178(n))])` -/
def P15749913749969283116.Spec : Prop :=
  ∀ n, P15749913749969283116.a n = A282411 n

end A282411

/-! ## A282411.P6332184549589846125

`A094026(floor(ratio[A266072(n)]))`
-/

namespace A282411.P6332184549589846125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266072 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094026 ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋.toNat

end

end A282411.P6332184549589846125

namespace A282411

/-- `A094026(floor(ratio[A266072(n)]))` -/
def P6332184549589846125.Spec : Prop :=
  ∀ n, P6332184549589846125.a n = A282411 n

end A282411

/-! ## A282411.P14406360465684223245

`char[A286815(n)]*A286828(n)`
-/

namespace A282411.P14406360465684223245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286815 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A286828 n

end

end A282411.P14406360465684223245

namespace A282411

/-- `char[A286815(n)]*A286828(n)` -/
def P14406360465684223245.Spec : Prop :=
  ∀ n, P14406360465684223245.a n = A282411 n

end A282411

/-! ## A282411.P12642899771773569924

`or(char[A000302(n)], A279118(n))`
-/

namespace A282411.P12642899771773569924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A279118 n)

end

end A282411.P12642899771773569924

namespace A282411

/-- `or(char[A000302(n)], A279118(n))` -/
def P12642899771773569924.Spec : Prop :=
  ∀ n, P12642899771773569924.a n = A282411 n

end A282411

/-! ## A282411.P10747467811902493380

`or(char[A282412(n)], A279118(n))`
-/

namespace A282411.P10747467811902493380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282412 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A279118 n)

end

end A282411.P10747467811902493380

namespace A282411

/-- `or(char[A282412(n)], A279118(n))` -/
def P10747467811902493380.Spec : Prop :=
  ∀ n, P10747467811902493380.a n = A282411 n

end A282411

/-! ## A282411.P7348021081966647191

`lcm(2, A282652(n))-A282652(n)`
-/

namespace A282411.P7348021081966647191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A282652 n) : ℤ) - A282652 n

end

end A282411.P7348021081966647191

namespace A282411

/-- `lcm(2, A282652(n))-A282652(n)` -/
def P7348021081966647191.Spec : Prop :=
  ∀ n, P7348021081966647191.a n = A282411 n

end A282411

/-! ## A282411.P8511394020859425907

`and(1, A282451(n))*A282451(n)`
-/

namespace A282411.P8511394020859425907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A282451 n) * A282451 n

end

end A282411.P8511394020859425907

namespace A282411

/-- `and(1, A282451(n))*A282451(n)` -/
def P8511394020859425907.Spec : Prop :=
  ∀ n, P8511394020859425907.a n = A282411 n

end A282411

/-! ## A282411.P8102339016358253878

`and(1, A282800(n))*A282800(n)`
-/

namespace A282411.P8102339016358253878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A282800 n) * A282800 n

end

end A282411.P8102339016358253878

namespace A282411

/-- `and(1, A282800(n))*A282800(n)` -/
def P8102339016358253878.Spec : Prop :=
  ∀ n, P8102339016358253878.a n = A282411 n

end A282411

/-! ## A282411.P540196513130919297

`A287191(∑{digits}[A287190(n+1), #])`
-/

namespace A282411.P540196513130919297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287191 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A282411.P540196513130919297

namespace A282411

/-- `A287191(∑{digits}[A287190(n+1), #])` -/
def P540196513130919297.Spec : Prop :=
  ∀ n, P540196513130919297.a n = A282411 n

end A282411

/-! ## A282411.P9926421299558705881

`A000042(A000265(n+1))*A266591(n)`
-/

namespace A282411.P9926421299558705881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A000265 (n + 1)).toNat * A266591 n

end

end A282411.P9926421299558705881

namespace A282411

/-- `A000042(A000265(n+1))*A266591(n)` -/
def P9926421299558705881.Spec : Prop :=
  ∀ n, P9926421299558705881.a n = A282411 n

end A282411

/-! ## A282411.P16672672178521522100

`A282413(n)+A279118(n)-A279872(n)`
-/

namespace A282411.P16672672178521522100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282413 n + A279118 n - A279872 n

end

end A282411.P16672672178521522100

namespace A282411

/-- `A282413(n)+A279118(n)-A279872(n)` -/
def P16672672178521522100.Spec : Prop :=
  ∀ n, P16672672178521522100.a n = A282411 n

end A282411

/-!
# A282412: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the 5-celled von Neumann neighborhood.

The programs for A282412, the canonical program `A282412.P8185400050348961788` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282412 has offset 0).

The definition of A282412 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282412.P17048895595019571867

`(1-char[2*n+3])*A282801(n)`
-/

namespace A282412.P17048895595019571867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * A282801 n

end

end A282412.P17048895595019571867

namespace A282412

/-- `(1-char[2*n+3])*A282801(n)` -/
def P17048895595019571867.Spec : Prop :=
  ∀ n, P17048895595019571867.a n = A282412 n

end A282412

/-! ## A282412.P15800463462350545370

`lcm(∑[10^n]-n%2, and(3, A290070(n)))`
-/

namespace A282412.P15800463462350545370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n % 2 : ℕ) : ℤ)) (Int.land 3 (A290070 n))

end

end A282412.P15800463462350545370

namespace A282412

/-- `lcm(∑[10^n]-n%2, and(3, A290070(n)))` -/
def P15800463462350545370.Spec : Prop :=
  ∀ n, (P15800463462350545370.a n : ℤ) = A282412 n

end A282412

/-! ## A282412.P4422766459599304178

`char[2+a(n-2)]*A286859(n)` with `a(0)=1, a(1)=-2, a(2)=1, a(3)=0, a(4)=0, a(5)=0`
-/

namespace A282412.P4422766459599304178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 1, 0, 0, 0] fun n f1 =>
  2 + f1 (n - 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A286859 n

end

end A282412.P4422766459599304178

namespace A282412

/-- `char[2+a(n-2)]*A286859(n)` -/
def P4422766459599304178.Spec : Prop :=
  ∀ n, P4422766459599304178.a n = A282412 n

end A282412

/-! ## A282412.P8185400050348961788

`lcm(A282411(n), A284352(n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A282412

/-- `lcm(A282411(n), A284352(n))` -/
def P8185400050348961788.Spec : Prop :=
  ∀ n, (P8185400050348961788.a n : ℤ) = A282412 n

theorem P8185400050348961788.correct : P8185400050348961788.Spec := by
  intro n
  simp only [A282412]

end A282412

/-! ## A282412.P9006526769293620182

`char[A124625(n)]*A286827(n)`
-/

namespace A282412.P9006526769293620182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124625 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A286827 n

end

end A282412.P9006526769293620182

namespace A282412

/-- `char[A124625(n)]*A286827(n)` -/
def P9006526769293620182.Spec : Prop :=
  ∀ n, P9006526769293620182.a n = A282412 n

end A282412

/-! ## A282412.P4118516099322229885

`char[A124625(n)]*A286859(n)`
-/

namespace A282412.P4118516099322229885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124625 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A286859 n

end

end A282412.P4118516099322229885

namespace A282412

/-- `char[A124625(n)]*A286859(n)` -/
def P4118516099322229885.Spec : Prop :=
  ∀ n, P4118516099322229885.a n = A282412 n

end A282412

/-! ## A282412.P11644251747968853745

`char[A266213(n)]*A282653(n)`
-/

namespace A282412.P11644251747968853745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266213 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A282653 n

end

end A282412.P11644251747968853745

namespace A282412

/-- `char[A266213(n)]*A282653(n)` -/
def P11644251747968853745.Spec : Prop :=
  ∀ n, P11644251747968853745.a n = A282412 n

end A282412

/-! ## A282412.P3647347137755410173

`char[A286815(n)]*A286827(n)`
-/

namespace A282412.P3647347137755410173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286815 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A286827 n

end

end A282412.P3647347137755410173

namespace A282412

/-- `char[A286815(n)]*A286827(n)` -/
def P3647347137755410173.Spec : Prop :=
  ∀ n, P3647347137755410173.a n = A282412 n

end A282412

/-! ## A282412.P4030399969969284439

`char[A286815(n)]*A286859(n)`
-/

namespace A282412.P4030399969969284439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286815 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A286859 n

end

end A282412.P4030399969969284439

namespace A282412

/-- `char[A286815(n)]*A286859(n)` -/
def P4030399969969284439.Spec : Prop :=
  ∀ n, P4030399969969284439.a n = A282412 n

end A282412

/-! ## A282412.P11393697807332569904

`A287194(n)%2*A286859(n)`
-/

namespace A282412.P11393697807332569904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287194 n) 2 * A286859 n

end

end A282412.P11393697807332569904

namespace A282412

/-- `A287194(n)%2*A286859(n)` -/
def P11393697807332569904.Spec : Prop :=
  ∀ n, P11393697807332569904.a n = A282412 n

end A282412

/-! ## A282412.P17670984715354466100

`and(1, A282451(n))*A282452(n)`
-/

namespace A282412.P17670984715354466100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A282451 n) * A282452 n

end

end A282412.P17670984715354466100

namespace A282412

/-- `and(1, A282451(n))*A282452(n)` -/
def P17670984715354466100.Spec : Prop :=
  ∀ n, P17670984715354466100.a n = A282412 n

end A282412

/-! ## A282412.P9394455392134281881

`A010052(A002620(n))*A290680(n)`
-/

namespace A282412.P9394455392134281881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A002620 n).toNat * A290680 n

end

end A282412.P9394455392134281881

namespace A282412

/-- `A010052(A002620(n))*A290680(n)` -/
def P9394455392134281881.Spec : Prop :=
  ∀ n, P9394455392134281881.a n = A282412 n

end A282412

/-! ## A282412.P8441245963854699317

`A290232(n)%A283352(A141310(n))`
-/

namespace A282412.P8441245963854699317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290232 n) (A283352 (A141310 n).toNat)

end

end A282412.P8441245963854699317

namespace A282412

/-- `A290232(n)%A283352(A141310(n))` -/
def P8441245963854699317.Spec : Prop :=
  ∀ n, P8441245963854699317.a n = A282412 n

end A282412

/-! ## A282412.P458925017878026850

`A139709(A001511(n+1))*A282411(n)`
-/

namespace A282412.P458925017878026850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139709 (A001511 (n + 1)).toNat * A282411 n

end

end A282412.P458925017878026850

namespace A282412

/-- `A139709(A001511(n+1))*A282411(n)` -/
def P458925017878026850.Spec : Prop :=
  ∀ n, P458925017878026850.a n = A282412 n

end A282412

/-!
# A282413: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the 5-celled von Neumann neighborhood.

The programs for A282413, the canonical program `A282413.P17968644224377692567` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282413 has offset 0).

The definition of A282413 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282413.P17968644224377692567

`ogf((1+x+2x^2-5x^3+4x^5)/(1-5x^2+4x^4))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282413

/-- `ogf((1+x+2x^2-5x^3+4x^5)/(1-5x^2+4x^4))` -/
def P17968644224377692567.Spec : Prop :=
  ∀ n, P17968644224377692567.a n = A282413 n

theorem P17968644224377692567.correct : P17968644224377692567.Spec := by
  intro n
  simp only [A282413]

end A282413

/-! ## A282413.P14523618249541652384

`5*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=1, a(2)=7, a(3)=0, a(4)=31, a(5)=0`
-/

namespace A282413.P14523618249541652384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 7, 0, 31, 0] fun n a =>
  5 * a (n - 2) - 4 * a (n - 4)

end

end A282413.P14523618249541652384

namespace A282413

/-- `5*a(n-2)-4*a(n-4)` -/
def P14523618249541652384.Spec : Prop :=
  ∀ n, P14523618249541652384.a n = A282413 n

/-- Found by the tactic `generating_function`. -/
theorem P14523618249541652384.correct : P14523618249541652384.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A282413, Nat.add_sub_cancel, A282413.P14523618249541652384.a, A282413.P17968644224377692567.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A282413

/-! ## A282413.P4748500429362731034

`char[1]+gcd(2, n)^(n+1)-1`
-/

namespace A282413.P4748500429362731034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ((Nat.gcd 2 n ^ (n + 1) : ℤ) - 1)

end

end A282413.P4748500429362731034

namespace A282413

/-- `char[1]+gcd(2, n)^(n+1)-1` -/
def P4748500429362731034.Spec : Prop :=
  ∀ n, P4748500429362731034.a n = A282413 n

end A282413

/-! ## A282413.P17726046742436541727

`char[1]+∑[(-1)^n]*∑[2^n]`
-/

namespace A282413.P17726046742436541727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (∑ j ∈ Finset.range (n + 1), f2 j) * ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A282413.P17726046742436541727

namespace A282413

/-- `char[1]+∑[(-1)^n]*∑[2^n]` -/
def P17726046742436541727.Spec : Prop :=
  ∀ n, P17726046742436541727.a n = A282413 n

end A282413

/-! ## A282413.P10704987974773989512

`A279872(n-char[1])`
-/

namespace A282413.P10704987974773989512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279872 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A282413.P10704987974773989512

namespace A282413

/-- `A279872(n-char[1])` -/
def P10704987974773989512.Spec : Prop :=
  ∀ n, P10704987974773989512.a n = A282413 n

end A282413

/-! ## A282413.P2474838972067833485

`A282414(n-char[1])`
-/

namespace A282413.P2474838972067833485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282414 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A282413.P2474838972067833485

namespace A282413

/-- `A282414(n-char[1])` -/
def P2474838972067833485.Spec : Prop :=
  ∀ n, P2474838972067833485.a n = A282413 n

end A282413

/-! ## A282413.P14993595246106828850

`or(char[1], A279872(n))`
-/

namespace A282413.P14993595246106828850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A279872 n)

end

end A282413.P14993595246106828850

namespace A282413

/-- `or(char[1], A279872(n))` -/
def P14993595246106828850.Spec : Prop :=
  ∀ n, P14993595246106828850.a n = A282413 n

end A282413

/-! ## A282413.P14982520357926675033

`A000225(round(ratio[n^(n%2)]))`
-/

namespace A282413.P14982520357926675033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (SequenceMachineLib.roundAway ((f1 (n + 1) : ℚ) / (f1 n : ℚ))).toNat

end

end A282413.P14982520357926675033

namespace A282413

/-- `A000225(round(ratio[n^(n%2)]))` -/
def P14982520357926675033.Spec : Prop :=
  ∀ n, P14982520357926675033.a n = A282413 n

end A282413

/-! ## A282413.P6482028222670953842

`A084181(n)*A266591(n)`
-/

namespace A282413.P6482028222670953842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084181 n * A266591 n

end

end A282413.P6482028222670953842

namespace A282413

/-- `A084181(n)*A266591(n)` -/
def P6482028222670953842.Spec : Prop :=
  ∀ n, P6482028222670953842.a n = A282413 n

end A282413

/-! ## A282413.P13705060964621710367

`A266591(n)*A282453(n)`
-/

namespace A282413.P13705060964621710367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A282453 n

end

end A282413.P13705060964621710367

namespace A282413

/-- `A266591(n)*A282453(n)` -/
def P13705060964621710367.Spec : Prop :=
  ∀ n, P13705060964621710367.a n = A282413 n

end A282413

/-! ## A282413.P3073311862518248333

`A266591(n)*A282654(n)`
-/

namespace A282413.P3073311862518248333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A282654 n

end

end A282413.P3073311862518248333

namespace A282413

/-- `A266591(n)*A282654(n)` -/
def P3073311862518248333.Spec : Prop :=
  ∀ n, P3073311862518248333.a n = A282413 n

end A282413

/-! ## A282413.P1992003366193654770

`A266591(n)*A282802(n)`
-/

namespace A282413.P1992003366193654770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A282802 n

end

end A282413.P1992003366193654770

namespace A282413

/-- `A266591(n)*A282802(n)` -/
def P1992003366193654770.Spec : Prop :=
  ∀ n, P1992003366193654770.a n = A282413 n

end A282413

/-! ## A282413.P15825920196156343215

`A266591(n)*A284353(n)`
-/

namespace A282413.P15825920196156343215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A284353 n

end

end A282413.P15825920196156343215

namespace A282413

/-- `A266591(n)*A284353(n)` -/
def P15825920196156343215.Spec : Prop :=
  ∀ n, P15825920196156343215.a n = A282413 n

end A282413

/-! ## A282413.P7032372290542508809

`A266591(n)*A286830(n)`
-/

namespace A282413.P7032372290542508809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A286830 n

end

end A282413.P7032372290542508809

namespace A282413

/-- `A266591(n)*A286830(n)` -/
def P7032372290542508809.Spec : Prop :=
  ∀ n, P7032372290542508809.a n = A282413 n

end A282413

/-! ## A282413.P10482100992910494036

`A266591(n)*A286862(n)`
-/

namespace A282413.P10482100992910494036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A286862 n

end

end A282413.P10482100992910494036

namespace A282413

/-- `A266591(n)*A286862(n)` -/
def P10482100992910494036.Spec : Prop :=
  ∀ n, P10482100992910494036.a n = A282413 n

end A282413

/-! ## A282413.P1170588193005959806

`A266591(n)*A290235(n)`
-/

namespace A282413.P1170588193005959806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A290235 n

end

end A282413.P1170588193005959806

namespace A282413

/-- `A266591(n)*A290235(n)` -/
def P1170588193005959806.Spec : Prop :=
  ∀ n, P1170588193005959806.a n = A282413 n

end A282413

/-! ## A282413.P15750625412007610440

`A266591(n)*A290683(n)`
-/

namespace A282413.P15750625412007610440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A290683 n

end

end A282413.P15750625412007610440

namespace A282413

/-- `A266591(n)*A290683(n)` -/
def P15750625412007610440.Spec : Prop :=
  ∀ n, P15750625412007610440.a n = A282413 n

end A282413

/-! ## A282413.P15062770677110816674

`A282414(n)/A000034(n)`
-/

namespace A282413.P15062770677110816674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282414 n : ℚ) / (A000034 n : ℚ)

end

end A282413.P15062770677110816674

namespace A282413

/-- `A282414(n)/A000034(n)` -/
def P15062770677110816674.Spec : Prop :=
  ∀ n, P15062770677110816674.a n = (A282413 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15062770677110816674.correct : P15062770677110816674.Spec := by
  sequence_tactic Tactics.window7_closers_references [A282413] [A282413.P15062770677110816674.a, A282413.P17968644224377692567.a] [A000034, A000034.P10773112074177680709.a, A282414, A282414.P4850476856454499360.a]

end A282413

/-! ## A282413.P722268773948673687

`A282414(n)/A028920(n)`
-/

namespace A282413.P722268773948673687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282414 n : ℚ) / (A028920 n : ℚ)

end

end A282413.P722268773948673687

namespace A282413

/-- `A282414(n)/A028920(n)` -/
def P722268773948673687.Spec : Prop :=
  ∀ n, P722268773948673687.a n = (A282413 n : ℚ)

end A282413

/-! ## A282413.P10282279772390706344

`A282414(n)/A062557(n)`
-/

namespace A282413.P10282279772390706344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282414 n : ℚ) / (A062557 n : ℚ)

end

end A282413.P10282279772390706344

namespace A282413

/-- `A282414(n)/A062557(n)` -/
def P10282279772390706344.Spec : Prop :=
  ∀ n, P10282279772390706344.a n = (A282413 n : ℚ)

end A282413

/-!
# A282414: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the 5-celled von Neumann neighborhood.

The programs for A282414, the canonical program `A282414.P4850476856454499360` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282414 has offset 0).

The definition of A282414 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282414.P2313252890667413516

`ogf((1+2x+2x^2-10x^3+8x^5)/(1-5x^2+4x^4))`
-/

namespace A282414.P2313252890667413516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, -10, 0, 8] [1, 0, -5, 0, 4] n

end

end A282414.P2313252890667413516

namespace A282414

/-- `ogf((1+2x+2x^2-10x^3+8x^5)/(1-5x^2+4x^4))` -/
def P2313252890667413516.Spec : Prop :=
  ∀ n, P2313252890667413516.a n = A282414 n

/-- Found by the tactic `generating_function`. -/
theorem P2313252890667413516.correct : P2313252890667413516.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A282414, Nat.add_sub_cancel, A282414.P2313252890667413516.a, A282414.P4850476856454499360.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A282414

/-! ## A282414.P4850476856454499360

`5*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=0, a(4)=31, a(5)=0`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282414

/-- `5*a(n-2)-4*a(n-4)` -/
def P4850476856454499360.Spec : Prop :=
  ∀ n, P4850476856454499360.a n = A282414 n

theorem P4850476856454499360.correct : P4850476856454499360.Spec := by
  intro n
  simp only [A282414]

end A282414

/-! ## A282414.P14261743032010601130

`a(n-2)%2*∑[2^n]` with `a(0)=1, a(1)=2`
-/

namespace A282414.P14261743032010601130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) % 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A282414.P14261743032010601130

namespace A282414

/-- `a(n-2)%2*∑[2^n]` -/
def P14261743032010601130.Spec : Prop :=
  ∀ n, (P14261743032010601130.a n : ℤ) = A282414 n

end A282414

/-! ## A282414.P4256200173763077937

`a((n+1)%2)^(n+1)-1` with `a(0)=1, a(1)=2`
-/

namespace A282414.P4256200173763077937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a ((n + 1) % 2) ^ (n + 1) - 1

end

end A282414.P4256200173763077937

namespace A282414

/-- `a((n+1)%2)^(n+1)-1` -/
def P4256200173763077937.Spec : Prop :=
  ∀ n, P4256200173763077937.a n = A282414 n

end A282414

/-! ## A282414.P1535212652677939203

`gcd(2, a(n-1))^(n+1)-1` with `a(0)=1, a(1)=2`
-/

namespace A282414.P1535212652677939203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (Int.gcd 2 (a (n - 1)) ^ (n + 1) : ℤ) - 1

end

end A282414.P1535212652677939203

namespace A282414

/-- `gcd(2, a(n-1))^(n+1)-1` -/
def P1535212652677939203.Spec : Prop :=
  ∀ n, P1535212652677939203.a n = A282414 n

end A282414

/-! ## A282414.P5582843500919984990

`C(n, a(n-1))*∑[2*a(n-1)]-char[1]` with `a(0)=1`
-/

namespace A282414.P5582843500919984990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((Nat.choose n (a (n - 1)).toNat * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A282414.P5582843500919984990

namespace A282414

/-- `C(n, a(n-1))*∑[2*a(n-1)]-char[1]` -/
def P5582843500919984990.Spec : Prop :=
  ∀ n, P5582843500919984990.a n = A282414 n

end A282414

/-! ## A282414.P13738167141377848776

`A282413(n)+char[1]`
-/

namespace A282414.P13738167141377848776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282413 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A282414.P13738167141377848776

namespace A282414

/-- `A282413(n)+char[1]` -/
def P13738167141377848776.Spec : Prop :=
  ∀ n, P13738167141377848776.a n = A282414 n

end A282414

/-! ## A282414.P17167985289152573997

`C(n, a(n-1))*A000225(n+1)` with `a(0)=1, a(1)=2`
-/

namespace A282414.P17167985289152573997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (Nat.choose n (a (n - 1)).toNat : ℤ) * A000225 (n + 1)

end

end A282414.P17167985289152573997

namespace A282414

/-- `C(n, a(n-1))*A000225(n+1)` -/
def P17167985289152573997.Spec : Prop :=
  ∀ n, P17167985289152573997.a n = A282414 n

end A282414

/-! ## A282414.P13254244855473683709

`A000034(n)*A282413(n)`
-/

namespace A282414.P13254244855473683709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A282413 n

end

end A282414.P13254244855473683709

namespace A282414

/-- `A000034(n)*A282413(n)` -/
def P13254244855473683709.Spec : Prop :=
  ∀ n, P13254244855473683709.a n = A282414 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13254244855473683709.correct : P13254244855473683709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282414] [A282414.P13254244855473683709.a, A282414.P4850476856454499360.a] [A000034, A000034.P10773112074177680709.a, A282413, A282413.P17968644224377692567.a]

end A282414

/-! ## A282414.P2629088121397451529

`A028920(n)*A282413(n)`
-/

namespace A282414.P2629088121397451529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028920 n * A282413 n

end

end A282414.P2629088121397451529

namespace A282414

/-- `A028920(n)*A282413(n)` -/
def P2629088121397451529.Spec : Prop :=
  ∀ n, P2629088121397451529.a n = A282414 n

end A282414

/-! ## A282414.P4737947193654575656

`A062557(n)*A282413(n)`
-/

namespace A282414.P4737947193654575656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062557 n * A282413 n

end

end A282414.P4737947193654575656

namespace A282414

/-- `A062557(n)*A282413(n)` -/
def P4737947193654575656.Spec : Prop :=
  ∀ n, P4737947193654575656.a n = A282414 n

end A282414

/-! ## A282414.P7879218299964986736

`A071222(n)*A282413(n)`
-/

namespace A282414.P7879218299964986736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071222 n * A282413 n

end

end A282414.P7879218299964986736

namespace A282414

/-- `A071222(n)*A282413(n)` -/
def P7879218299964986736.Spec : Prop :=
  ∀ n, P7879218299964986736.a n = A282414 n

end A282414

/-! ## A282414.P15552904489345209411

`A072345(n)*A282413(n)`
-/

namespace A282414.P15552904489345209411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072345 n * A282413 n

end

end A282414.P15552904489345209411

namespace A282414

/-- `A072345(n)*A282413(n)` -/
def P15552904489345209411.Spec : Prop :=
  ∀ n, P15552904489345209411.a n = A282414 n

end A282414

/-! ## A282414.P10155774593679883815

`A094360(n)*A266591(n)`
-/

namespace A282414.P10155774593679883815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094360 n * A266591 n

end

end A282414.P10155774593679883815

namespace A282414

/-- `A094360(n)*A266591(n)` -/
def P10155774593679883815.Spec : Prop :=
  ∀ n, P10155774593679883815.a n = A282414 n

end A282414

/-! ## A282414.P12761148694552063239

`A129110(n)*A282413(n)`
-/

namespace A282414.P12761148694552063239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129110 n * A282413 n

end

end A282414.P12761148694552063239

namespace A282414

/-- `A129110(n)*A282413(n)` -/
def P12761148694552063239.Spec : Prop :=
  ∀ n, P12761148694552063239.a n = A282414 n

end A282414

/-! ## A282414.P11498586691313625083

`A133186(n)*A282413(n)`
-/

namespace A282414.P11498586691313625083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133186 n * A282413 n

end

end A282414.P11498586691313625083

namespace A282414

/-- `A133186(n)*A282413(n)` -/
def P11498586691313625083.Spec : Prop :=
  ∀ n, P11498586691313625083.a n = A282414 n

end A282414

/-! ## A282414.P8237882308609464551

`A178562(n)*A282413(n)`
-/

namespace A282414.P8237882308609464551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178562 n * A282413 n

end

end A282414.P8237882308609464551

namespace A282414

/-- `A178562(n)*A282413(n)` -/
def P8237882308609464551.Spec : Prop :=
  ∀ n, P8237882308609464551.a n = A282414 n

end A282414

/-! ## A282414.P5544130751169639055

`A263845(n)*A282413(n)`
-/

namespace A282414.P5544130751169639055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263845 n * A282413 n

end

end A282414.P5544130751169639055

namespace A282414

/-- `A263845(n)*A282413(n)` -/
def P5544130751169639055.Spec : Prop :=
  ∀ n, P5544130751169639055.a n = A282414 n

end A282414

/-! ## A282414.P18168108681349369894

`A266303(n)*A282413(n)`
-/

namespace A282414.P18168108681349369894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266303 n * A282413 n

end

end A282414.P18168108681349369894

namespace A282414

/-- `A266303(n)*A282413(n)` -/
def P18168108681349369894.Spec : Prop :=
  ∀ n, P18168108681349369894.a n = A282414 n

end A282414

/-! ## A282414.P5270195472383597189

`A266591(n)*A282454(n)`
-/

namespace A282414.P5270195472383597189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266591 n * A282454 n

end

end A282414.P5270195472383597189

namespace A282414

/-- `A266591(n)*A282454(n)` -/
def P5270195472383597189.Spec : Prop :=
  ∀ n, P5270195472383597189.a n = A282414 n

end A282414

/-!
# A282415: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 469", based on the 5-celled von Neumann neighborhood.

The programs for A282415, the canonical program `A282415.P3467170783009879874` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282415 has offset 0).

The definition of A282415 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282415.P7452647211166642291

`A279877(n)+char[2]`
-/

namespace A282415.P7452647211166642291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279877 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A282415.P7452647211166642291

namespace A282415

/-- `A279877(n)+char[2]` -/
def P7452647211166642291.Spec : Prop :=
  ∀ n, P7452647211166642291.a n = A282415 n

end A282415

/-! ## A282415.P13157308639748952798

`or(A185012(n), A279877(n))`
-/

namespace A282415.P13157308639748952798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A185012 n) (A279877 n)

end

end A282415.P13157308639748952798

namespace A282415

/-- `or(A185012(n), A279877(n))` -/
def P13157308639748952798.Spec : Prop :=
  ∀ n, P13157308639748952798.a n = A282415 n

end A282415

/-! ## A282415.P3934509940490630407

`or(log2(A040001(n)), A279877(n))`
-/

namespace A282415.P3934509940490630407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway (Real.logb 2 (A040001 n : ℝ))) (A279877 n)

end

end A282415.P3934509940490630407

namespace A282415

/-- `or(log2(A040001(n)), A279877(n))` -/
def P3934509940490630407.Spec : Prop :=
  ∀ n, P3934509940490630407.a n = A282415 n

end A282415

/-! ## A282415.P3467170783009879874

`A278753(n)+Δ[A289404(n)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A282415

/-- `A278753(n)+Δ[A289404(n)]` -/
def P3467170783009879874.Spec : Prop :=
  ∀ n, P3467170783009879874.a n = A282415 n

theorem P3467170783009879874.correct : P3467170783009879874.Spec := by
  intro n
  simp only [A282415]

end A282415

/-! ## A282415.P5871796888273847558

`or(Δ[A000194(n)], A279877(n))`
-/

namespace A282415.P5871796888273847558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A279877 n)

end

end A282415.P5871796888273847558

namespace A282415

/-- `or(Δ[A000194(n)], A279877(n))` -/
def P5871796888273847558.Spec : Prop :=
  ∀ n, P5871796888273847558.a n = A282415 n

end A282415

/-! ## A282415.P13343794059761374211

`or(char[A005843(n)], A279877(n))`
-/

namespace A282415.P13343794059761374211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A279877 n)

end

end A282415.P13343794059761374211

namespace A282415

/-- `or(char[A005843(n)], A279877(n))` -/
def P13343794059761374211.Spec : Prop :=
  ∀ n, P13343794059761374211.a n = A282415 n

end A282415

/-! ## A282415.P16602979905606458677

`or(char[A052957(n)], A279877(n))`
-/

namespace A282415.P16602979905606458677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052957 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A279877 n)

end

end A282415.P16602979905606458677

namespace A282415

/-- `or(char[A052957(n)], A279877(n))` -/
def P16602979905606458677.Spec : Prop :=
  ∀ n, P16602979905606458677.a n = A282415 n

end A282415

/-! ## A282415.P3945405873678172702

`or(char[A237420(n)], A279877(n))`
-/

namespace A282415.P3945405873678172702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237420 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A279877 n)

end

end A282415.P3945405873678172702

namespace A282415

/-- `or(char[A237420(n)], A279877(n))` -/
def P3945405873678172702.Spec : Prop :=
  ∀ n, P3945405873678172702.a n = A282415 n

end A282415

/-! ## A282415.P4976122713741229698

`or(A000035(n+1), A279877(n))`
-/

namespace A282415.P4976122713741229698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000035 (n + 1)) (A279877 n)

end

end A282415.P4976122713741229698

namespace A282415

/-- `or(A000035(n+1), A279877(n))` -/
def P4976122713741229698.Spec : Prop :=
  ∀ n, P4976122713741229698.a n = A282415 n

end A282415

/-! ## A282415.P16021461779055465553

`or(1, A279877(n))-A000035(n)`
-/

namespace A282415.P16021461779055465553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A279877 n) - A000035 n

end

end A282415.P16021461779055465553

namespace A282415

/-- `or(1, A279877(n))-A000035(n)` -/
def P16021461779055465553.Spec : Prop :=
  ∀ n, P16021461779055465553.a n = A282415 n

end A282415

/-! ## A282415.P16624975339752530751

`or(A192490(A017017(n)), A279877(n))`
-/

namespace A282415.P16624975339752530751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A192490 (A017017 n).toNat) (A279877 n)

end

end A282415.P16624975339752530751

namespace A282415

/-- `or(A192490(A017017(n)), A279877(n))` -/
def P16624975339752530751.Spec : Prop :=
  ∀ n, P16624975339752530751.a n = A282415 n

end A282415

/-! ## A282415.P10897792896019280666

`A286507(A193356(n+2))*A289404(n)`
-/

namespace A282415.P10897792896019280666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286507 (A193356 (n + 2)).toNat * A289404 n

end

end A282415.P10897792896019280666

namespace A282415

/-- `A286507(A193356(n+2))*A289404(n)` -/
def P10897792896019280666.Spec : Prop :=
  ∀ n, P10897792896019280666.a n = A282415 n

end A282415

/-!
# A282416: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 469", based on the 5-celled von Neumann neighborhood.

The programs for A282416, the canonical program `A282416.P15373099460086230700` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282416 has offset 0).

The definition of A282416 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282416.P5491572570933708041

`round(A282415(n+1)/10)`
-/

namespace A282416.P5491572570933708041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A282415 (n + 1) : ℚ) / 10)

end

end A282416.P5491572570933708041

namespace A282416

/-- `round(A282415(n+1)/10)` -/
def P5491572570933708041.Spec : Prop :=
  ∀ n, P5491572570933708041.a n = A282416 n

end A282416

/-! ## A282416.P12339954335602948212

`gcd(11, A286772(n)²)*A279878(n)`
-/

namespace A282416.P12339954335602948212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 11 (A286772 n ^ 2) : ℤ) * A279878 n

end

end A282416.P12339954335602948212

namespace A282416

/-- `gcd(11, A286772(n)²)*A279878(n)` -/
def P12339954335602948212.Spec : Prop :=
  ∀ n, P12339954335602948212.a n = A282416 n

end A282416

/-! ## A282416.P14983204658489136354

`A285541(n)%(A285540(n+1)-1)`
-/

namespace A282416.P14983204658489136354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A285541 n) (A285540 (n + 1) - 1)

end

end A282416.P14983204658489136354

namespace A282416

/-- `A285541(n)%(A285540(n+1)-1)` -/
def P14983204658489136354.Spec : Prop :=
  ∀ n, P14983204658489136354.a n = A282416 n

end A282416

/-! ## A282416.P3772219645367400175

`A290233(n)-A002275(A142150(n))`
-/

namespace A282416.P3772219645367400175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290233 n - A002275 (A142150 n).toNat

end

end A282416.P3772219645367400175

namespace A282416

/-- `A290233(n)-A002275(A142150(n))` -/
def P3772219645367400175.Spec : Prop :=
  ∀ n, P3772219645367400175.a n = A282416 n

end A282416

/-! ## A282416.P10099596372597332994

`A288662(n)+Δ[A002275(A065033(n))]`
-/

namespace A282416.P10099596372597332994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (A065033 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288662 n + (f1 (n + 1) - f1 n)

end

end A282416.P10099596372597332994

namespace A282416

/-- `A288662(n)+Δ[A002275(A065033(n))]` -/
def P10099596372597332994.Spec : Prop :=
  ∀ n, P10099596372597332994.a n = A282416 n

end A282416

/-! ## A282416.P15373099460086230700

`A286507(A193356(n+1))*A289404(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A282416

/-- `A286507(A193356(n+1))*A289404(n)` -/
def P15373099460086230700.Spec : Prop :=
  ∀ n, P15373099460086230700.a n = A282416 n

theorem P15373099460086230700.correct : P15373099460086230700.Spec := by
  intro n
  simp only [A282416]

end A282416

/-! ## A282416.P16173824651315273092

`A285541(n)%A004643(A133090(n+1))`
-/

namespace A282416.P16173824651315273092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A285541 n) (A004643 (A133090 (n + 1)).toNat)

end

end A282416.P16173824651315273092

namespace A282416

/-- `A285541(n)%A004643(A133090(n+1))` -/
def P16173824651315273092.Spec : Prop :=
  ∀ n, P16173824651315273092.a n = A282416 n

end A282416

/-! ## A282416.P15186547770932493287

`gcd(A267614(n), A286772(n))*A279878(n)`
-/

namespace A282416.P15186547770932493287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A267614 n) (A286772 n) : ℤ) * A279878 n

end

end A282416.P15186547770932493287

namespace A282416

/-- `gcd(A267614(n), A286772(n))*A279878(n)` -/
def P15186547770932493287.Spec : Prop :=
  ∀ n, P15186547770932493287.a n = A282416 n

end A282416

/-! ## A282416.P9456342189023269965

`A000042(n+1)+A057428(n)*A288661(n)`
-/

namespace A282416.P9456342189023269965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A057428 n * A288661 n

end

end A282416.P9456342189023269965

namespace A282416

/-- `A000042(n+1)+A057428(n)*A288661(n)` -/
def P9456342189023269965.Spec : Prop :=
  ∀ n, P9456342189023269965.a n = A282416 n

end A282416

/-! ## A282416.P14634460421247140642

`A278754(xor(1, n+1))`
-/

namespace A282416.P14634460421247140642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278754 (Nat.xor 1 (n + 1))

end

end A282416.P14634460421247140642

namespace A282416

/-- `A278754(xor(1, n+1))` -/
def P14634460421247140642.Spec : Prop :=
  ∀ n, P14634460421247140642.a n = A282416 n

end A282416

/-!
# A282417: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 469", based on the 5-celled von Neumann neighborhood.

The programs for A282417, the canonical program `A282417.P1547961641862508463` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282417 has offset 0).

The definition of A282417 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282417.P2124325222756477124

`ogf((1+2x-4x^2-2x^3)/(1-7x^2+14x^4-8x^6))`
-/

namespace A282417.P2124325222756477124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -4, -2] [1, 0, -7, 0, 14, 0, -8] n

end

end A282417.P2124325222756477124

namespace A282417

/-- `ogf((1+2x-4x^2-2x^3)/(1-7x^2+14x^4-8x^6))` -/
def P2124325222756477124.Spec : Prop :=
  ∀ n, P2124325222756477124.a n = A282417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2124325222756477124.correct : P2124325222756477124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282417] [A282417.P2124325222756477124.a, A282417.P1547961641862508463.a] [A052551, A052551.P12451787209951696191.a, A072345, A072345.P14018415858760845876.a]

end A282417

/-! ## A282417.P11943063328191584872

`7*a(n-2)-14*a(n-4)+8*a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=12, a(4)=7, a(5)=56`
-/

namespace A282417.P11943063328191584872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 12, 7, 56] fun n a =>
  7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6)

end

end A282417.P11943063328191584872

namespace A282417

/-- `7*a(n-2)-14*a(n-4)+8*a(n-6)` -/
def P11943063328191584872.Spec : Prop :=
  ∀ n, P11943063328191584872.a n = A282417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11943063328191584872.correct : P11943063328191584872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282417] [A282417.P11943063328191584872.a, A282417.P1547961641862508463.a] [A052551, A052551.P12451787209951696191.a, A072345, A072345.P14018415858760845876.a]

end A282417

/-! ## A282417.P18386244186686537371

`lcm(2^(∑[n]%(n+1)), Δ[2^(∑[n]%(n+1))])`
-/

namespace A282417.P18386244186686537371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ ((∑ j ∈ Finset.range (n + 1), f3 j) % (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ ((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1)) : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A282417.P18386244186686537371

namespace A282417

/-- `lcm(2^(∑[n]%(n+1)), Δ[2^(∑[n]%(n+1))])` -/
def P18386244186686537371.Spec : Prop :=
  ∀ n, (P18386244186686537371.a n : ℤ) = A282417 n

end A282417

/-! ## A282417.P18046119000350340172

`A279879(n)+char[2]`
-/

namespace A282417.P18046119000350340172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279879 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A282417.P18046119000350340172

namespace A282417

/-- `A279879(n)+char[2]` -/
def P18046119000350340172.Spec : Prop :=
  ∀ n, P18046119000350340172.a n = A282417 n

end A282417

/-! ## A282417.P1547961641862508463

`A052551(n)*A072345(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A282417

/-- `A052551(n)*A072345(n)` -/
def P1547961641862508463.Spec : Prop :=
  ∀ n, P1547961641862508463.a n = A282417 n

theorem P1547961641862508463.correct : P1547961641862508463.Spec := by
  intro n
  simp only [A282417]

end A282417

/-! ## A282417.P8150019541044423166

`A094024(n)*A097110(n)`
-/

namespace A282417.P8150019541044423166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094024 n * A097110 n

end

end A282417.P8150019541044423166

namespace A282417

/-- `A094024(n)*A097110(n)` -/
def P8150019541044423166.Spec : Prop :=
  ∀ n, P8150019541044423166.a n = A282417 n

end A282417

/-! ## A282417.P7850113240463565176

`lcm(A075427(n), A097110(n))`
-/

namespace A282417.P7850113240463565176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A075427 n) (A097110 n)

end

end A282417.P7850113240463565176

namespace A282417

/-- `lcm(A075427(n), A097110(n))` -/
def P7850113240463565176.Spec : Prop :=
  ∀ n, (P7850113240463565176.a n : ℤ) = A282417 n

end A282417

/-! ## A282417.P7020226560145365817

`or(A059841(n), A279879(n))`
-/

namespace A282417.P7020226560145365817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A059841 n) (A279879 n)

end

end A282417.P7020226560145365817

namespace A282417

/-- `or(A059841(n), A279879(n))` -/
def P7020226560145365817.Spec : Prop :=
  ∀ n, P7020226560145365817.a n = A282417 n

end A282417

/-! ## A282417.P1129606330666813215

`or(A077896(n), A279879(n))`
-/

namespace A282417.P1129606330666813215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A077896 n) (A279879 n)

end

end A282417.P1129606330666813215

namespace A282417

/-- `or(A077896(n), A279879(n))` -/
def P1129606330666813215.Spec : Prop :=
  ∀ n, P1129606330666813215.a n = A282417 n

end A282417

/-! ## A282417.P8158459756216870738

`or(A142150(n), A279879(n))`
-/

namespace A282417.P8158459756216870738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A142150 n) (A279879 n)

end

end A282417.P8158459756216870738

namespace A282417

/-- `or(A142150(n), A279879(n))` -/
def P8158459756216870738.Spec : Prop :=
  ∀ n, P8158459756216870738.a n = A282417 n

end A282417

/-! ## A282417.P10156958753989968382

`or(A279879(n), A288663(n))`
-/

namespace A282417.P10156958753989968382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A279879 n) (A288663 n)

end

end A282417.P10156958753989968382

namespace A282417

/-- `or(A279879(n), A288663(n))` -/
def P10156958753989968382.Spec : Prop :=
  ∀ n, P10156958753989968382.a n = A282417 n

end A282417

/-! ## A282417.P17115954120493277807

`xor(A185012(n), A279879(n))`
-/

namespace A282417.P17115954120493277807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185012 n) (A279879 n)

end

end A282417.P17115954120493277807

namespace A282417

/-- `xor(A185012(n), A279879(n))` -/
def P17115954120493277807.Spec : Prop :=
  ∀ n, P17115954120493277807.a n = A282417 n

end A282417

/-! ## A282417.P7808917100451946459

`or(char[A005843(n)], A279879(n))`
-/

namespace A282417.P7808917100451946459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A279879 n)

end

end A282417.P7808917100451946459

namespace A282417

/-- `or(char[A005843(n)], A279879(n))` -/
def P7808917100451946459.Spec : Prop :=
  ∀ n, P7808917100451946459.a n = A282417 n

end A282417

/-! ## A282417.P10512050737377884942

`or(char[A051890(n)], A279879(n))`
-/

namespace A282417.P10512050737377884942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051890 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A279879 n)

end

end A282417.P10512050737377884942

namespace A282417

/-- `or(char[A051890(n)], A279879(n))` -/
def P10512050737377884942.Spec : Prop :=
  ∀ n, P10512050737377884942.a n = A282417 n

end A282417

/-! ## A282417.P11824697016011552876

`xor(A056453(n+1), A280412(n))`
-/

namespace A282417.P11824697016011552876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A056453 (n + 1)) (A280412 n)

end

end A282417.P11824697016011552876

namespace A282417

/-- `xor(A056453(n+1), A280412(n))` -/
def P11824697016011552876.Spec : Prop :=
  ∀ n, P11824697016011552876.a n = A282417 n

end A282417

/-! ## A282417.P3805648093618215500

`char[2]+xor(A056453(n+1), A286772(n))`
-/

namespace A282417.P3805648093618215500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + Int.xor (A056453 (n + 1)) (A286772 n)

end

end A282417.P3805648093618215500

namespace A282417

/-- `char[2]+xor(A056453(n+1), A286772(n))` -/
def P3805648093618215500.Spec : Prop :=
  ∀ n, P3805648093618215500.a n = A282417 n

end A282417

/-! ## A282417.P3602759497663087958

`A000225(A065033(n+1))*A072345(n)`
-/

namespace A282417.P3602759497663087958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A065033 (n + 1)).toNat * A072345 n

end

end A282417.P3602759497663087958

namespace A282417

/-- `A000225(A065033(n+1))*A072345(n)` -/
def P3602759497663087958.Spec : Prop :=
  ∀ n, P3602759497663087958.a n = A282417 n

end A282417

/-! ## A282417.P16371175539753099565

`A000079(A142150(n+1))*A052551(n)`
-/

namespace A282417.P16371175539753099565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A142150 (n + 1)).toNat * A052551 n

end

end A282417.P16371175539753099565

namespace A282417

/-- `A000079(A142150(n+1))*A052551(n)` -/
def P16371175539753099565.Spec : Prop :=
  ∀ n, P16371175539753099565.a n = A282417 n

end A282417

/-! ## A282417.P860499013194054594

`A094024(n)*A106624(A004442(n+2))`
-/

namespace A282417.P860499013194054594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094024 n * A106624 (A004442 (n + 2)).toNat

end

end A282417.P860499013194054594

namespace A282417

/-- `A094024(n)*A106624(A004442(n+2))` -/
def P860499013194054594.Spec : Prop :=
  ∀ n, P860499013194054594.a n = A282417 n

end A282417

/-! ## A282417.P7578391846354308573

`(A052551(n)+A000035(n))*A094024(n)`
-/

namespace A282417.P7578391846354308573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052551 n + A000035 n) * A094024 n

end

end A282417.P7578391846354308573

namespace A282417

/-- `(A052551(n)+A000035(n))*A094024(n)` -/
def P7578391846354308573.Spec : Prop :=
  ∀ n, P7578391846354308573.a n = A282417 n

end A282417

/-!
# A282418: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 469", based on the 5-celled von Neumann neighborhood.

The programs for A282418, the canonical program `A282418.P16045574486612495279` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282418 has offset 0).

The definition of A282418 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282418.P16045574486612495279

`7*a(n-2)-14*a(n-4)+8*a(n-6)` with `a(0)=1, a(1)=1, a(2)=6, a(3)=3, a(4)=28, a(5)=7`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282418

/-- `7*a(n-2)-14*a(n-4)+8*a(n-6)` -/
def P16045574486612495279.Spec : Prop :=
  ∀ n, P16045574486612495279.a n = A282418 n

theorem P16045574486612495279.correct : P16045574486612495279.Spec := by
  intro n
  simp only [A282418]

end A282418

/-! ## A282418.P1440503982469155334

`ogf((1+x-x^2-4x^3)/(1-7x^2+14x^4-8x^6))`
-/

namespace A282418.P1440503982469155334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, -4] [1, 0, -7, 0, 14, 0, -8] n

end

end A282418.P1440503982469155334

namespace A282418

/-- `ogf((1+x-x^2-4x^3)/(1-7x^2+14x^4-8x^6))` -/
def P1440503982469155334.Spec : Prop :=
  ∀ n, P1440503982469155334.a n = A282418 n

/-- Found by the tactic `generating_function`. -/
theorem P1440503982469155334.correct : P1440503982469155334.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A282418, Nat.add_sub_cancel, A282418.P1440503982469155334.a, A282418.P16045574486612495279.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A282418

/-! ## A282418.P4970027637734397743

`floor(A279879(n+1)/2)`
-/

namespace A282418.P4970027637734397743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A279879 (n + 1) : ℚ) / 2⌋

end

end A282418.P4970027637734397743

namespace A282418

/-- `floor(A279879(n+1)/2)` -/
def P4970027637734397743.Spec : Prop :=
  ∀ n, P4970027637734397743.a n = A282418 n

end A282418

/-! ## A282418.P1430058202119478814

`floor(A282417(n+1)/2)`
-/

namespace A282418.P1430058202119478814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A282417 (n + 1) : ℚ) / 2⌋

end

end A282418.P1430058202119478814

namespace A282418

/-- `floor(A282417(n+1)/2)` -/
def P1430058202119478814.Spec : Prop :=
  ∀ n, P1430058202119478814.a n = A282418 n

end A282418

/-! ## A282418.P14497220903281235754

`lcm(2, A288663(n+1))/2`
-/

namespace A282418.P14497220903281235754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A288663 (n + 1)) : ℚ) / 2

end

end A282418.P14497220903281235754

namespace A282418

/-- `lcm(2, A288663(n+1))/2` -/
def P14497220903281235754.Spec : Prop :=
  ∀ n, P14497220903281235754.a n = (A282418 n : ℚ)

end A282418

/-! ## A282418.P17621460184982811531

`A059222(n+1)+2*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A282418.P17621460184982811531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A059222 (n + 1) + 2 * a (n - 2)

end

end A282418.P17621460184982811531

namespace A282418

/-- `A059222(n+1)+2*a(n-2)` -/
def P17621460184982811531.Spec : Prop :=
  ∀ n, P17621460184982811531.a n = A282418 n

end A282418

/-! ## A282418.P11101242424246035004

`A122746(n)/A072345(n)`
-/

namespace A282418.P11101242424246035004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122746 n : ℚ) / (A072345 n : ℚ)

end

end A282418.P11101242424246035004

namespace A282418

/-- `A122746(n)/A072345(n)` -/
def P11101242424246035004.Spec : Prop :=
  ∀ n, P11101242424246035004.a n = (A282418 n : ℚ)

end A282418

/-! ## A282418.P14471247190451109068

`gcd(A122746(n), A277929(n))`
-/

namespace A282418.P14471247190451109068
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A122746 n) (A277929 n)

end

end A282418.P14471247190451109068

namespace A282418

/-- `gcd(A122746(n), A277929(n))` -/
def P14471247190451109068.Spec : Prop :=
  ∀ n, (P14471247190451109068.a n : ℤ) = A282418 n

end A282418

/-! ## A282418.P15614459824768416730

`lcm(A052551(n), A279880(n))`
-/

namespace A282418.P15614459824768416730
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A052551 n) (A279880 n)

end

end A282418.P15614459824768416730

namespace A282418

/-- `lcm(A052551(n), A279880(n))` -/
def P15614459824768416730.Spec : Prop :=
  ∀ n, (P15614459824768416730.a n : ℤ) = A282418 n

end A282418

/-! ## A282418.P4570015933002520146

`and(A285543(n), A290235(n))`
-/

namespace A282418.P4570015933002520146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A285543 n) (A290235 n)

end

end A282418.P4570015933002520146

namespace A282418

/-- `and(A285543(n), A290235(n))` -/
def P4570015933002520146.Spec : Prop :=
  ∀ n, P4570015933002520146.a n = A282418 n

end A282418

/-! ## A282418.P10767376795126009299

`or(A016116(n), A278756(n))`
-/

namespace A282418.P10767376795126009299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A016116 n) (A278756 n)

end

end A282418.P10767376795126009299

namespace A282418

/-- `or(A016116(n), A278756(n))` -/
def P10767376795126009299.Spec : Prop :=
  ∀ n, P10767376795126009299.a n = A282418 n

end A282418

/-! ## A282418.P17786696337925701594

`or(A016116(n), A288664(n))`
-/

namespace A282418.P17786696337925701594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A016116 n) (A288664 n)

end

end A282418.P17786696337925701594

namespace A282418

/-- `or(A016116(n), A288664(n))` -/
def P17786696337925701594.Spec : Prop :=
  ∀ n, P17786696337925701594.a n = A282418 n

end A282418

/-! ## A282418.P2710614170739190462

`or(A131572(n), A278756(n))`
-/

namespace A282418.P2710614170739190462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A131572 n) (A278756 n)

end

end A282418.P2710614170739190462

namespace A282418

/-- `or(A131572(n), A278756(n))` -/
def P2710614170739190462.Spec : Prop :=
  ∀ n, P2710614170739190462.a n = A282418 n

end A282418

/-! ## A282418.P3219815378118815226

`or(A131572(n), A288664(n))`
-/

namespace A282418.P3219815378118815226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A131572 n) (A288664 n)

end

end A282418.P3219815378118815226

namespace A282418

/-- `or(A131572(n), A288664(n))` -/
def P3219815378118815226.Spec : Prop :=
  ∀ n, P3219815378118815226.a n = A282418 n

end A282418

/-! ## A282418.P17782674058375290617

`xor(A051049(n), A233411(n))`
-/

namespace A282418.P17782674058375290617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051049 n) (A233411 n)

end

end A282418.P17782674058375290617

namespace A282418

/-- `xor(A051049(n), A233411(n))` -/
def P17782674058375290617.Spec : Prop :=
  ∀ n, P17782674058375290617.a n = A282418 n

end A282418

/-! ## A282418.P17556449849488897939

`floor(root(A122746(n), A000034(n)))`
-/

namespace A282418.P17556449849488897939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A122746 n : ℝ) ^ (1 / (A000034 n : ℝ))⌋

end

end A282418.P17556449849488897939

namespace A282418

/-- `floor(root(A122746(n), A000034(n)))` -/
def P17556449849488897939.Spec : Prop :=
  ∀ n, P17556449849488897939.a n = A282418 n

end A282418

/-! ## A282418.P17175793880849103337

`A288663(n+1)/A000034(n+1)`
-/

namespace A282418.P17175793880849103337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288663 (n + 1) : ℚ) / (A000034 (n + 1) : ℚ)

end

end A282418.P17175793880849103337

namespace A282418

/-- `A288663(n+1)/A000034(n+1)` -/
def P17175793880849103337.Spec : Prop :=
  ∀ n, P17175793880849103337.a n = (A282418 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17175793880849103337.correct : P17175793880849103337.Spec := by
  sequence_tactic Tactics.window7_closers_references [A282418] [A282418.P17175793880849103337.a, A282418.P16045574486612495279.a] [A000034, A000034.P10773112074177680709.a, A288663, A288663.P17279355229953542695.a]

end A282418

/-! ## A282418.P12558051201563306667

`(A285542(n+1)-A094024(n+1))/2`
-/

namespace A282418.P12558051201563306667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A285542 (n + 1) - A094024 (n + 1) : ℚ) / 2

end

end A282418.P12558051201563306667

namespace A282418

/-- `(A285542(n+1)-A094024(n+1))/2` -/
def P12558051201563306667.Spec : Prop :=
  ∀ n, P12558051201563306667.a n = (A282418 n : ℚ)

end A282418

/-! ## A282418.P4598042953733683424

`A000079(A142150(n))*A052551(n)`
-/

namespace A282418.P4598042953733683424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A142150 n).toNat * A052551 n

end

end A282418.P4598042953733683424

namespace A282418

/-- `A000079(A142150(n))*A052551(n)` -/
def P4598042953733683424.Spec : Prop :=
  ∀ n, P4598042953733683424.a n = A282418 n

end A282418

/-! ## A282418.P2248358216005118237

`A288663(n+1)/A266303(A266303(n))`
-/

namespace A282418.P2248358216005118237
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288663 (n + 1) : ℚ) / (A266303 (A266303 n).toNat : ℚ)

end

end A282418.P2248358216005118237

namespace A282418

/-- `A288663(n+1)/A266303(A266303(n))` -/
def P2248358216005118237.Spec : Prop :=
  ∀ n, P2248358216005118237.a n = (A282418 n : ℚ)

end A282418

/-!
# A282419: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 470", based on the 5-celled von Neumann neighborhood.

The programs for A282419, there is no canonical definition to state claims against.
-/

/-! ## A282419.P10112756077665191934

`A000042(1+n)-A283179(A028310(n))`
-/

namespace A282419.P10112756077665191934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (1 + n) - A283179 (A028310 n).toNat

end

end A282419.P10112756077665191934

/-! ## A282419.P15708004822226973398

`A283218(n)+A281095(n)-A283179(n)`
-/

namespace A282419.P15708004822226973398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283218 n + A281095 n - A283179 n

end

end A282419.P15708004822226973398

/-! ## A282419.P16099509220981303568

`A283136(n)+A282218(n)-A283179(n)`
-/

namespace A282419.P16099509220981303568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283136 n + A282218 n - A283179 n

end

end A282419.P16099509220981303568

/-! ## A282419.P8078481847163136649

`A283283(n)+A282602(n)-A283179(n)`
-/

namespace A282419.P8078481847163136649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283283 n + A282602 n - A283179 n

end

end A282419.P8078481847163136649

/-! ## A282419.P9267012491307575953

`A283218(n)+A281095(n)-A007088(A283181(n))`
-/

namespace A282419.P9267012491307575953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283218 n + A281095 n - A007088 (A283181 n).toNat

end

end A282419.P9267012491307575953

/-!
# A282420: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 470", based on the 5-celled von Neumann neighborhood.

The programs for A282420, there is no canonical definition to state claims against.
-/

/-! ## A282420.P10565307264819488305

`A000042(1+n)-A283180(A028310(n))`
-/

namespace A282420.P10565307264819488305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (1 + n) - A283180 (A028310 n).toNat

end

end A282420.P10565307264819488305

/-! ## A282420.P13202612165083271985

`A282871(n)+A280606(n)-A283180(n)`
-/

namespace A282420.P13202612165083271985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282871 n + A280606 n - A283180 n

end

end A282420.P13202612165083271985

/-! ## A282420.P14216448162187376378

`A283348(n)+A280607(n)-A283180(n)`
-/

namespace A282420.P14216448162187376378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283348 n + A280607 n - A283180 n

end

end A282420.P14216448162187376378

/-! ## A282420.P17242563538906732853

`A283218(n)+A281095(n)-A283180(n)`
-/

namespace A282420.P17242563538906732853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283218 n + A281095 n - A283180 n

end

end A282420.P17242563538906732853

/-! ## A282420.P3335494405004158138

`A283219(n)+A281096(n)-A283180(n)`
-/

namespace A282420.P3335494405004158138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283219 n + A281096 n - A283180 n

end

end A282420.P3335494405004158138

/-! ## A282420.P14857988039340161034

`A282977(n)+A282007(n)-A283180(n)`
-/

namespace A282420.P14857988039340161034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282977 n + A282007 n - A283180 n

end

end A282420.P14857988039340161034

/-! ## A282420.P8584253888612268933

`A283136(n)+A282218(n)-A283180(n)`
-/

namespace A282420.P8584253888612268933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283136 n + A282218 n - A283180 n

end

end A282420.P8584253888612268933

/-! ## A282420.P11169403074185089043

`A283137(n)+A282219(n)-A283180(n)`
-/

namespace A282420.P11169403074185089043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283137 n + A282219 n - A283180 n

end

end A282420.P11169403074185089043

/-! ## A282420.P12826249259745269239

`A283372(n)+A282305(n)-A283180(n)`
-/

namespace A282420.P12826249259745269239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283372 n + A282305 n - A283180 n

end

end A282420.P12826249259745269239

/-! ## A282420.P10972055629517322623

`A283373(n)+A282306(n)-A283180(n)`
-/

namespace A282420.P10972055629517322623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283373 n + A282306 n - A283180 n

end

end A282420.P10972055629517322623

/-! ## A282420.P17011254590032957846

`A283084(n)+A282683(n)-A283180(n)`
-/

namespace A282420.P17011254590032957846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283084 n + A282683 n - A283180 n

end

end A282420.P17011254590032957846

/-!
# A282421: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 470", based on the 5-celled von Neumann neighborhood.

The programs for A282421, there is no canonical definition to state claims against.
-/

/-! ## A282421.P793427894914676905

`A095121(n)+1-A283181(n)`
-/

namespace A282421.P793427894914676905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + 1 - A283181 n

end

end A282421.P793427894914676905

/-! ## A282421.P6852866872096623657

`xor(record[A324715(n+1)], A283181(n))`
-/

namespace A282421.P6852866872096623657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324715 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A283181 n)

end

end A282421.P6852866872096623657

/-! ## A282421.P18152152319156990513

`A126646(n)-A283181(A028310(n))`
-/

namespace A282421.P18152152319156990513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - A283181 (A028310 n).toNat

end

end A282421.P18152152319156990513

/-! ## A282421.P1993903545703589012

`xor(A077896(A004277(n)), A283181(n))`
-/

namespace A282421.P1993903545703589012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A004277 n).toNat) (A283181 n)

end

end A282421.P1993903545703589012

/-! ## A282421.P15620680718189404906

`record[A077896(n)]-A283181(A028310(n))`
-/

namespace A282421.P15620680718189404906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A283181 (A028310 n).toNat

end

end A282421.P15620680718189404906

/-! ## A282421.P3651166618733050857

`A282829(n)+A282264(n)-A283181(n)`
-/

namespace A282421.P3651166618733050857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282829 n + A282264 n - A283181 n

end

end A282421.P3651166618733050857

/-! ## A282421.P2579490595434420803

`A283220(n)+A281892(n)-A283181(n)`
-/

namespace A282421.P2579490595434420803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283220 n + A281892 n - A283181 n

end

end A282421.P2579490595434420803

/-! ## A282421.P13932281429821901019

`A283403(n)+A281738(n)-A283181(n)`
-/

namespace A282421.P13932281429821901019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283403 n + A281738 n - A283181 n

end

end A282421.P13932281429821901019

/-! ## A282421.P1505120790368759198

`A283139(n)+A282221(n)-A283181(n)`
-/

namespace A282421.P1505120790368759198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283139 n + A282221 n - A283181 n

end

end A282421.P1505120790368759198

/-! ## A282421.P6917036094376631669

`A282422(n)+A283182(n)-A283181(n)`
-/

namespace A282421.P6917036094376631669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282422 n + (A283182 n - A283181 n)

end

end A282421.P6917036094376631669

/-! ## A282421.P2837078768468503502

`A283374(n)+A282307(n)-A283181(n)`
-/

namespace A282421.P2837078768468503502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283374 n + A282307 n - A283181 n

end

end A282421.P2837078768468503502

/-! ## A282421.P416124220224553727

`A283285(n)+A282604(n)-A283181(n)`
-/

namespace A282421.P416124220224553727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283285 n + A282604 n - A283181 n

end

end A282421.P416124220224553727

/-! ## A282421.P9362247149105492441

`A126646(n)-A283181(n)%A051049(n)`
-/

namespace A282421.P9362247149105492441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A283181 n) (A051049 n)

end

end A282421.P9362247149105492441

/-! ## A282421.P9868964361870397196

`or(A000225(n), A052531(n))-A283181(n)`
-/

namespace A282421.P9868964361870397196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000225 n) (A052531 n) - A283181 n

end

end A282421.P9868964361870397196

/-! ## A282421.P4473658244576860374

`A127330(A000124(n))-A283181(n)`
-/

namespace A282421.P4473658244576860374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (A000124 n).toNat - A283181 n

end

end A282421.P4473658244576860374

/-! ## A282421.P4782951921995101610

`A127330(∑[A028310(n)])-A283181(n)`
-/

namespace A282421.P4782951921995101610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A283181 n

end

end A282421.P4782951921995101610

/-! ## A282421.P2728497030014651186

`xor(A126646(n)%A282682(n), A283181(n))`
-/

namespace A282421.P2728497030014651186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A126646 n) (A282682 n)) (A283181 n)

end

end A282421.P2728497030014651186

/-!
# A282422: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 470", based on the 5-celled von Neumann neighborhood.

The programs for A282422, there is no canonical definition to state claims against.
-/

/-! ## A282422.P17317458756274125489

`or(1, A126646(n)-A283182(n))`
-/

namespace A282422.P17317458756274125489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126646 n - A283182 n)

end

end A282422.P17317458756274125489

/-! ## A282422.P3609214904376687739

`xor(A077896(A004277(n)), A283182(n))`
-/

namespace A282422.P3609214904376687739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A004277 n).toNat) (A283182 n)

end

end A282422.P3609214904376687739

/-! ## A282422.P1124356891207117462

`A282421(n)+A283181(n)-A283182(n)`
-/

namespace A282422.P1124356891207117462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282421 n + (A283181 n - A283182 n)

end

end A282422.P1124356891207117462

/-! ## A282422.P9167811618802847618

`A178333(A103517(n))+A126646(n)-A283182(n)`
-/

namespace A282422.P9167811618802847618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178333 (A103517 n).toNat + (A126646 n - A283182 n)

end

end A282422.P9167811618802847618

/-! ## A282422.P15202442001798990899

`A126646(n)-A283182(n)%A282682(n)`
-/

namespace A282422.P15202442001798990899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A283182 n) (A282682 n)

end

end A282422.P15202442001798990899

/-!
# A282425: The maximum number of steps Langton's ant can make confined to an n X n grid.

The programs for A282425, there is no canonical definition to state claims against.
-/

/-! ## A282425.P12998894242528855609

`A401753(∑[n+1])-1`
-/

namespace A282425.P12998894242528855609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401753 (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A282425.P12998894242528855609

/-! ## A282425.P7473503841248069074

`A070735(n+1)-A346690(A362088(n))`
-/

namespace A282425.P7473503841248069074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070735 (n + 1) - A346690 (A362088 n).toNat

end

end A282425.P7473503841248069074

/-!
# A282427: Numbers k such that A282442(k) = ceiling(k/2) + 1.

The programs for A282427, there is no canonical definition to state claims against.
-/

/-! ## A282427.P10502458191267471240

`eq[ceil(n/2), A282443(xor(1, n)+1)]`
-/

namespace A282427.P10502458191267471240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282443 (Nat.xor 1 n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A282427.P10502458191267471240

/-! ## A282427.P2043069569254844249

`eq[A097362(n+1), A282443(n+1)]+1`
-/

namespace A282427.P2043069569254844249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097362 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282443 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A282427.P2043069569254844249

/-! ## A282427.P4428641911478136705

`eq[A001057(n), A282443(A028310(n))]`
-/

namespace A282427.P4428641911478136705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282443 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A282427.P4428641911478136705

/-! ## A282427.P2167921735208820320

`eq[A004525(n), A282574(A028310(n))]`
-/

namespace A282427.P2167921735208820320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282574 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A282427.P2167921735208820320

/-! ## A282427.P5755210978743672067

`eq[A001057(n), A282443(A109613(n))]`
-/

namespace A282427.P5755210978743672067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282443 (A109613 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A282427.P5755210978743672067

/-!
# A282428: Numbers k such that A264097(k) = A264098(k), so : A264097(k)*2^k-1 and A264098(k)*2^k+1 are twin primes.

The programs for A282428, there is no canonical definition to state claims against.
-/

/-! ## A282428.P12593851935138173927

`eq[A264097(n+1), A264098(n+1)]+1`
-/

namespace A282428.P12593851935138173927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264097 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264098 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A282428.P12593851935138173927

/-!
# A282429: List of distinct terms of A282026.

The programs for A282429, there is no canonical definition to state claims against.
-/

/-! ## A282429.P2677012918403890470

`lt[C(n, gcd(5, n)), lcm(3, n)]`
-/

namespace A282429.P2677012918403890470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.gcd 5 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A282429.P2677012918403890470

/-! ## A282429.P5032289880865556052

`comp[∪[3*n, 5*(n+2)]]`
-/

namespace A282429.P5032289880865556052
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A282429.P5032289880865556052

/-! ## A282429.P7954101451654045707

`comp[gcd(2*n, (10*n)%15)+n]`
-/

namespace A282429.P7954101451654045707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n) (10 * n % 15) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A282429.P7954101451654045707

/-! ## A282429.P16778882624056339107

`comp[(3+floor(and(5, n)/2))*row(n)]`
-/

namespace A282429.P16778882624056339107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 + ⌊(Nat.land 5 n : ℚ) / 2⌋) * (SequenceMachineLib.triRow n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A282429.P16778882624056339107

/-! ## A282429.P8424092690625043107

`comp[(and(n+1, -n)+1)*row(n)]`
-/

namespace A282429.P8424092690625043107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.land (n + 1 : ℤ) (-(n : ℤ)) + 1) * (SequenceMachineLib.triRow n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A282429.P8424092690625043107

/-!
# A282430: Even numbers not divisible by 3 which are not of the form p + 3^x with p prime.

The programs for A282430, there is no canonical definition to state claims against.
-/

/-! ## A282430.P6437439505475285045

`filter[A058517(n+1), A120325(#)]`
-/

namespace A282430.P6437439505475285045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A120325 (f1 j).toNat = 1) n)

end

end A282430.P6437439505475285045

/-! ## A282430.P13237832286183026021

`∩[A058517(n+1), A284919(n+1)]`
-/

namespace A282430.P13237832286183026021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058517 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284919 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A282430.P13237832286183026021

/-! ## A282430.P1410982360181462076

`∩[A081310(n+1), A284919(n+1)]`
-/

namespace A282430.P1410982360181462076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081310 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284919 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A282430.P1410982360181462076

/-! ## A282430.P14505390542576581428

`filter[A058517(n+1), A097325(#)]`
-/

namespace A282430.P14505390542576581428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A097325 (f1 j).toNat = 1) n)

end

end A282430.P14505390542576581428

/-! ## A282430.P5657295361230317042

`∩[A284919(n+1), A004277(A350958(n+1))]`
-/

namespace A282430.P5657295361230317042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A350958 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A282430.P5657295361230317042

/-! ## A282430.P16110461377484449377

`∩[A001651(n+1), A058517(n+1)]`
-/

namespace A282430.P16110461377484449377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058517 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A282430.P16110461377484449377

/-! ## A282430.P3255367860455315526

`filter[A058517(n+1), A011655(#)]`
-/

namespace A282430.P3255367860455315526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011655 (f1 j).toNat = 1) n)

end

end A282430.P3255367860455315526

/-! ## A282430.P8272246731889310947

`filter[A058517(n+1), A131719(#)]`
-/

namespace A282430.P8272246731889310947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A131719 (f1 j).toNat = 1) n)

end

end A282430.P8272246731889310947

/-! ## A282430.P12526607247306341349

`filter[A058517(n+1), A131735(#)]`
-/

namespace A282430.P12526607247306341349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A131735 (f1 j).toNat = 1) n)

end

end A282430.P12526607247306341349

/-! ## A282430.P10354250060611073352

`filter[A058517(n+1), A214090(#)]`
-/

namespace A282430.P10354250060611073352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A214090 (f1 j).toNat = 1) n)

end

end A282430.P10354250060611073352

/-!
# A282432: Number of primes of the form n - 3^k.

The programs for A282432, there is no canonical definition to state claims against.
-/

/-! ## A282432.P4549171380281687670

`∑{e}[2^n, A046922(#)]`
-/

namespace A282432.P4549171380281687670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A046922 (Nat.factorization (f1 n) p)

end

end A282432.P4549171380281687670

/-! ## A282432.P13070021054430457022

`A046922(n^A317624(n))`
-/

namespace A282432.P13070021054430457022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046922 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A317624 n : ℤ))).toNat

end

end A282432.P13070021054430457022

/-! ## A282432.P16917293531742909993

`A227957(A140576(n+2))`
-/

namespace A282432.P16917293531742909993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227957 (A140576 (n + 2)).toNat

end

end A282432.P16917293531742909993

/-!
# A282434: Positions of records in A282442.

The programs for A282434, there is no canonical definition to state claims against.
-/

/-! ## A282434.P7368370800455148251

`∑[A175062(∑[A103881(n+1)])]`
-/

namespace A282434.P7368370800455148251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103881 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175062 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282434.P7368370800455148251

/-! ## A282434.P11622569008512837607

`A130481(n)+A070939(A384176(n+1))`
-/

namespace A282434.P11622569008512837607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130481 n + A070939 (A384176 (n + 1)).toNat

end

end A282434.P11622569008512837607

/-! ## A282434.P7455753438354728427

`∑[A064839(A008642(3*n+2)²)]`
-/

namespace A282434.P7455753438354728427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064839 (A008642 (3 * n + 2) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282434.P7455753438354728427

/-! ## A282434.P12527749205426960524

`∑[A160381(A250469(3*n+2)²)]`
-/

namespace A282434.P12527749205426960524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160381 (A250469 (3 * n + 2) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282434.P12527749205426960524

/-! ## A282434.P11554404742801840145

`A261101(A000129(n))+A177702(n)`
-/

namespace A282434.P11554404742801840145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261101 (A000129 n).toNat + A177702 n

end

end A282434.P11554404742801840145

/-!
# A282435: Number of nX2 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly one element.

The programs for A282435, there is no canonical definition to state claims against.
-/

/-! ## A282435.P7843344874647190563

`A282441(∑[n+1]+2)`
-/

namespace A282435.P7843344874647190563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282441 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A282435.P7843344874647190563

/-! ## A282435.P18244045048473116330

`A181295(A042689(n))`
-/

namespace A282435.P18244045048473116330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181295 (A042689 n).toNat

end

end A282435.P18244045048473116330

/-!
# A282436: Number of nX3 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly one element.

The programs for A282436, there is no canonical definition to state claims against.
-/

/-! ## A282436.P14838350001237832185

`A282441(∑[n+2]+4)`
-/

namespace A282436.P14838350001237832185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282441 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A282436.P14838350001237832185

/-!
# A282437: Number of n X 4 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly one element.

The programs for A282437, there is no canonical definition to state claims against.
-/

/-! ## A282437.P13848490615340693868

`A282441(A374004(n+1))`
-/

namespace A282437.P13848490615340693868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282441 (A374004 (n + 1)).toNat

end

end A282437.P13848490615340693868

/-! ## A282437.P17518248324530384376

`A282441(A141214(n+1))`
-/

namespace A282437.P17518248324530384376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282441 (A141214 (n + 1)).toNat

end

end A282437.P17518248324530384376

/-!
# A282438: Number of nX5 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly one element.

The programs for A282438, there is no canonical definition to state claims against.
-/

/-! ## A282438.P11140660901377398316

`A282441(A374005(n+1))`
-/

namespace A282438.P11140660901377398316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282441 (A374005 (n + 1)).toNat

end

end A282438.P11140660901377398316

/-!
# A282439: Number of nX6 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly one element.

The programs for A282439, there is no canonical definition to state claims against.
-/

/-! ## A282439.P12114985208120501322

`A282441(∑[n+5]+16)`
-/

namespace A282439.P12114985208120501322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282441 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A282439.P12114985208120501322

/-!
# A282440: Number of nX7 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly one element.

The programs for A282440, there is no canonical definition to state claims against.
-/

/-! ## A282440.P6069753505799126576

`A282441(A374008(n+1))`
-/

namespace A282440.P6069753505799126576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282441 (A374008 (n + 1)).toNat

end

end A282440.P6069753505799126576

/-!
# A282442: a(n) is the smallest step size that does not occur on a staircase of n steps when following the following procedure: Take steps of length 1 up a staircase until you can't step any further, then take steps of length 2 down until you can't step any further, and so on.

The programs for A282442, there is no canonical definition to state claims against.
-/

/-! ## A282442.P17017277414078746104

`A282443(1+n)+1`
-/

namespace A282442.P17017277414078746104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282443 (1 + n) + 1

end

end A282442.P17017277414078746104

/-! ## A282442.P774564535756297334

`A020725(A282443(1+n))`
-/

namespace A282442.P774564535756297334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A282443 (1 + n)).toNat

end

end A282442.P774564535756297334

/-! ## A282442.P1705255529555429574

`A031285(A282443(n+1))`
-/

namespace A282442.P1705255529555429574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031285 (A282443 (n + 1)).toNat

end

end A282442.P1705255529555429574

/-!
# A282443: a(n) is the largest step size that is taken on a staircase of n steps when following the following procedure: Take steps of length 1 up a staircase until you can't step any further, then take steps of length 2 down until you can't step any further, and so on.

The programs for A282443, there is no canonical definition to state claims against.
-/

/-! ## A282443.P2248377250837202191

`A282442(n+1)-1`
-/

namespace A282443.P2248377250837202191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282442 (n + 1) - 1

end

end A282443.P2248377250837202191

/-! ## A282443.P11068945124991135246

`A023443(A282442(1+n))`
-/

namespace A282443.P11068945124991135246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A282442 (1 + n)).toNat

end

end A282443.P11068945124991135246

/-! ## A282443.P2031723349906021300

`A023444(A282442(1+n)+1)`
-/

namespace A282443.P2031723349906021300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A282442 (1 + n) + 1).toNat

end

end A282443.P2031723349906021300

/-! ## A282443.P10194749082083525583

`A289207(A282442(n+1)+1)`
-/

namespace A282443.P10194749082083525583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A282442 (n + 1) + 1).toNat

end

end A282443.P10194749082083525583

/-! ## A282443.P5422095050476222502

`A140106(2*A282442(n+1))`
-/

namespace A282443.P5422095050476222502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (2 * A282442 (n + 1)).toNat

end

end A282443.P5422095050476222502

/-! ## A282443.P3438034216074250617

`A057918(A282442(n+1)²)`
-/

namespace A282443.P3438034216074250617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A282442 (n + 1) ^ 2).toNat

end

end A282443.P3438034216074250617

/-!
# A282444: Numbers k such that A282442(k) = k + 1.

The programs for A282444, there is no canonical definition to state claims against.
-/

/-! ## A282444.P5892496682199337401

`record[C(A282443(n+1), n)]`
-/

namespace A282444.P5892496682199337401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A282443 (n + 1)).toNat n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A282444.P5892496682199337401

/-! ## A282444.P2437990370211430137

`eq[n, A282443(A028310(n))]`
-/

namespace A282444.P2437990370211430137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282443 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A282444.P2437990370211430137

/-! ## A282444.P5178068833009003668

`A004482(eq[n+1, A282443(n+1)])`
-/

namespace A282444.P5178068833009003668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282443 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004482 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A282444.P5178068833009003668

/-! ## A282444.P399047814552640100

`eq[A000027(n+1), A282442(A028310(n))]`
-/

namespace A282444.P399047814552640100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282442 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A282444.P399047814552640100

/-! ## A282444.P2081226538268255111

`eq[A058035(n+1), A282442(A028310(n))]`
-/

namespace A282444.P2081226538268255111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058035 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282442 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A282444.P2081226538268255111

/-!
# A282445: For n>=5, a(n) is the smallest m>=3 such that odd part of ((prime(n)^2 - prime(m)^2)/3) is prime, or a(n)=0 if there is no such m<n.

The programs for A282445, there is no canonical definition to state claims against.
-/

/-! ## A282445.P9131016159336936965

`C(A212217(n), A360617(A003072(n+1)))²+3`
-/

namespace A282445.P9131016159336936965
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A212217 n).toNat (A360617 (A003072 (n + 1)).toNat).toNat ^ 2 + 3

end

end A282445.P9131016159336936965

/-! ## A282445.P16641564652392055513

`or(2, val(A037043(n+1)+2, 2))+1`
-/

namespace A282445.P16641564652392055513
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (SequenceMachineLib.valuation (A037043 (n + 1) + 2).toNat 2) + 1

end

end A282445.P16641564652392055513

/-! ## A282445.P12021510744674349081

`A057956(A141056(n)+1)`
-/

namespace A282445.P12021510744674349081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057956 (A141056 n + 1).toNat

end

end A282445.P12021510744674349081

/-! ## A282445.P15305742599527215370

`A341980(n)^(A050969(3*n+2)%3)+3`
-/

namespace A282445.P15305742599527215370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A341980 (n + 78) : ℚ) ^ (Int.tmod (A050969 (3 * n + 2)) 3 : ℤ) + 3

end

end A282445.P15305742599527215370

/-!
# A282446: Call d a recursive divisor of n iff the p-adic valuation of d is a recursive divisor of the p-adic valuation of n for any prime p dividing d; a(n) gives the number of recursive divisors of n.

The programs for A282446, there is no canonical definition to state claims against.
-/

/-! ## A282446.P9587504366818094715

`∏{e}[n+1, A228683(A106491(#))]`
-/

namespace A282446.P9587504366818094715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A228683 (A106491 (Nat.factorization (f1 n) p)).toNat

end

end A282446.P9587504366818094715

/-!
# A282447: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 473", based on the 5-celled von Neumann neighborhood.

The programs for A282447, there is no canonical definition to state claims against.
-/

/-! ## A282447.P16901456812052193742

`A007088(A282449(n))`
-/

namespace A282447.P16901456812052193742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A282449 n).toNat

end

end A282447.P16901456812052193742

/-! ## A282447.P5562261585007644830

`A185544(2*A282449(n))`
-/

namespace A282447.P5562261585007644830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A282449 n).toNat

end

end A282447.P5562261585007644830

/-!
# A282448: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 473", based on the 5-celled von Neumann neighborhood.

The programs for A282448, there is no canonical definition to state claims against.
-/

/-! ## A282448.P17292009030770045223

`A007088(A282450(n))`
-/

namespace A282448.P17292009030770045223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A282450 n).toNat

end

end A282448.P17292009030770045223

/-! ## A282448.P874826241757364276

`A185544(2*A282450(n))`
-/

namespace A282448.P874826241757364276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A282450 n).toNat

end

end A282448.P874826241757364276

/-!
# A282449: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 473", based on the 5-celled von Neumann neighborhood.

The programs for A282449, there is no canonical definition to state claims against.
-/

/-! ## A282449.P7034707552840544229

`A282608(n)^C(n, 6)!`
-/

namespace A282449.P7034707552840544229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282608 n ^ Nat.factorial (Nat.choose n 6)

end

end A282449.P7034707552840544229

/-! ## A282449.P9706199114118910974

`A282608(A004890(n+1))`
-/

namespace A282449.P9706199114118910974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282608 (A004890 (n + 1)).toNat

end

end A282449.P9706199114118910974

/-!
# A282450: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 473", based on the 5-celled von Neumann neighborhood.

The programs for A282450, there is no canonical definition to state claims against.
-/

/-! ## A282450.P16940202830659453733

`A282609(A004890(n+1))`
-/

namespace A282450.P16940202830659453733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282609 (A004890 (n + 1)).toNat

end

end A282450.P16940202830659453733

/-!
# A282451: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 475", based on the 5-celled von Neumann neighborhood.

The programs for A282451, the canonical program `A282451.P7052189223115230178` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282451 has offset 0).

The definition of A282451 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282451.P677099012905642199

`ogf((1+x+10x^2-x^3)/(1-101x^2+100x^4))`
-/

namespace A282451.P677099012905642199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 10, -1] [1, 0, -101, 0, 100] n

end

end A282451.P677099012905642199

namespace A282451

/-- `ogf((1+x+10x^2-x^3)/(1-101x^2+100x^4))` -/
def P677099012905642199.Spec : Prop :=
  ∀ n, P677099012905642199.a n = A282451 n

end A282451

/-! ## A282451.P968057334568209082

`101*a(n-2)-100*a(n-4)` with `a(0)=1, a(1)=1, a(2)=111, a(3)=100`
-/

namespace A282451.P968057334568209082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 111, 100] fun n a =>
  101 * a (n - 2) - 100 * a (n - 4)

end

end A282451.P968057334568209082

namespace A282451

/-- `101*a(n-2)-100*a(n-4)` -/
def P968057334568209082.Spec : Prop :=
  ∀ n, P968057334568209082.a n = A282451 n

end A282451

/-! ## A282451.P7052189223115230178

`A280411(xor(1, n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A282451

/-- `A280411(xor(1, n))` -/
def P7052189223115230178.Spec : Prop :=
  ∀ n, P7052189223115230178.a n = A282451 n

theorem P7052189223115230178.correct : P7052189223115230178.Spec := by
  intro n
  simp only [A282451]

end A282451

/-! ## A282451.P15636366219015912760

`A309761(A038722(∑[A004442(n)]))`
-/

namespace A282451.P15636366219015912760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309761 (A038722 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A282451.P15636366219015912760

namespace A282451

/-- `A309761(A038722(∑[A004442(n)]))` -/
def P15636366219015912760.Spec : Prop :=
  ∀ n, P15636366219015912760.a n = A282451 n

end A282451

/-! ## A282451.P17186229512031761426

`A164844(A131738(n)+A000096(n))`
-/

namespace A282451.P17186229512031761426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164844 (A131738 n + A000096 n).toNat

end

end A282451.P17186229512031761426

namespace A282451

/-- `A164844(A131738(n)+A000096(n))` -/
def P17186229512031761426.Spec : Prop :=
  ∀ n, P17186229512031761426.a n = A282451 n

end A282451

/-!
# A282452: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 475", based on the 5-celled von Neumann neighborhood.

The programs for A282452, the canonical program `A282452.P10611343078574645269` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282452 has offset 0).

The definition of A282452 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282452.P16451145303973519028

`ogf((1+10x+10x^2-1000x^3)/(1-101x^2+100x^4))`
-/

namespace A282452.P16451145303973519028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 10, -1000] [1, 0, -101, 0, 100] n

end

end A282452.P16451145303973519028

namespace A282452

/-- `ogf((1+10x+10x^2-1000x^3)/(1-101x^2+100x^4))` -/
def P16451145303973519028.Spec : Prop :=
  ∀ n, P16451145303973519028.a n = A282452 n

end A282452

/-! ## A282452.P17121993733547634148

`101*a(n-2)-100*a(n-4)` with `a(0)=1, a(1)=10, a(2)=111, a(3)=10`
-/

namespace A282452.P17121993733547634148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10, 111, 10] fun n a =>
  101 * a (n - 2) - 100 * a (n - 4)

end

end A282452.P17121993733547634148

namespace A282452

/-- `101*a(n-2)-100*a(n-4)` -/
def P17121993733547634148.Spec : Prop :=
  ∀ n, P17121993733547634148.a n = A282452 n

end A282452

/-! ## A282452.P8517391923395172180

`A282412(gcd(n, n%2))`
-/

namespace A282452.P8517391923395172180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282412 (Nat.gcd n (n % 2))

end

end A282452.P8517391923395172180

namespace A282452

/-- `A282412(gcd(n, n%2))` -/
def P8517391923395172180.Spec : Prop :=
  ∀ n, P8517391923395172180.a n = A282452 n

end A282452

/-! ## A282452.P6849066556388231863

`A282801(n+1-n^and(1, n))`
-/

namespace A282452.P6849066556388231863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282801 (n + 1 - n ^ Nat.land 1 n)

end

end A282452.P6849066556388231863

namespace A282452

/-- `A282801(n+1-n^and(1, n))` -/
def P6849066556388231863.Spec : Prop :=
  ∀ n, P6849066556388231863.a n = A282452 n

end A282452

/-! ## A282452.P10611343078574645269

`A094026(Δ[A266257(n)])`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A282452

/-- `A094026(Δ[A266257(n)])` -/
def P10611343078574645269.Spec : Prop :=
  ∀ n, P10611343078574645269.a n = A282452 n

theorem P10611343078574645269.correct : P10611343078574645269.Spec := by
  intro n
  simp only [A282452]

end A282452

/-! ## A282452.P10840910156072354673

`A284352(A124625(n+1))`
-/

namespace A282452.P10840910156072354673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284352 (A124625 (n + 1)).toNat

end

end A282452.P10840910156072354673

namespace A282452

/-- `A284352(A124625(n+1))` -/
def P10840910156072354673.Spec : Prop :=
  ∀ n, P10840910156072354673.a n = A282452 n

end A282452

/-! ## A282452.P16138345776158549254

`A282653(A141310(n)-1)`
-/

namespace A282452.P16138345776158549254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282653 (A141310 n - 1).toNat

end

end A282452.P16138345776158549254

namespace A282452

/-- `A282653(A141310(n)-1)` -/
def P16138345776158549254.Spec : Prop :=
  ∀ n, P16138345776158549254.a n = A282452 n

end A282452

/-! ## A282452.P5264117452020529166

`A290191(A141310(n)-1)`
-/

namespace A282452.P5264117452020529166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290191 (A141310 n - 1).toNat

end

end A282452.P5264117452020529166

namespace A282452

/-- `A290191(A141310(n)-1)` -/
def P5264117452020529166.Spec : Prop :=
  ∀ n, P5264117452020529166.a n = A282452 n

end A282452

/-! ## A282452.P13790578361749924984

`A290232(A141310(n)-1)`
-/

namespace A282452.P13790578361749924984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290232 (A141310 n - 1).toNat

end

end A282452.P13790578361749924984

namespace A282452

/-- `A290232(A141310(n)-1)` -/
def P13790578361749924984.Spec : Prop :=
  ∀ n, P13790578361749924984.a n = A282452 n

end A282452

/-! ## A282452.P4390078608318756120

`A286827(n^A056594(n²))`
-/

namespace A282452.P4390078608318756120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286827 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A056594 (n ^ 2) : ℤ))).toNat

end

end A282452.P4390078608318756120

namespace A282452

/-- `A286827(n^A056594(n²))` -/
def P4390078608318756120.Spec : Prop :=
  ∀ n, P4390078608318756120.a n = A282452 n

end A282452

/-!
# A282453: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 475", based on the 5-celled von Neumann neighborhood.

The programs for A282453, the canonical program `A282453.P10479273479909990075` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282453 has offset 0).

The definition of A282453 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282453.P4000869334814521261

`ogf((1+x+2x^2-x^3)/(1-5x^2+4x^4))`
-/

namespace A282453.P4000869334814521261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, -1] [1, 0, -5, 0, 4] n

end

end A282453.P4000869334814521261

namespace A282453

/-- `ogf((1+x+2x^2-x^3)/(1-5x^2+4x^4))` -/
def P4000869334814521261.Spec : Prop :=
  ∀ n, P4000869334814521261.a n = A282453 n

/-- Found by the tactic `generating_function`. -/
theorem P4000869334814521261.correct : P4000869334814521261.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A282453, Nat.add_sub_cancel, A282453.P4000869334814521261.a, A282453.P10479273479909990075.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A282453

/-! ## A282453.P10479273479909990075

`5*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=1, a(2)=7, a(3)=4`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282453

/-- `5*a(n-2)-4*a(n-4)` -/
def P10479273479909990075.Spec : Prop :=
  ∀ n, P10479273479909990075.a n = A282453 n

theorem P10479273479909990075.correct : P10479273479909990075.Spec := by
  intro n
  simp only [A282453]

end A282453

/-! ## A282453.P8922672432405387526

`2^xor(1, n)-(n+1)%2`
-/

namespace A282453.P8922672432405387526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ Nat.xor 1 n : ℤ) - (((n + 1) % 2 : ℕ) : ℤ)

end

end A282453.P8922672432405387526

namespace A282453

/-- `2^xor(1, n)-(n+1)%2` -/
def P8922672432405387526.Spec : Prop :=
  ∀ n, P8922672432405387526.a n = A282453 n

end A282453

/-! ## A282453.P13310047358611840652

`2^xor(1, n)-(1-n%2)`
-/

namespace A282453.P13310047358611840652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ Nat.xor 1 n : ℤ) - (1 - ((n % 2 : ℕ) : ℤ))

end

end A282453.P13310047358611840652

namespace A282453

/-- `2^xor(1, n)-(1-n%2)` -/
def P13310047358611840652.Spec : Prop :=
  ∀ n, P13310047358611840652.a n = A282453 n

end A282453

/-! ## A282453.P4134429399364374190

`A051049(xor(1, n))`
-/

namespace A282453.P4134429399364374190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051049 (Nat.xor 1 n)

end

end A282453.P4134429399364374190

namespace A282453

/-- `A051049(xor(1, n))` -/
def P4134429399364374190.Spec : Prop :=
  ∀ n, P4134429399364374190.a n = A282453 n

end A282453

/-! ## A282453.P14257525871268590303

`A141023(xor(1, n))+1`
-/

namespace A282453.P14257525871268590303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141023 (Nat.xor 1 n) + 1

end

end A282453.P14257525871268590303

namespace A282453

/-- `A141023(xor(1, n))+1` -/
def P14257525871268590303.Spec : Prop :=
  ∀ n, P14257525871268590303.a n = A282453 n

end A282453

/-! ## A282453.P14828813016062658448

`A052531(xor(1, n))-1`
-/

namespace A282453.P14828813016062658448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052531 (Nat.xor 1 n) - 1

end

end A282453.P14828813016062658448

namespace A282453

/-- `A052531(xor(1, n))-1` -/
def P14828813016062658448.Spec : Prop :=
  ∀ n, P14828813016062658448.a n = A282453 n

end A282453

/-! ## A282453.P5347307471698744975

`A140590(n)-gcd(2, n)`
-/

namespace A282453.P5347307471698744975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140590 n - (Nat.gcd 2 n : ℤ)

end

end A282453.P5347307471698744975

namespace A282453

/-- `A140590(n)-gcd(2, n)` -/
def P5347307471698744975.Spec : Prop :=
  ∀ n, P5347307471698744975.a n = A282453 n

end A282453

/-! ## A282453.P8426006954232776445

`A094360(n)-and(1, n)`
-/

namespace A282453.P8426006954232776445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094360 n - (Nat.land 1 n : ℤ)

end

end A282453.P8426006954232776445

namespace A282453

/-- `A094360(n)-and(1, n)` -/
def P8426006954232776445.Spec : Prop :=
  ∀ n, P8426006954232776445.a n = A282453 n

end A282453

/-! ## A282453.P13708556487709001042

`A106624(A014601(xor(1, n)))`
-/

namespace A282453.P13708556487709001042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106624 (A014601 (Nat.xor 1 n)).toNat

end

end A282453.P13708556487709001042

namespace A282453

/-- `A106624(A014601(xor(1, n)))` -/
def P13708556487709001042.Spec : Prop :=
  ∀ n, P13708556487709001042.a n = A282453 n

end A282453

/-! ## A282453.P16197571854591191081

`A277800(n)+A080924(n)`
-/

namespace A282453.P16197571854591191081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277800 n + A080924 n

end

end A282453.P16197571854591191081

namespace A282453

/-- `A277800(n)+A080924(n)` -/
def P16197571854591191081.Spec : Prop :=
  ∀ n, P16197571854591191081.a n = A282453 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16197571854591191081.correct : P16197571854591191081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282453] [A282453.P16197571854591191081.a, A282453.P10479273479909990075.a] [A080924, A080924.P14737859109642464740.a, A277800, A277800.P17841282104543833248.a]

end A282453

/-! ## A282453.P13314475371292512062

`A270797(n)+A092808(n)`
-/

namespace A282453.P13314475371292512062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270797 n + A092808 n

end

end A282453.P13314475371292512062

namespace A282453

/-- `A270797(n)+A092808(n)` -/
def P13314475371292512062.Spec : Prop :=
  ∀ n, P13314475371292512062.a n = A282453 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13314475371292512062.correct : P13314475371292512062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282453] [A282453.P13314475371292512062.a, A282453.P10479273479909990075.a] [A092808, A092808.P15541027544300357919.a, A270797, A270797.P7614380881823318460.a]

end A282453

/-! ## A282453.P1995857220058048146

`A094360(n)-A000035(n)`
-/

namespace A282453.P1995857220058048146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094360 n - A000035 n

end

end A282453.P1995857220058048146

namespace A282453

/-- `A094360(n)-A000035(n)` -/
def P1995857220058048146.Spec : Prop :=
  ∀ n, P1995857220058048146.a n = A282453 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1995857220058048146.correct : P1995857220058048146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282453] [A282453.P1995857220058048146.a, A282453.P10479273479909990075.a] [A000035, A000035.P2023072528413494694.a, A094360, A094360.P14550297728188892494.a]

end A282453

/-! ## A282453.P15526143950001122561

`A135520(n)-A059841(n)`
-/

namespace A282453.P15526143950001122561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135520 n - A059841 n

end

end A282453.P15526143950001122561

namespace A282453

/-- `A135520(n)-A059841(n)` -/
def P15526143950001122561.Spec : Prop :=
  ∀ n, P15526143950001122561.a n = A282453 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15526143950001122561.correct : P15526143950001122561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282453] [A282453.P15526143950001122561.a, A282453.P10479273479909990075.a] [A059841, A059841.P7264174615531153985.a, A135520, A135520.P11734287193580949509.a]

end A282453

/-! ## A282453.P11177506119406796767

`A277867(n)-A225883(n)`
-/

namespace A282453.P11177506119406796767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277867 n - A225883 n

end

end A282453.P11177506119406796767

namespace A282453

/-- `A277867(n)-A225883(n)` -/
def P11177506119406796767.Spec : Prop :=
  ∀ n, P11177506119406796767.a n = A282453 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11177506119406796767.correct : P11177506119406796767.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282453] [A282453.P11177506119406796767.a, A282453.P10479273479909990075.a] [A225883, A225883.P7216556814437295336.a, A277867, A277867.P5110611722335540943.a]

end A282453

/-! ## A282453.P2806453600746282638

`A281500(n)-A284354(n)`
-/

namespace A282453.P2806453600746282638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281500 n - A284354 n

end

end A282453.P2806453600746282638

namespace A282453

/-- `A281500(n)-A284354(n)` -/
def P2806453600746282638.Spec : Prop :=
  ∀ n, P2806453600746282638.a n = A282453 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2806453600746282638.correct : P2806453600746282638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282453] [A282453.P2806453600746282638.a, A282453.P10479273479909990075.a] [A281500, A281500.P2681938232247418297.a, A284354, A284354.P15400615689942802853.f1, A284354.P15400615689942802853.a, A117856, A117856.P15098391357658261084.a]

end A282453

/-! ## A282453.P7515503819528772696

`A094361(n)%A048578(n)`
-/

namespace A282453.P7515503819528772696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094361 n) (A048578 n)

end

end A282453.P7515503819528772696

namespace A282453

/-- `A094361(n)%A048578(n)` -/
def P7515503819528772696.Spec : Prop :=
  ∀ n, P7515503819528772696.a n = A282453 n

end A282453

/-! ## A282453.P5151552034873089318

`xor(A080610(n), A092808(n))`
-/

namespace A282453.P5151552034873089318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A080610 n) (A092808 n)

end

end A282453.P5151552034873089318

namespace A282453

/-- `xor(A080610(n), A092808(n))` -/
def P5151552034873089318.Spec : Prop :=
  ∀ n, P5151552034873089318.a n = A282453 n

end A282453

/-! ## A282453.P4522132245657831608

`xor(A084221(n), A166920(n))`
-/

namespace A282453.P4522132245657831608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A084221 n) (A166920 n)

end

end A282453.P4522132245657831608

namespace A282453

/-- `xor(A084221(n), A166920(n))` -/
def P4522132245657831608.Spec : Prop :=
  ∀ n, P4522132245657831608.a n = A282453 n

end A282453

/-! ## A282453.P2988567702705365474

`xor(A000225(n), A277800(n))`
-/

namespace A282453.P2988567702705365474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000225 n) (A277800 n)

end

end A282453.P2988567702705365474

namespace A282453

/-- `xor(A000225(n), A277800(n))` -/
def P2988567702705365474.Spec : Prop :=
  ∀ n, P2988567702705365474.a n = A282453 n

end A282453

/-!
# A282454: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 475", based on the 5-celled von Neumann neighborhood.

The programs for A282454, the canonical program `A282454.P2078084053358203592` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282454 has offset 0).

The definition of A282454 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282454.P6619452539412560793

`ogf((1+2x+2x^2-8x^3)/(1-5x^2+4x^4))`
-/

namespace A282454.P6619452539412560793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, -8] [1, 0, -5, 0, 4] n

end

end A282454.P6619452539412560793

namespace A282454

/-- `ogf((1+2x+2x^2-8x^3)/(1-5x^2+4x^4))` -/
def P6619452539412560793.Spec : Prop :=
  ∀ n, P6619452539412560793.a n = A282454 n

/-- Found by the tactic `generating_function`. -/
theorem P6619452539412560793.correct : P6619452539412560793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A282454, Nat.add_sub_cancel, A282454.P6619452539412560793.a, A282454.P2078084053358203592.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A282454

/-! ## A282454.P2078084053358203592

`5*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282454

/-- `5*a(n-2)-4*a(n-4)` -/
def P2078084053358203592.Spec : Prop :=
  ∀ n, P2078084053358203592.a n = A282454 n

theorem P2078084053358203592.correct : P2078084053358203592.Spec := by
  intro n
  simp only [A282454]

end A282454

/-! ## A282454.P11543208186529312076

`abs(2-gcd(2, n)^(n+1))+1`
-/

namespace A282454.P11543208186529312076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (Nat.gcd 2 n ^ (n + 1) : ℤ)| + 1

end

end A282454.P11543208186529312076

namespace A282454

/-- `abs(2-gcd(2, n)^(n+1))+1` -/
def P11543208186529312076.Spec : Prop :=
  ∀ n, P11543208186529312076.a n = A282454 n

end A282454

/-! ## A282454.P5570439811098349883

`2^or(1, n)-a(n-1)+1` with `a(0)=1`
-/

namespace A282454.P5570439811098349883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ Nat.lor 1 n : ℤ) - a (n - 1) + 1

end

end A282454.P5570439811098349883

namespace A282454

/-- `2^or(1, n)-a(n-1)+1` -/
def P5570439811098349883.Spec : Prop :=
  ∀ n, P5570439811098349883.a n = A282454 n

end A282454

/-! ## A282454.P8552926110388965075

`xor(1, A279872(n))+1`
-/

namespace A282454.P8552926110388965075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A279872 n) + 1

end

end A282454.P8552926110388965075

namespace A282454

/-- `xor(1, A279872(n))+1` -/
def P8552926110388965075.Spec : Prop :=
  ∀ n, P8552926110388965075.a n = A282454 n

end A282454

/-! ## A282454.P17046797397530708118

`A084181(n)+and(1, n)`
-/

namespace A282454.P17046797397530708118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084181 n + (Nat.land 1 n : ℤ)

end

end A282454.P17046797397530708118

namespace A282454

/-- `A084181(n)+and(1, n)` -/
def P17046797397530708118.Spec : Prop :=
  ∀ n, P17046797397530708118.a n = A282454 n

end A282454

/-! ## A282454.P8071307359450684343

`2^(n+1)-A280412(n)`
-/

namespace A282454.P8071307359450684343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A280412 n

end

end A282454.P8071307359450684343

namespace A282454

/-- `2^(n+1)-A280412(n)` -/
def P8071307359450684343.Spec : Prop :=
  ∀ n, P8071307359450684343.a n = A282454 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8071307359450684343.correct : P8071307359450684343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282454] [A282454.P8071307359450684343.a, A282454.P2078084053358203592.a] [A280412, A280412.P15021962492730778061.a]

end A282454

/-! ## A282454.P13065490194954435339

`(A000225(n+1)-2)*char[2*n]+2`
-/

namespace A282454.P13065490194954435339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000225 (n + 1) - 2) * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + 2

end

end A282454.P13065490194954435339

namespace A282454

/-- `(A000225(n+1)-2)*char[2*n]+2` -/
def P13065490194954435339.Spec : Prop :=
  ∀ n, P13065490194954435339.a n = A282454 n

end A282454

/-! ## A282454.P16051687305210221375

`A000225(n*char[2*n]+1)+n%2`
-/

namespace A282454.P16051687305210221375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n * (if ∃ j, f1 j = n then 1 else 0) + 1) + ((n % 2 : ℕ) : ℤ)

end

end A282454.P16051687305210221375

namespace A282454

/-- `A000225(n*char[2*n]+1)+n%2` -/
def P16051687305210221375.Spec : Prop :=
  ∀ n, P16051687305210221375.a n = A282454 n

end A282454

/-! ## A282454.P1262421453718828676

`A084184(A141310(n))`
-/

namespace A282454.P1262421453718828676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084184 (A141310 n).toNat

end

end A282454.P1262421453718828676

namespace A282454

/-- `A084184(A141310(n))` -/
def P1262421453718828676.Spec : Prop :=
  ∀ n, P1262421453718828676.a n = A282454 n

end A282454

/-! ## A282454.P5239850272117796378

`A014551(A193356(n+1))`
-/

namespace A282454.P5239850272117796378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014551 (A193356 (n + 1)).toNat

end

end A282454.P5239850272117796378

namespace A282454

/-- `A014551(A193356(n+1))` -/
def P5239850272117796378.Spec : Prop :=
  ∀ n, P5239850272117796378.a n = A282454 n

end A282454

/-! ## A282454.P7495968772726792007

`A094360(A124625(n+1))`
-/

namespace A282454.P7495968772726792007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094360 (A124625 (n + 1)).toNat

end

end A282454.P7495968772726792007

namespace A282454

/-- `A094360(A124625(n+1))` -/
def P7495968772726792007.Spec : Prop :=
  ∀ n, P7495968772726792007.a n = A282454 n

end A282454

/-! ## A282454.P11945943926078998467

`A052955(A265722(n+1))`
-/

namespace A282454.P11945943926078998467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A265722 (n + 1)).toNat

end

end A282454.P11945943926078998467

namespace A282454

/-- `A052955(A265722(n+1))` -/
def P11945943926078998467.Spec : Prop :=
  ∀ n, P11945943926078998467.a n = A282454 n

end A282454

/-! ## A282454.P12935371133892039945

`A387325(A266303(n+1))`
-/

namespace A282454.P12935371133892039945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387325 (A266303 (n + 1)).toNat

end

end A282454.P12935371133892039945

namespace A282454

/-- `A387325(A266303(n+1))` -/
def P12935371133892039945.Spec : Prop :=
  ∀ n, P12935371133892039945.a n = A282454 n

end A282454

/-! ## A282454.P17669832339965541278

`A084181(n)+A000035(n)`
-/

namespace A282454.P17669832339965541278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084181 n + A000035 n

end

end A282454.P17669832339965541278

namespace A282454

/-- `A084181(n)+A000035(n)` -/
def P17669832339965541278.Spec : Prop :=
  ∀ n, P17669832339965541278.a n = A282454 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17669832339965541278.correct : P17669832339965541278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282454] [A282454.P17669832339965541278.a, A282454.P2078084053358203592.a] [A000035, A000035.P2023072528413494694.a, A084181, A084181.P6340182392316732116.a]

end A282454

/-! ## A282454.P3351718212558773114

`A279872(n)+A010673(n)`
-/

namespace A282454.P3351718212558773114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279872 n + A010673 n

end

end A282454.P3351718212558773114

namespace A282454

/-- `A279872(n)+A010673(n)` -/
def P3351718212558773114.Spec : Prop :=
  ∀ n, P3351718212558773114.a n = A282454 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3351718212558773114.correct : P3351718212558773114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282454] [A282454.P3351718212558773114.a, A282454.P2078084053358203592.a] [A010673, A010673.P315411129155871031.a, A279872, A279872.P12921250634280467630.a]

end A282454

/-! ## A282454.P13688673410395890735

`A281500(n)-A284353(n)`
-/

namespace A282454.P13688673410395890735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281500 n - A284353 n

end

end A282454.P13688673410395890735

namespace A282454

/-- `A281500(n)-A284353(n)` -/
def P13688673410395890735.Spec : Prop :=
  ∀ n, P13688673410395890735.a n = A282454 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13688673410395890735.correct : P13688673410395890735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282454] [A282454.P13688673410395890735.a, A282454.P2078084053358203592.a] [A281500, A281500.P2681938232247418297.a, A284353, A284353.P5715790127130941889.a, A117856, A117856.P15098391357658261084.a]

end A282454

/-! ## A282454.P6314579527222941780

`A000034(n)*A084181(n)`
-/

namespace A282454.P6314579527222941780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A084181 n

end

end A282454.P6314579527222941780

namespace A282454

/-- `A000034(n)*A084181(n)` -/
def P6314579527222941780.Spec : Prop :=
  ∀ n, P6314579527222941780.a n = A282454 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6314579527222941780.correct : P6314579527222941780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282454] [A282454.P6314579527222941780.a, A282454.P2078084053358203592.a] [A000034, A000034.P10773112074177680709.a, A084181, A084181.P6340182392316732116.a]

end A282454

/-! ## A282454.P9645933433538597944

`A282655(gcd(n, A010675(n)))`
-/

namespace A282454.P9645933433538597944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282655 (Int.gcd (n : ℤ) (A010675 n))

end

end A282454.P9645933433538597944

namespace A282454

/-- `A282655(gcd(n, A010675(n)))` -/
def P9645933433538597944.Spec : Prop :=
  ∀ n, P9645933433538597944.a n = A282454 n

end A282454

/-! ## A282454.P18240458758523978811

`gcd(A010679(n), A282803(n))`
-/

namespace A282454.P18240458758523978811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010679 n) (A282803 n)

end

end A282454.P18240458758523978811

namespace A282454

/-- `gcd(A010679(n), A282803(n))` -/
def P18240458758523978811.Spec : Prop :=
  ∀ n, (P18240458758523978811.a n : ℤ) = A282454 n

end A282454

/-!
# A282455: Repdigit numbers that are the sum of two nonzero squares.

The programs for A282455, there is no canonical definition to state claims against.
-/

/-! ## A282455.P8300721265917727526

`9*(A003146(xor(n, a(floor(n/2))))+2)` with `a(0)=2, a(1)=5, a(2)=8`
-/

namespace A282455.P8300721265917727526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5, 8] fun n a =>
  9 * (A003146 (Int.xor (n : ℤ) (a ⌊(n : ℚ) / 2⌋.toNat)).toNat + 2)

end

end A282455.P8300721265917727526

/-!
# A282457: Numbers k such that 7*10^k - 47 is prime.

The programs for A282457, there is no canonical definition to state claims against.
-/

/-! ## A282457.P8663047409712103153

`∑[A189965(A249390(n)²)]`
-/

namespace A282457.P8663047409712103153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189965 (A249390 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282457.P8663047409712103153

/-! ## A282457.P8560916239017496431

`∑[gcd(A329663(n+5), A329709(3*n))]`
-/

namespace A282457.P8560916239017496431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A329663 (n + 5)) (A329709 (3 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282457.P8560916239017496431

/-! ## A282457.P12297034493022333089

`lt[A136020(n+2), A006218(A343881(2*(n+3)))]`
-/

namespace A282457.P12297034493022333089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136020 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (A343881 (2 * (n + 3))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A282457.P12297034493022333089

/-! ## A282457.P14615939501989570281

`lt[A059657(n+3), A121028(A343881(2*(n+3)))]`
-/

namespace A282457.P14615939501989570281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059657 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121028 (A343881 (2 * (n + 3))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A282457.P14615939501989570281

/-!
# A282459: Number of composite numbers of the form 2*n - 2^k + 1 (k > 0, 2^k < 2*n + 1).

The programs for A282459, there is no canonical definition to state claims against.
-/

/-! ## A282459.P1432850488676101227

`A057354(A000120(Δ[A020695(n)]))`
-/

namespace A282459.P1432850488676101227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (A000120 (f1 (n + 1) - f1 n).toNat).toNat

end

end A282459.P1432850488676101227

/-! ## A282459.P17348386780701793249

`A051764(A213651(∑[n]))`
-/

namespace A282459.P17348386780701793249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051764 (A213651 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A282459.P17348386780701793249

/-! ## A282459.P11154569391057567524

`A076489(A008763(n+4)*A370890(2*n+1))`
-/

namespace A282459.P11154569391057567524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076489 (A008763 (n + 4) * A370890 (2 * n + 1)).toNat

end

end A282459.P11154569391057567524

/-! ## A282459.P10654531015001945685

`A068307(n+1)%A240698(A008000(3*n+4))`
-/

namespace A282459.P10654531015001945685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068307 (n + 1)) (A240698 (A008000 (3 * n + 4)).toNat)

end

end A282459.P10654531015001945685

/-! ## A282459.P225917803398586183

`A025901(2*(n+1))+A008683(A080054(3*(n+1)))`
-/

namespace A282459.P225917803398586183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025901 (2 * (n + 1)) + A008683 (A080054 (3 * (n + 1))).toNat

end

end A282459.P225917803398586183

/-!
# A282460: Number of groups of order n^2.

The programs for A282460, there is no canonical definition to state claims against.
-/

/-! ## A282460.P14261573180947382283

`A000001(n²)`
-/

namespace A282460.P14261573180947382283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (n ^ 2)

end

end A282460.P14261573180947382283

/-! ## A282460.P15081625541915917574

`sqrt(A297420(n²))`
-/

namespace A282460.P15081625541915917574
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A297420 (n ^ 2) : ℝ)

end

end A282460.P15081625541915917574

/-! ## A282460.P656528531194152388

`A000001(A000290(n)+char[2])+char[2]`
-/

namespace A282460.P656528531194152388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (A000290 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A282460.P656528531194152388

/-! ## A282460.P14132997161526986059

`A000001(n^ceil(atan(n)))*A057427(n)`
-/

namespace A282460.P14132997161526986059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌈Real.arctan (n : ℝ)⌉ : ℤ))).toNat * A057427 n

end

end A282460.P14132997161526986059

/-!
# A282462: Integers but with the primes cubed.

The programs for A282462, the canonical program `A282462.P16013334496872017195` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282462 has offset 0).

The definition of A282462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282462.P13517532026461529031

`n^3^∑{p}[n, val(#, n)]`
-/

namespace A282462.P13517532026461529031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3 ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p n)

end

end A282462.P13517532026461529031

namespace A282462

/-- `n^3^∑{p}[n, val(#, n)]` -/
def P13517532026461529031.Spec : Prop :=
  ∀ n, (P13517532026461529031.a n : ℤ) = A282462 n

end A282462

/-! ## A282462.P16525594872926272342

`n^3^∑{p}[n, C(#, n)]`
-/

namespace A282462.P16525594872926272342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n)

end

end A282462.P16525594872926272342

namespace A282462

/-- `n^3^∑{p}[n, C(#, n)]` -/
def P16525594872926272342.Spec : Prop :=
  ∀ n, (P16525594872926272342.a n : ℤ) = A282462 n

end A282462

/-! ## A282462.P16988710203701648171

`n²^∏{p}[n, val(#, n)]*n`
-/

namespace A282462.P16988710203701648171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ (∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p n) * n

end

end A282462.P16988710203701648171

namespace A282462

/-- `n²^∏{p}[n, val(#, n)]*n` -/
def P16988710203701648171.Spec : Prop :=
  ∀ n, (P16988710203701648171.a n : ℤ) = A282462 n

end A282462

/-! ## A282462.P18191369659970157842

`C(n, ∑{e}[n, #]!%2)²*n`
-/

namespace A282462.P18191369659970157842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) % 2) ^ 2 * n

end

end A282462.P18191369659970157842

namespace A282462

/-- `C(n, ∑{e}[n, #]!%2)²*n` -/
def P18191369659970157842.Spec : Prop :=
  ∀ n, (P18191369659970157842.a n : ℤ) = A282462 n

end A282462

/-! ## A282462.P16290354318911836134

`n*gcd(n, A007918(n))²`
-/

namespace A282462.P16290354318911836134
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Int.gcd (n : ℤ) (A007918 n) ^ 2

end

end A282462.P16290354318911836134

namespace A282462

/-- `n*gcd(n, A007918(n))²` -/
def P16290354318911836134.Spec : Prop :=
  ∀ n, (P16290354318911836134.a n : ℤ) = A282462 n

end A282462

/-! ## A282462.P17487875472876954326

`n*gcd(n², A030664(n))`
-/

namespace A282462.P17487875472876954326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Int.gcd (n ^ 2 : ℤ) (A030664 n)

end

end A282462.P17487875472876954326

namespace A282462

/-- `n*gcd(n², A030664(n))` -/
def P17487875472876954326.Spec : Prop :=
  ∀ n, (P17487875472876954326.a n : ℤ) = A282462 n

end A282462

/-! ## A282462.P3317253680826855754

`n^(C(2, A003415(n))+1)`
-/

namespace A282462.P3317253680826855754
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (Nat.choose 2 (A003415 n).toNat + 1)

end

end A282462.P3317253680826855754

namespace A282462

/-- `n^(C(2, A003415(n))+1)` -/
def P3317253680826855754.Spec : Prop :=
  ∀ n, (P3317253680826855754.a n : ℤ) = A282462 n

end A282462

/-! ## A282462.P7329952534511205219

`n^A002893(∑{p}[n, val(#, n)])`
-/

namespace A282462.P7329952534511205219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A002893 (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p n) : ℤ)

end

end A282462.P7329952534511205219

namespace A282462

/-- `n^A002893(∑{p}[n, val(#, n)])` -/
def P7329952534511205219.Spec : Prop :=
  ∀ n, P7329952534511205219.a n = (A282462 n : ℚ)

end A282462

/-! ## A282462.P9609335429768958475

`n^A072154(∑{p}[n, val(#, n)])`
-/

namespace A282462.P9609335429768958475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A072154 (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p n) : ℤ)

end

end A282462.P9609335429768958475

namespace A282462

/-- `n^A072154(∑{p}[n, val(#, n)])` -/
def P9609335429768958475.Spec : Prop :=
  ∀ n, P9609335429768958475.a n = (A282462 n : ℚ)

end A282462

/-! ## A282462.P12862224497983502489

`n^A107129(∑{p}[n, val(#, n)])`
-/

namespace A282462.P12862224497983502489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A107129 (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p n) : ℤ)

end

end A282462.P12862224497983502489

namespace A282462

/-- `n^A107129(∑{p}[n, val(#, n)])` -/
def P12862224497983502489.Spec : Prop :=
  ∀ n, P12862224497983502489.a n = (A282462 n : ℚ)

end A282462

/-! ## A282462.P16013334496872017195

`(n+1)*(A103164(n)-n)+n`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A282462

/-- `(n+1)*(A103164(n)-n)+n` -/
def P16013334496872017195.Spec : Prop :=
  ∀ n, P16013334496872017195.a n = A282462 n

theorem P16013334496872017195.correct : P16013334496872017195.Spec := by
  intro n
  simp only [A282462]

end A282462

/-! ## A282462.P4123798850807023832

`n^gcd(3, char[A020639(n+2)]+2)`
-/

namespace A282462.P4123798850807023832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.gcd 3 ((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 2)

end

end A282462.P4123798850807023832

namespace A282462

/-- `n^gcd(3, char[A020639(n+2)]+2)` -/
def P4123798850807023832.Spec : Prop :=
  ∀ n, (P4123798850807023832.a n : ℤ) = A282462 n

end A282462

/-! ## A282462.P522460870302158591

`n*A089026(A028310(n))²`
-/

namespace A282462.P522460870302158591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A089026 (A028310 n).toNat ^ 2

end

end A282462.P522460870302158591

namespace A282462

/-- `n*A089026(A028310(n))²` -/
def P522460870302158591.Spec : Prop :=
  ∀ n, P522460870302158591.a n = A282462 n

end A282462

/-! ## A282462.P4690873278566449167

`A103164(n)²/A028310(n)`
-/

namespace A282462.P4690873278566449167
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103164 n ^ 2 : ℚ) / (A028310 n : ℚ)

end

end A282462.P4690873278566449167

namespace A282462

/-- `A103164(n)²/A028310(n)` -/
def P4690873278566449167.Spec : Prop :=
  ∀ n, P4690873278566449167.a n = (A282462 n : ℚ)

end A282462

/-! ## A282462.P10877992157062834955

`n^A038722(C(n, A007918(n))+1)`
-/

namespace A282462.P10877992157062834955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A038722 (Nat.choose n (A007918 n).toNat + 1) : ℤ)

end

end A282462.P10877992157062834955

namespace A282462

/-- `n^A038722(C(n, A007918(n))+1)` -/
def P10877992157062834955.Spec : Prop :=
  ∀ n, P10877992157062834955.a n = (A282462 n : ℚ)

end A282462

/-! ## A282462.P17794113714895268820

`n*A000290(A103164(n)/A028310(n))`
-/

namespace A282462.P17794113714895268820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000290 (SequenceMachineLib.roundAway ((A103164 n : ℚ) / (A028310 n : ℚ))).toNat

end

end A282462.P17794113714895268820

namespace A282462

/-- `n*A000290(A103164(n)/A028310(n))` -/
def P17794113714895268820.Spec : Prop :=
  ∀ n, P17794113714895268820.a n = A282462 n

end A282462

/-! ## A282462.P17064110527407295922

`n*A103164(A103164(n)/A028310(n))`
-/

namespace A282462.P17064110527407295922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A103164 (SequenceMachineLib.roundAway ((A103164 n : ℚ) / (A028310 n : ℚ))).toNat

end

end A282462.P17064110527407295922

namespace A282462

/-- `n*A103164(A103164(n)/A028310(n))` -/
def P17064110527407295922.Spec : Prop :=
  ∀ n, P17064110527407295922.a n = A282462 n

end A282462

/-! ## A282462.P6889071349659310249

`n*A014973(A257088(n))²`
-/

namespace A282462.P6889071349659310249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A014973 (A257088 n).toNat ^ 2

end

end A282462.P6889071349659310249

namespace A282462

/-- `n*A014973(A257088(n))²` -/
def P6889071349659310249.Spec : Prop :=
  ∀ n, P6889071349659310249.a n = A282462 n

end A282462

/-! ## A282462.P18115985732649229808

`n^(A105700(2*n)+1)`
-/

namespace A282462.P18115985732649229808
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A105700 (2 * n) + 1 : ℤ)

end

end A282462.P18115985732649229808

namespace A282462

/-- `n^(A105700(2*n)+1)` -/
def P18115985732649229808.Spec : Prop :=
  ∀ n, P18115985732649229808.a n = (A282462 n : ℚ)

end A282462

/-! ## A282462.P10784125303872525738

`n^A014963(A308669(∑{e}[n, #]+1))`
-/

namespace A282462.P10784125303872525738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A014963 (A308669 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + 1)).toNat : ℤ)

end

end A282462.P10784125303872525738

namespace A282462

/-- `n^A014963(A308669(∑{e}[n, #]+1))` -/
def P10784125303872525738.Spec : Prop :=
  ∀ n, P10784125303872525738.a n = (A282462 n : ℚ)

end A282462

/-!
# A282463: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers, x == y (mod 2) and z <= w such that both x and x^2 + 62*x*y + y^2 are squares.

The programs for A282463, there is no canonical definition to state claims against.
-/

/-! ## A282463.P5047060452141214005

`A265917(lcm(A005408(n), A038208(n)))`
-/

namespace A282463.P5047060452141214005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265917 (Int.lcm (A005408 n) (A038208 n))

end

end A282463.P5047060452141214005

/-! ## A282463.P5343631500269508773

`A001221(or(2^n+n, ∑[n+4]))`
-/

namespace A282463.P5343631500269508773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.lor (2 ^ n + n) (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A282463.P5343631500269508773

/-! ## A282463.P3750418946031835263

`A300712(lt[ceil(xor(1, n)/2), 9-(-1)^n])`
-/

namespace A282463.P3750418946031835263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 n : ℚ) / 2⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300712 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A282463.P3750418946031835263

/-! ## A282463.P1109165246499174523

`A086014((6*n+2)²)+1-char[2^n-1]`
-/

namespace A282463.P1109165246499174523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086014 ((6 * n + 2) ^ 2) + (1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ))

end

end A282463.P1109165246499174523

/-!
# A282464: a(n) = Sum_{i=0..n} i*Fibonacci(i)^2.

The programs for A282464, the canonical program `A282464.P11749306293705029554` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282464 has offset 0).

The definition of A282464 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A282464.P11749306293705029554

`ogf((x-2x^2+4x^3-2x^4+x^5)/(1-5x+4x^2+10x^3-10x^4-4x^5+5x^6-x^7))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282464

/-- `ogf((x-2x^2+4x^3-2x^4+x^5)/(1-5x+4x^2+10x^3-10x^4-4x^5+5x^6-x^7))` -/
def P11749306293705029554.Spec : Prop :=
  ∀ n, P11749306293705029554.a n = A282464 n

theorem P11749306293705029554.correct : P11749306293705029554.Spec := by
  intro n
  simp only [A282464]

end A282464

/-! ## A282464.P13691504584842999743

`∑[n*round(ϕ^n/sqrt(5))²]`
-/

namespace A282464.P13691504584842999743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282464.P13691504584842999743

namespace A282464

/-- `∑[n*round(ϕ^n/sqrt(5))²]` -/
def P13691504584842999743.Spec : Prop :=
  ∀ n, P13691504584842999743.a n = A282464 n

end A282464

/-! ## A282464.P12217486280493518311

`∑[n*A175395(n)]/2`
-/

namespace A282464.P12217486280493518311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A175395 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A282464.P12217486280493518311

namespace A282464

/-- `∑[n*A175395(n)]/2` -/
def P12217486280493518311.Spec : Prop :=
  ∀ n, P12217486280493518311.a n = (A282464 n : ℚ)

end A282464

/-! ## A282464.P1155741606652552552

`n*A000045(n)*A000045(n+1)-A000045(n)²+(1+(-1)^(n-1))/2`
-/

namespace A282464.P1155741606652552552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A000045 n * A000045 (n + 1) - A000045 n ^ 2 : ℚ) + (1 + (-1 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) / 2

end

end A282464.P1155741606652552552

namespace A282464

/-- `n*A000045(n)*A000045(n+1)-A000045(n)²+(1+(-1)^(n-1))/2` -/
def P1155741606652552552.Spec : Prop :=
  ∀ n, P1155741606652552552.a n = (A282464 n : ℚ)

end A282464

/-! ## A282464.P5653478584382209645

`∑[2*n*2*floor(A187893(n)/3)²]/4`
-/

namespace A282464.P5653478584382209645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * (2 * ⌊(A187893 n : ℚ) / 3⌋ ^ 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A282464.P5653478584382209645

namespace A282464

/-- `∑[2*n*2*floor(A187893(n)/3)²]/4` -/
def P5653478584382209645.Spec : Prop :=
  ∀ n, P5653478584382209645.a n = (A282464 n : ℚ)

end A282464

/-! ## A282464.P8575779585524189441

`∑[A169630(n+1)]-A169630(n+1)`
-/

namespace A282464.P8575779585524189441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169630 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A169630 (n + 1)

end

end A282464.P8575779585524189441

namespace A282464

/-- `∑[A169630(n+1)]-A169630(n+1)` -/
def P8575779585524189441.Spec : Prop :=
  ∀ n, P8575779585524189441.a n = A282464 n

end A282464

/-!
# A282465: a(n) = 11*Fibonacci(n+3) + Fibonacci(n-8) with n>=0.

The programs for A282465, the canonical program `A282465.P5780392656488001113` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282465 has offset 0).

The definition of A282465 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A282465.P6029422501639794494

`ogf((1+45x)/(1-x-x^2))`
-/

namespace A282465.P6029422501639794494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 45] [1, -1, -1] n

end

end A282465.P6029422501639794494

namespace A282465

/-- `ogf((1+45x)/(1-x-x^2))` -/
def P6029422501639794494.Spec : Prop :=
  ∀ n, P6029422501639794494.a n = A282465 n

/-- Found by the tactic `generating_function`. -/
theorem P6029422501639794494.correct : P6029422501639794494.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A282465, Nat.add_sub_cancel, A282465.P6029422501639794494.a, A282465.P5780392656488001113.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A282465

/-! ## A282465.P5780392656488001113

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=46`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282465

/-- `a(n-1)+a(n-2)` -/
def P5780392656488001113.Spec : Prop :=
  ∀ n, (P5780392656488001113.a n : ℤ) = A282465 n

theorem P5780392656488001113.correct : P5780392656488001113.Spec := by
  intro n
  simp only [A282465]

end A282465

/-! ## A282465.P837262788674851361

`44*A000045(n)+A000045(n+2)`
-/

namespace A282465.P837262788674851361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  44 * A000045 n + A000045 (n + 2)

end

end A282465.P837262788674851361

namespace A282465

/-- `44*A000045(n)+A000045(n+2)` -/
def P837262788674851361.Spec : Prop :=
  ∀ n, P837262788674851361.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P837262788674851361.correct : P837262788674851361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P837262788674851361.a, A282465.P5780392656488001113.a] [A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P1536399922665397023

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=46`

`floor` is left out, it is the identity on integers.
-/

namespace A282465.P1536399922665397023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 46] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A282465.P1536399922665397023

namespace A282465

/-- `a(n-1)-floor(-a(n-2))` -/
def P1536399922665397023.Spec : Prop :=
  ∀ n, P1536399922665397023.a n = A282465 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1536399922665397023.correct : P1536399922665397023.Spec := by
  sequence_tactic Tactics.keepers_merged [A282465] [A282465.P1536399922665397023.a, A282465.P5780392656488001113.a] []

end A282465

/-! ## A282465.P4906309640129394374

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=46`

`floor` is left out, it is the identity on integers.
-/

namespace A282465.P4906309640129394374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 46] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A282465.P4906309640129394374

namespace A282465

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P4906309640129394374.Spec : Prop :=
  ∀ n, P4906309640129394374.a n = A282465 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4906309640129394374.correct : P4906309640129394374.Spec := by
  sequence_tactic Tactics.keepers_merged [A282465] [A282465.P4906309640129394374.a, A282465.P5780392656488001113.a] []

end A282465

/-! ## A282465.P10199691745226934797

`A022360(n)+A022110(n)`
-/

namespace A282465.P10199691745226934797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022360 n + A022110 n

end

end A282465.P10199691745226934797

namespace A282465

/-- `A022360(n)+A022110(n)` -/
def P10199691745226934797.Spec : Prop :=
  ∀ n, P10199691745226934797.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10199691745226934797.correct : P10199691745226934797.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P10199691745226934797.a, A282465.P5780392656488001113.a] [A022110, A022110.P154848386883198209.a, A022360, A022360.P3825721097200071590.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P9143258508052303622

`A022361(n)+A022109(n)`
-/

namespace A282465.P9143258508052303622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022361 n + A022109 n

end

end A282465.P9143258508052303622

namespace A282465

/-- `A022361(n)+A022109(n)` -/
def P9143258508052303622.Spec : Prop :=
  ∀ n, P9143258508052303622.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9143258508052303622.correct : P9143258508052303622.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P9143258508052303622.a, A282465.P5780392656488001113.a] [A022109, A022109.P11700321204358946792.a, A022361, A022361.P9439601930716895092.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P16504437412973277146

`A022362(n)+A022108(n)`
-/

namespace A282465.P16504437412973277146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022362 n + A022108 n

end

end A282465.P16504437412973277146

namespace A282465

/-- `A022362(n)+A022108(n)` -/
def P16504437412973277146.Spec : Prop :=
  ∀ n, P16504437412973277146.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16504437412973277146.correct : P16504437412973277146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P16504437412973277146.a, A282465.P5780392656488001113.a] [A022108, A022108.P5371419221732561044.a, A022362, A022362.P11876149498119894087.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P16556370795834070144

`A022363(n)+A022107(n)`
-/

namespace A282465.P16556370795834070144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022363 n + A022107 n

end

end A282465.P16556370795834070144

namespace A282465

/-- `A022363(n)+A022107(n)` -/
def P16556370795834070144.Spec : Prop :=
  ∀ n, P16556370795834070144.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16556370795834070144.correct : P16556370795834070144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P16556370795834070144.a, A282465.P5780392656488001113.a] [A022107, A022107.P10338226301340057203.a, A022363, A022363.P16931110873472012171.a]

end A282465

/-! ## A282465.P15954251916375713508

`A022364(n)+A022106(n)`
-/

namespace A282465.P15954251916375713508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022364 n + A022106 n

end

end A282465.P15954251916375713508

namespace A282465

/-- `A022364(n)+A022106(n)` -/
def P15954251916375713508.Spec : Prop :=
  ∀ n, P15954251916375713508.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15954251916375713508.correct : P15954251916375713508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P15954251916375713508.a, A282465.P5780392656488001113.a] [A022106, A022106.P14518379427665981254.a, A022364, A022364.P14315637697114975476.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P17369389224826958618

`A022365(n)+A022105(n)`
-/

namespace A282465.P17369389224826958618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022365 n + A022105 n

end

end A282465.P17369389224826958618

namespace A282465

/-- `A022365(n)+A022105(n)` -/
def P17369389224826958618.Spec : Prop :=
  ∀ n, P17369389224826958618.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17369389224826958618.correct : P17369389224826958618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P17369389224826958618.a, A282465.P5780392656488001113.a] [A022105, A022105.P6847273964616847296.a, A022365, A022365.P15230630190226812545.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P3552832647538533209

`A022366(n)+A022104(n)`
-/

namespace A282465.P3552832647538533209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022366 n + A022104 n

end

end A282465.P3552832647538533209

namespace A282465

/-- `A022366(n)+A022104(n)` -/
def P3552832647538533209.Spec : Prop :=
  ∀ n, P3552832647538533209.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3552832647538533209.correct : P3552832647538533209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P3552832647538533209.a, A282465.P5780392656488001113.a] [A022104, A022104.P4204111084182463687.a, A022366, A022366.P2612584355768870922.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P18418654987747311189

`A022391(n)+A022359(n)`
-/

namespace A282465.P18418654987747311189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022391 n + A022359 n

end

end A282465.P18418654987747311189

namespace A282465

/-- `A022391(n)+A022359(n)` -/
def P18418654987747311189.Spec : Prop :=
  ∀ n, P18418654987747311189.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18418654987747311189.correct : P18418654987747311189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P18418654987747311189.a, A282465.P5780392656488001113.a] [A022359, A022359.P5387251375738147609.a, A022391, A022391.P1878165112353722524.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P14628208096668329681

`A022392(n)+A022358(n)`
-/

namespace A282465.P14628208096668329681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022392 n + A022358 n

end

end A282465.P14628208096668329681

namespace A282465

/-- `A022392(n)+A022358(n)` -/
def P14628208096668329681.Spec : Prop :=
  ∀ n, P14628208096668329681.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14628208096668329681.correct : P14628208096668329681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P14628208096668329681.a, A282465.P5780392656488001113.a] [A022358, A022358.P10093818309095177812.a, A022392, A022392.P8408287489202402408.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P14206203050558728851

`A022393(n)+A022357(n)`
-/

namespace A282465.P14206203050558728851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022393 n + A022357 n

end

end A282465.P14206203050558728851

namespace A282465

/-- `A022393(n)+A022357(n)` -/
def P14206203050558728851.Spec : Prop :=
  ∀ n, P14206203050558728851.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14206203050558728851.correct : P14206203050558728851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P14206203050558728851.a, A282465.P5780392656488001113.a] [A022357, A022357.P7660014603306002529.a, A022393, A022393.P4373198726378991798.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P6833349497770407795

`A022394(n)+A022356(n)`
-/

namespace A282465.P6833349497770407795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022394 n + A022356 n

end

end A282465.P6833349497770407795

namespace A282465

/-- `A022394(n)+A022356(n)` -/
def P6833349497770407795.Spec : Prop :=
  ∀ n, P6833349497770407795.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6833349497770407795.correct : P6833349497770407795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P6833349497770407795.a, A282465.P5780392656488001113.a] [A022356, A022356.P14674045787055345271.a, A022394, A022394.P9930325443307153468.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P13551999260343961134

`A022395(n)+A022355(n)`
-/

namespace A282465.P13551999260343961134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022395 n + A022355 n

end

end A282465.P13551999260343961134

namespace A282465

/-- `A022395(n)+A022355(n)` -/
def P13551999260343961134.Spec : Prop :=
  ∀ n, P13551999260343961134.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13551999260343961134.correct : P13551999260343961134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P13551999260343961134.a, A282465.P5780392656488001113.a] [A022355, A022355.P14565443088035483899.a, A022395, A022395.P4004029521583966980.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P16681376716236413054

`A022396(n)+A022354(n)`
-/

namespace A282465.P16681376716236413054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022396 n + A022354 n

end

end A282465.P16681376716236413054

namespace A282465

/-- `A022396(n)+A022354(n)` -/
def P16681376716236413054.Spec : Prop :=
  ∀ n, P16681376716236413054.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16681376716236413054.correct : P16681376716236413054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P16681376716236413054.a, A282465.P5780392656488001113.a] [A022354, A022354.P2497390260056676203.a, A022396, A022396.P15090442694711199561.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P4050270155642217020

`A022397(n)+A022353(n)`
-/

namespace A282465.P4050270155642217020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022397 n + A022353 n

end

end A282465.P4050270155642217020

namespace A282465

/-- `A022397(n)+A022353(n)` -/
def P4050270155642217020.Spec : Prop :=
  ∀ n, P4050270155642217020.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4050270155642217020.correct : P4050270155642217020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P4050270155642217020.a, A282465.P5780392656488001113.a] [A022353, A022353.P4384315512974334384.a, A022397, A022397.P4737195324922085684.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-! ## A282465.P13875607300192279906

`A022398(n)+A022352(n)`
-/

namespace A282465.P13875607300192279906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022398 n + A022352 n

end

end A282465.P13875607300192279906

namespace A282465

/-- `A022398(n)+A022352(n)` -/
def P13875607300192279906.Spec : Prop :=
  ∀ n, P13875607300192279906.a n = A282465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13875607300192279906.correct : P13875607300192279906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282465] [A282465.P13875607300192279906.a, A282465.P5780392656488001113.a] [A022352, A022352.P10895253600584194026.a, A022398, A022398.P18208586573942108252.a, A000045, A000045.P11838749114346432762.a]

end A282465

/-!
# A282466: a(n) = n*a(n-1) + n!, with n>0, a(0)=5.

The programs for A282466, the canonical program `A282466.P16704046355038367061` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282466 has offset 0).

The definition of A282466 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*a(n-1)+n!` (program `A282466.P16704046355038367061`, by `A282466.P16704046355038367061.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A282466.P768370664696145371

`(n+5)*n!`
-/

namespace A282466.P768370664696145371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 5) * Nat.factorial n

end

end A282466.P768370664696145371

namespace A282466

/-- `(n+5)*n!` -/
def P768370664696145371.Spec : Prop :=
  ∀ n, (P768370664696145371.a n : ℤ) = A282466 n

end A282466

/-! ## A282466.P16704046355038367061

`n*a(n-1)+n!` with `a(0)=5`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282466

/-- `n*a(n-1)+n!` -/
def P16704046355038367061.Spec : Prop :=
  ∀ n, (P16704046355038367061.a n : ℤ) = A282466 n

theorem P16704046355038367061.correct : P16704046355038367061.Spec := by
  intro n
  simp only [A282466]

end A282466

/-! ## A282466.P10850251753306973065

`record[col(n)*(T(n-1,k-1)+T(n,k-1))]` with `a(0)=5, a(1)=1`
-/

namespace A282466.P10850251753306973065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 1] fun n f1 =>
  SequenceMachineLib.triCol n * (SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triLeft f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A282466.P10850251753306973065

namespace A282466

/-- `record[col(n)*(T(n-1,k-1)+T(n,k-1))]` -/
def P10850251753306973065.Spec : Prop :=
  ∀ n, (P10850251753306973065.a n : ℤ) = A282466 n

end A282466

/-! ## A282466.P15386506544319680011

`∏[gcd(n, ∏[1+n])]*(n+5)`
-/

namespace A282466.P15386506544319680011
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * (n + 5)

end

end A282466.P15386506544319680011

namespace A282466

/-- `∏[gcd(n, ∏[1+n])]*(n+5)` -/
def P15386506544319680011.Spec : Prop :=
  ∀ n, (P15386506544319680011.a n : ℤ) = A282466 n

end A282466

/-! ## A282466.P8345240552328100497

`n!+a(n-1)/tan(acot(n))` with `a(0)=5`
-/

namespace A282466.P8345240552328100497
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [5] fun n a =>
  (Nat.factorial n : ℝ) + a (n - 1) / Real.tan (SequenceMachineLib.acot (n : ℝ))

end

end A282466.P8345240552328100497

namespace A282466

/-- `n!+a(n-1)/tan(acot(n))` -/
def P8345240552328100497.Spec : Prop :=
  ∀ n, P8345240552328100497.a n = (A282466 n : ℝ)

end A282466

/-! ## A282466.P1682920393091857

`n!+a(n-1)/cot(atan(n))` with `a(0)=5`
-/

namespace A282466.P1682920393091857
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [5] fun n a =>
  (Nat.factorial n : ℝ) + a (n - 1) / Real.cot (Real.arctan (n : ℝ))

end

end A282466.P1682920393091857

namespace A282466

/-- `n!+a(n-1)/cot(atan(n))` -/
def P1682920393091857.Spec : Prop :=
  ∀ n, P1682920393091857.a n = (A282466 n : ℝ)

end A282466

/-! ## A282466.P9040622934921839458

`n!+a(n-1)/n^(-1)` with `a(0)=5`
-/

namespace A282466.P9040622934921839458
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  (Nat.factorial n : ℚ) + a (n - 1) / (n : ℚ) ^ (-1 : ℤ)

end

end A282466.P9040622934921839458

namespace A282466

/-- `n!+a(n-1)/n^(-1)` -/
def P9040622934921839458.Spec : Prop :=
  ∀ n, P9040622934921839458.a n = (A282466 n : ℚ)

end A282466

/-! ## A282466.P14472667486406678032

`∏[floor(acot(n)+n)]+n*a(n-1)` with `a(0)=5`
-/

namespace A282466.P14472667486406678032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) * a (n - 1)

end

end A282466.P14472667486406678032

namespace A282466

/-- `∏[floor(acot(n)+n)]+n*a(n-1)` -/
def P14472667486406678032.Spec : Prop :=
  ∀ n, P14472667486406678032.a n = A282466 n

end A282466

/-! ## A282466.P1969450742540813126

`n*(a(n-1)+a(n-1)/(n+4))` with `a(0)=5`
-/

namespace A282466.P1969450742540813126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  (n : ℚ) * (a (n - 1) + a (n - 1) / (n + 4 : ℚ))

end

end A282466.P1969450742540813126

namespace A282466

/-- `n*(a(n-1)+a(n-1)/(n+4))` -/
def P1969450742540813126.Spec : Prop :=
  ∀ n, P1969450742540813126.a n = (A282466 n : ℚ)

end A282466

/-! ## A282466.P16717667548811677309

`(n+5)*A000142(n)`
-/

namespace A282466.P16717667548811677309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 5 : ℤ) * A000142 n

end

end A282466.P16717667548811677309

namespace A282466

/-- `(n+5)*A000142(n)` -/
def P16717667548811677309.Spec : Prop :=
  ∀ n, P16717667548811677309.a n = A282466 n

end A282466

/-!
# A282467: Number of partitions of n which are not the partitions into (one or more) consecutive parts.

The programs for A282467, there is no canonical definition to state claims against.
-/

/-! ## A282467.P1593475227396892581

`A000041(n+1)-A001227(n+1)`
-/

namespace A282467.P1593475227396892581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A001227 (n + 1)

end

end A282467.P1593475227396892581

/-! ## A282467.P3958094890630035453

`A000041(n+1)-∑{d}[n+1, #%2]`
-/

namespace A282467.P3958094890630035453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ((∑ d ∈ Nat.divisors (f1 n), d % 2 : ℕ) : ℤ)

end

end A282467.P3958094890630035453

/-! ## A282467.P10433496053431302616

`A183063(n+1)+A144300(n+1)`
-/

namespace A282467.P10433496053431302616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (n + 1) + A144300 (n + 1)

end

end A282467.P10433496053431302616

/-! ## A282467.P14429732154950744617

`A400210(n+1)+A086738(n+1)`
-/

namespace A282467.P14429732154950744617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400210 (n + 1) + A086738 (n + 1)

end

end A282467.P14429732154950744617

/-! ## A282467.P12049137023286715357

`A195364(n+1)-A099777(n+1)`
-/

namespace A282467.P12049137023286715357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195364 (n + 1) - A099777 (n + 1)

end

end A282467.P12049137023286715357

/-! ## A282467.P6517500274373596503

`A000065(n+1)+1-A001227(n+1)`
-/

namespace A282467.P6517500274373596503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 (n + 1) + (1 - A001227 (n + 1))

end

end A282467.P6517500274373596503

/-! ## A282467.P14066570234169606701

`A195364(n+1)-A000005(2*(n+1))`
-/

namespace A282467.P14066570234169606701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195364 (n + 1) - A000005 (2 * (n + 1))

end

end A282467.P14066570234169606701

/-! ## A282467.P4299658244006939466

`A000041(n+1)-∑{d}[n+1, A000035(#)]`
-/

namespace A282467.P4299658244006939466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ∑ d ∈ Nat.divisors (f1 n), A000035 d

end

end A282467.P4299658244006939466

/-! ## A282467.P11435086853617130001

`A000041(n+1)-A000005(A000265(n+1))`
-/

namespace A282467.P11435086853617130001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A000005 (A000265 (n + 1)).toNat

end

end A282467.P11435086853617130001

/-! ## A282467.P7095111678492042315

`A000041(n+1)-A000005(A336158(n+1))`
-/

namespace A282467.P7095111678492042315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A000005 (A336158 (n + 1)).toNat

end

end A282467.P7095111678492042315

/-! ## A282467.P9556440122543695474

`A000005(n+1)+A000041(n+1)-A099777(n+1)`
-/

namespace A282467.P9556440122543695474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A000041 (n + 1) - A099777 (n + 1))

end

end A282467.P9556440122543695474

/-! ## A282467.P16383234120338290575

`A000041(n+1)+A183063(n+1)-A000005(n+1)`
-/

namespace A282467.P16383234120338290575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A183063 (n + 1) - A000005 (n + 1))

end

end A282467.P16383234120338290575

/-! ## A282467.P14116022455644985427

`A000041(n+1)+A238007(n+1)-A000009(n+1)`
-/

namespace A282467.P14116022455644985427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A238007 (n + 1) - A000009 (n + 1))

end

end A282467.P14116022455644985427

/-! ## A282467.P8224009547632120876

`A000041(n+1)+A238005(n+1)-A003056(n+1)`
-/

namespace A282467.P8224009547632120876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A238005 (n + 1) - A003056 (n + 1))

end

end A282467.P8224009547632120876

/-! ## A282467.P13642034264265635501

`A000041(n+1)-A000005(n+1)/A001511(n+1)`
-/

namespace A282467.P13642034264265635501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (n + 1) : ℚ) - (A000005 (n + 1) : ℚ) / (A001511 (n + 1) : ℚ)

end

end A282467.P13642034264265635501

/-! ## A282467.P18171957924430735235

`A000041(n+1)-A335841(n+1)/A000005(n+1)`
-/

namespace A282467.P18171957924430735235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (n + 1) : ℚ) - (A335841 (n + 1) : ℚ) / (A000005 (n + 1) : ℚ)

end

end A282467.P18171957924430735235

/-! ## A282467.P8116317227571272158

`Δ[A000070(n)]-∑{d}[n+1, #%2]`
-/

namespace A282467.P8116317227571272158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((∑ d ∈ Nat.divisors (f2 n), d % 2 : ℕ) : ℤ)

end

end A282467.P8116317227571272158

/-! ## A282467.P11266100580830955063

`Δ[A000070(n)-A060831(n)]`
-/

namespace A282467.P11266100580830955063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n - A060831 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A282467.P11266100580830955063

/-! ## A282467.P13852318766520694155

`Δ[A000070(n)]-A001227(n+1)`
-/

namespace A282467.P13852318766520694155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001227 (n + 1)

end

end A282467.P13852318766520694155

/-! ## A282467.P8948556506818664872

`A000070(n+1)-(A001227(n+1)+A000070(n))`
-/

namespace A282467.P8948556506818664872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 (n + 1) - (A001227 (n + 1) + A000070 n)

end

end A282467.P8948556506818664872

/-!
# A282470: Q-toothpick sequence with Q-toothpicks of radius 1 and 2 (see Comments for precise definition).

The programs for A282470, there is no canonical definition to state claims against.
-/

/-! ## A282470.P1944789706207521017

`∑[A282471(n)]`
-/

namespace A282470.P1944789706207521017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282471 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282470.P1944789706207521017

/-! ## A282470.P18021839548996933995

`∑[gcd(2, n)*A187211(n)]`
-/

namespace A282470.P18021839548996933995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A187211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282470.P18021839548996933995

/-! ## A282470.P15808943435235944903

`∑[A040001(n)*A187211(n)]`
-/

namespace A282470.P15808943435235944903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n * A187211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282470.P15808943435235944903

/-! ## A282470.P12102303158393151039

`∑[A134451(n)*A187211(n)]`
-/

namespace A282470.P12102303158393151039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134451 n * A187211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282470.P12102303158393151039

/-! ## A282470.P16089985230528806780

`∑[Δ[A007494(n)]*A187211(n)]`
-/

namespace A282470.P16089985230528806780
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A187211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282470.P16089985230528806780

/-! ## A282470.P17803797556051047850

`∑[A000034(n+1)*A187211(n)]`
-/

namespace A282470.P17803797556051047850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) * A187211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282470.P17803797556051047850

/-! ## A282470.P8058015019050900338

`∑[2/A000034(n)*A187211(n)]`
-/

namespace A282470.P8058015019050900338
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A187211 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282470.P8058015019050900338

/-! ## A282470.P11835744047037205354

`∑[A000005(∑[(-1)^n]+1)*A187211(n)-1]+n+1`
-/

namespace A282470.P11835744047037205354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∑ j ∈ Finset.range (n + 1), f2 j + 1).toNat * A187211 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A282470.P11835744047037205354

/-! ## A282470.P15954955336487332143

`∑[A014963(2*A020639(n+2))*A187211(n)]`
-/

namespace A282470.P15954955336487332143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (2 * A020639 (n + 2)).toNat * A187211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A282470.P15954955336487332143

/-!
# A282471: First differences of A282470.

The programs for A282471, there is no canonical definition to state claims against.
-/

/-! ## A282471.P16070715097108079965

`gcd(2, n)*A187211(n)`
-/

namespace A282471.P16070715097108079965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A187211 n

end

end A282471.P16070715097108079965

/-! ## A282471.P2246011564274780375

`A040001(n)*A187211(n)`
-/

namespace A282471.P2246011564274780375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n * A187211 n

end

end A282471.P2246011564274780375

/-! ## A282471.P8352994503115085285

`A134451(n)*A187211(n)`
-/

namespace A282471.P8352994503115085285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134451 n * A187211 n

end

end A282471.P8352994503115085285

/-! ## A282471.P3582593904233681006

`log2(A040003(n))*A187211(n)`
-/

namespace A282471.P3582593904233681006
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A040003 n : ℝ) * (A187211 n : ℝ)

end

end A282471.P3582593904233681006

/-! ## A282471.P15562150201262916041

`dr(A280193(n))*A187211(n)`
-/

namespace A282471.P15562150201262916041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (A280193 n) : ℤ) * A187211 n

end

end A282471.P15562150201262916041

/-! ## A282471.P5256324603236330496

`Δ[A007494(n)]*A187211(n)`
-/

namespace A282471.P5256324603236330496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A187211 n

end

end A282471.P5256324603236330496

/-! ## A282471.P9800128675189296440

`A000034(n+1)*A187211(n)`
-/

namespace A282471.P9800128675189296440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) * A187211 n

end

end A282471.P9800128675189296440

/-! ## A282471.P9206479463420161262

`2/A000034(n)*A187211(n)`
-/

namespace A282471.P9206479463420161262
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A187211 n : ℚ)

end

end A282471.P9206479463420161262

/-! ## A282471.P11826382308776028022

`A000005((-1)^n+2)*A187211(n)`
-/

namespace A282471.P11826382308776028022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((-1) ^ n + 2).toNat * A187211 n

end

end A282471.P11826382308776028022

/-! ## A282471.P15342662355680176697

`A000045(∑{d}[n, round(1/#)]+1)*A187211(n)`
-/

namespace A282471.P15342662355680176697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.roundAway (1 / (d : ℚ)) + 1).toNat * A187211 n

end

end A282471.P15342662355680176697

/-!
# A282472: Numbers k where records occur for d(k^2)/d(k), where d(k) is A000005(k).

The programs for A282472, there is no canonical definition to state claims against.
-/

/-! ## A282472.P11154325075292756807

`eq[1, A371091(n)]`
-/

namespace A282472.P11154325075292756807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371091 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A282472.P11154325075292756807

/-! ## A282472.P9694490947973107511

`∩[A168264(n+1), A178864(n+1)]`
-/

namespace A282472.P9694490947973107511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A282472.P9694490947973107511

/-! ## A282472.P1533347899182738614

`filter[A168264(n+1), A260397(#)]`
-/

namespace A282472.P1533347899182738614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A260397 (f1 j).toNat = 1) n)

end

end A282472.P1533347899182738614

/-! ## A282472.P18352872964852454385

`filter[A168264(n+1), A307430(#)]`
-/

namespace A282472.P18352872964852454385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A307430 (f1 j).toNat = 1) n)

end

end A282472.P18352872964852454385

/-!
# A282473: Multiples of 9 which cannot be expressed as the difference between a natural number k and its digit sum s(k).

The programs for A282473, the canonical program `A282473.P17884941203573586449` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282473 has offset 1).

The definition of A282473 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282473.P17884941203573586449

`9*A065438(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A282473

/-- `9*A065438(n+1)` -/
def P17884941203573586449.Spec : Prop :=
  ∀ n, P17884941203573586449.a n = A282473 (n + 1)

theorem P17884941203573586449.correct : P17884941203573586449.Spec := by
  intro n
  simp only [A282473, Nat.add_sub_cancel]

end A282473

/-! ## A282473.P12774401157756841673

`9*comp[A065039(n)]`
-/

namespace A282473.P12774401157756841673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065039 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A282473.P12774401157756841673

namespace A282473

/-- `9*comp[A065039(n)]` -/
def P12774401157756841673.Spec : Prop :=
  ∀ n, (P12774401157756841673.a n : ℤ) = A282473 (n + 1)

end A282473

/-! ## A282473.P9605689256041423229

`A008591(A065438(1+n))`
-/

namespace A282473.P9605689256041423229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 (A065438 (1 + n)).toNat

end

end A282473.P9605689256041423229

namespace A282473

/-- `A008591(A065438(1+n))` -/
def P9605689256041423229.Spec : Prop :=
  ∀ n, P9605689256041423229.a n = A282473 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9605689256041423229.correct : P9605689256041423229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282473] [A282473.P9605689256041423229.a, A282473.P17884941203573586449.a] [A008591, A008591.P8937864482545511630.a, A065438, A065438.P11183615738954749796.f1, A065438.P11183615738954749796.a]

end A282473

/-! ## A282473.P16247291462190043016

`9*comp[A054899(3*n)]`
-/

namespace A282473.P16247291462190043016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054899 (3 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A282473.P16247291462190043016

namespace A282473

/-- `9*comp[A054899(3*n)]` -/
def P16247291462190043016.Spec : Prop :=
  ∀ n, (P16247291462190043016.a n : ℤ) = A282473 (n + 1)

end A282473

/-! ## A282473.P5907002296272419685

`9*eq[11*floor(n/10)-n, gcd(11, n)]`
-/

namespace A282473.P5907002296272419685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * ⌊(n : ℚ) / 10⌋ - (n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 11 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A282473.P5907002296272419685

namespace A282473

/-- `9*eq[11*floor(n/10)-n, gcd(11, n)]` -/
def P5907002296272419685.Spec : Prop :=
  ∀ n, (P5907002296272419685.a n : ℤ) = A282473 (n + 1)

end A282473

/-!
# A282475: Number of n X 2 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly two elements.

The programs for A282475, there is no canonical definition to state claims against.
-/

/-! ## A282475.P14693112262631519859

`A282481(∑[n+1]+2)`
-/

namespace A282475.P14693112262631519859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282481 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A282475.P14693112262631519859

/-! ## A282475.P3911244522145879630

`A237524(A322198(n+1))`
-/

namespace A282475.P3911244522145879630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237524 (A322198 (n + 1)).toNat

end

end A282475.P3911244522145879630

/-!
# A282476: Number of nX3 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly two elements.

The programs for A282476, there is no canonical definition to state claims against.
-/

/-! ## A282476.P6204505785914297914

`A282481(∑[n+2]+4)`
-/

namespace A282476.P6204505785914297914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282481 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A282476.P6204505785914297914

/-!
# A282477: Number of n X 4 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly two elements.

The programs for A282477, there is no canonical definition to state claims against.
-/

/-! ## A282477.P14086434531724162331

`A282481(A374004(n+1))`
-/

namespace A282477.P14086434531724162331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282481 (A374004 (n + 1)).toNat

end

end A282477.P14086434531724162331

/-! ## A282477.P14556009282165494095

`A282481(A141214(n+1))`
-/

namespace A282477.P14556009282165494095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282481 (A141214 (n + 1)).toNat

end

end A282477.P14556009282165494095

/-!
# A282478: Number of nX5 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly two elements.

The programs for A282478, there is no canonical definition to state claims against.
-/

/-! ## A282478.P14958293239112024006

`A282481(A374005(n+1))`
-/

namespace A282478.P14958293239112024006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282481 (A374005 (n + 1)).toNat

end

end A282478.P14958293239112024006

/-!
# A282479: Number of nX6 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly two elements.

The programs for A282479, there is no canonical definition to state claims against.
-/

/-! ## A282479.P13702032275626729820

`A282481(A374007(n+1))`
-/

namespace A282479.P13702032275626729820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282481 (A374007 (n + 1)).toNat

end

end A282479.P13702032275626729820

/-!
# A282480: Number of nX7 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly two elements.

The programs for A282480, there is no canonical definition to state claims against.
-/

/-! ## A282480.P10887260219652767656

`A282481(A374008(n+1))`
-/

namespace A282480.P10887260219652767656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282481 (A374008 (n + 1)).toNat

end

end A282480.P10887260219652767656

/-!
# A282481: T(n,k)=Number of nXk 0..1 arrays with no 1 equal to more than three of its king-move neighbors, with the exception of exactly two elements.

The programs for A282481, there is no canonical definition to state claims against.
-/

/-! ## A282481.P11890473464620704720

`A281165(n+1)+A004019(A230398(n+1))`
-/

namespace A282481.P11890473464620704720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281165 (n + 1) + A004019 (A230398 (n + 1)).toNat

end

end A282481.P11890473464620704720

/-!
# A282482: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 478", based on the 5-celled von Neumann neighborhood.

The programs for A282482, there is no canonical definition to state claims against.
-/

/-! ## A282482.P14659678081766103451

`A000042(1+n)-A282915(A028310(n))`
-/

namespace A282482.P14659678081766103451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (1 + n) - A282915 (A028310 n).toNat

end

end A282482.P14659678081766103451

/-! ## A282482.P15121471119003161734

`A282871(n)+A280606(n)-A282915(n)`
-/

namespace A282482.P15121471119003161734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282871 n + A280606 n - A282915 n

end

end A282482.P15121471119003161734

/-! ## A282482.P4389041832234956826

`A283065(n)+A281756(n)-A282915(n)`
-/

namespace A282482.P4389041832234956826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283065 n + A281756 n - A282915 n

end

end A282482.P4389041832234956826

/-! ## A282482.P5336172852608380675

`A282977(n)+A282007(n)-A282915(n)`
-/

namespace A282482.P5336172852608380675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282977 n + A282007 n - A282915 n

end

end A282482.P5336172852608380675

/-! ## A282482.P18148819595936396177

`A283136(n)+A282218(n)-A282915(n)`
-/

namespace A282482.P18148819595936396177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283136 n + A282218 n - A282915 n

end

end A282482.P18148819595936396177

/-! ## A282482.P12960658910193511072

`A282483(n)+A282916(n)-A282915(n)`
-/

namespace A282482.P12960658910193511072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282483 n + (A282916 n - A282915 n)

end

end A282482.P12960658910193511072

/-! ## A282482.P16665352646172015912

`A283009(n)+A282660(n)-A282915(n)`
-/

namespace A282482.P16665352646172015912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283009 n + A282660 n - A282915 n

end

end A282482.P16665352646172015912

/-! ## A282482.P14025210514151285658

`A283084(n)+A282683(n)-A282915(n)`
-/

namespace A282482.P14025210514151285658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283084 n + A282683 n - A282915 n

end

end A282482.P14025210514151285658

/-! ## A282482.P12347819638872312201

`A000042(n+1)-A282915(A000007(n)+n)`
-/

namespace A282482.P12347819638872312201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - A282915 (A000007 n + (n : ℤ)).toNat

end

end A282482.P12347819638872312201

/-! ## A282482.P7766255539796769170

`A000042(n+1)-A282915(n)%A000042(n+1)`
-/

namespace A282482.P7766255539796769170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - Int.tmod (A282915 n) (A000042 (n + 1))

end

end A282482.P7766255539796769170

/-!
# A282483: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 478", based on the 5-celled von Neumann neighborhood.

The programs for A282483, there is no canonical definition to state claims against.
-/

/-! ## A282483.P7850349757940862760

`A000042(1+n)-A282916(A028310(n))`
-/

namespace A282483.P7850349757940862760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (1 + n) - A282916 (A028310 n).toNat

end

end A282483.P7850349757940862760

/-! ## A282483.P12335940391914988195

`A002275(1+n)-A282916(A028310(n))`
-/

namespace A282483.P12335940391914988195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (1 + n) - A282916 (A028310 n).toNat

end

end A282483.P12335940391914988195

/-! ## A282483.P11878675211058400361

`A282871(n)+A280606(n)-A282916(n)`
-/

namespace A282483.P11878675211058400361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282871 n + A280606 n - A282916 n

end

end A282483.P11878675211058400361

/-! ## A282483.P16048146302350743790

`A283065(n)+A281756(n)-A282916(n)`
-/

namespace A282483.P16048146302350743790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283065 n + A281756 n - A282916 n

end

end A282483.P16048146302350743790

/-! ## A282483.P7939303620803451802

`A282977(n)+A282007(n)-A282916(n)`
-/

namespace A282483.P7939303620803451802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282977 n + A282007 n - A282916 n

end

end A282483.P7939303620803451802

/-! ## A282483.P8338314035125380295

`A283136(n)+A282218(n)-A282916(n)`
-/

namespace A282483.P8338314035125380295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283136 n + A282218 n - A282916 n

end

end A282483.P8338314035125380295

/-! ## A282483.P3995486898468641774

`A283010(n)+A282661(n)-A282916(n)`
-/

namespace A282483.P3995486898468641774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283010 n + A282661 n - A282916 n

end

end A282483.P3995486898468641774

/-! ## A282483.P9152457253975988204

`A283083(n)+A282682(n)-A282916(n)`
-/

namespace A282483.P9152457253975988204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283083 n + A282682 n - A282916 n

end

end A282483.P9152457253975988204

/-! ## A282483.P16321287158544605615

`A283084(n)+A282683(n)-A282916(n)`
-/

namespace A282483.P16321287158544605615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283084 n + A282683 n - A282916 n

end

end A282483.P16321287158544605615

/-! ## A282483.P14907023948270031842

`A000042(n+1)-A282916(A000007(n)+n)`
-/

namespace A282483.P14907023948270031842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - A282916 (A000007 n + (n : ℤ)).toNat

end

end A282483.P14907023948270031842

/-!
# A282484: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 478", based on the 5-celled von Neumann neighborhood.

The programs for A282484, the canonical program `A282484.P15613298344139163093` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282484 has offset 0).

The definition of A282484 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282484.P4017699173587191427

`ogf((1+3x+5x^2+12x^3+2x^4-x^5-5x^6+8x^10)/(1-x^2-16x^4+16x^6))`
-/

namespace A282484.P4017699173587191427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5, 12, 2, -1, -5, 0, 0, 0, 8] [1, 0, -1, 0, -16, 0, 16] n

end

end A282484.P4017699173587191427

namespace A282484

/-- `ogf((1+3x+5x^2+12x^3+2x^4-x^5-5x^6+8x^10)/(1-x^2-16x^4+16x^6))` -/
def P4017699173587191427.Spec : Prop :=
  ∀ n, P4017699173587191427.a n = A282484 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4017699173587191427.correct : P4017699173587191427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A282484, Nat.add_sub_cancel, A282484.P4017699173587191427.a, A282484.P15613298344139163093.a, A095121, A095121.P4101196610852856255.a, A282917, A282917.P10322036826987372529.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1, 3, 5, 12, 2, -1, -5, 0, 0, 0, 8] [1, 0, -1, 0, -16, 0, 16] [1] [1, 0, -1, 0, -16, 0, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1, 0, 0, 0, -10, 1, 21, 0, 0, 0, -8] [1, 0, -1, 0, -16, 0, 16] [1] [1, 0, -1, 0, -16, 0, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1, -1, 2] [1, -3, 2] [1, 3, 6, 12, 8] [1, 0, -1, 0, -16, 0, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A282484

/-! ## A282484.P15613298344139163093

`A095121(n)+1-A282917(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A282484

/-- `A095121(n)+1-A282917(n)` -/
def P15613298344139163093.Spec : Prop :=
  ∀ n, P15613298344139163093.a n = A282484 n

theorem P15613298344139163093.correct : P15613298344139163093.Spec := by
  intro n
  simp only [A282484]

end A282484

/-! ## A282484.P16240439805005559952

`∑[2^n]-A282917(A028310(n))`
-/

namespace A282484.P16240439805005559952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A282917 (A028310 n).toNat

end

end A282484.P16240439805005559952

namespace A282484

/-- `∑[2^n]-A282917(A028310(n))` -/
def P16240439805005559952.Spec : Prop :=
  ∀ n, P16240439805005559952.a n = A282484 n

end A282484

/-! ## A282484.P18276988539307465205

`xor(record[A324715(n+1)], A282917(n))`
-/

namespace A282484.P18276988539307465205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324715 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A282917 n)

end

end A282484.P18276988539307465205

namespace A282484

/-- `xor(record[A324715(n+1)], A282917(n))` -/
def P18276988539307465205.Spec : Prop :=
  ∀ n, P18276988539307465205.a n = A282484 n

end A282484

/-! ## A282484.P7720945873345238554

`xor(A077896(A004277(n)), A282917(n))`
-/

namespace A282484.P7720945873345238554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A004277 n).toNat) (A282917 n)

end

end A282484.P7720945873345238554

namespace A282484

/-- `xor(A077896(A004277(n)), A282917(n))` -/
def P7720945873345238554.Spec : Prop :=
  ∀ n, P7720945873345238554.a n = A282484 n

end A282484

/-! ## A282484.P15837942546839093236

`A282485(n)+A282918(n)-A282917(n)`
-/

namespace A282484.P15837942546839093236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282485 n + (A282918 n - A282917 n)

end

end A282484.P15837942546839093236

namespace A282484

/-- `A282485(n)+A282918(n)-A282917(n)` -/
def P15837942546839093236.Spec : Prop :=
  ∀ n, P15837942546839093236.a n = A282484 n

end A282484

/-! ## A282484.P11500444093405533947

`A126646(n)-A282917(n)%A000079(n)`
-/

namespace A282484.P11500444093405533947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A282917 n) (A000079 n)

end

end A282484.P11500444093405533947

namespace A282484

/-- `A126646(n)-A282917(n)%A000079(n)` -/
def P11500444093405533947.Spec : Prop :=
  ∀ n, P11500444093405533947.a n = A282484 n

end A282484

/-! ## A282484.P11855603018769727074

`A127330(A000124(n))-A282917(n)`
-/

namespace A282484.P11855603018769727074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (A000124 n).toNat - A282917 n

end

end A282484.P11855603018769727074

namespace A282484

/-- `A127330(A000124(n))-A282917(n)` -/
def P11855603018769727074.Spec : Prop :=
  ∀ n, P11855603018769727074.a n = A282484 n

end A282484

/-!
# A282485: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 478", based on the 5-celled von Neumann neighborhood.

The programs for A282485, the canonical program `A282485.P9118727132391613452` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282485 has offset 0).

The definition of A282485 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A282485.P9118727132391613452

`ogf((1+3x-x^2+3x^3-10x^4-32x^5+88x^6+128x^10)/(1-4x^2-x^4+4x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A282485

/-- `ogf((1+3x-x^2+3x^3-10x^4-32x^5+88x^6+128x^10)/(1-4x^2-x^4+4x^6))` -/
def P9118727132391613452.Spec : Prop :=
  ∀ n, P9118727132391613452.a n = A282485 n

theorem P9118727132391613452.correct : P9118727132391613452.Spec := by
  intro n
  simp only [A282485]

end A282485

/-! ## A282485.P18239750455853424128

`A126646(n)-A282918(A028310(n))`
-/

namespace A282485.P18239750455853424128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - A282918 (A028310 n).toNat

end

end A282485.P18239750455853424128

namespace A282485

/-- `A126646(n)-A282918(A028310(n))` -/
def P18239750455853424128.Spec : Prop :=
  ∀ n, P18239750455853424128.a n = A282485 n

end A282485

/-! ## A282485.P12316112090153104961

`xor(A077896(A004277(n)), A282918(n))`
-/

namespace A282485.P12316112090153104961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A004277 n).toNat) (A282918 n)

end

end A282485.P12316112090153104961

namespace A282485

/-- `xor(A077896(A004277(n)), A282918(n))` -/
def P12316112090153104961.Spec : Prop :=
  ∀ n, P12316112090153104961.a n = A282485 n

end A282485

/-! ## A282485.P2087424740294064318

`∑[A000079(n)]-A282918(A028310(n))`
-/

namespace A282485.P2087424740294064318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A282918 (A028310 n).toNat

end

end A282485.P2087424740294064318

namespace A282485

/-- `∑[A000079(n)]-A282918(A028310(n))` -/
def P2087424740294064318.Spec : Prop :=
  ∀ n, P2087424740294064318.a n = A282485 n

end A282485

/-! ## A282485.P17357758177784818593

`A282484(n)+A282917(n)-A282918(n)`
-/

namespace A282485.P17357758177784818593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282484 n + (A282917 n - A282918 n)

end

end A282485.P17357758177784818593

namespace A282485

/-- `A282484(n)+A282917(n)-A282918(n)` -/
def P17357758177784818593.Spec : Prop :=
  ∀ n, P17357758177784818593.a n = A282485 n

end A282485

/-! ## A282485.P17784336677424319177

`xor(A282918(n)%A126646(n), A126646(n))`
-/

namespace A282485.P17784336677424319177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A282918 n) (A126646 n)) (A126646 n)

end

end A282485.P17784336677424319177

namespace A282485

/-- `xor(A282918(n)%A126646(n), A126646(n))` -/
def P17784336677424319177.Spec : Prop :=
  ∀ n, P17784336677424319177.a n = A282485 n

end A282485

/-!
# A282486: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 481", based on the 5-celled von Neumann neighborhood.

The programs for A282486, there is no canonical definition to state claims against.
-/

/-! ## A282486.P12957780493496085937

`A007088(A282488(n))`
-/

namespace A282486.P12957780493496085937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A282488 n).toNat

end

end A282486.P12957780493496085937

/-! ## A282486.P12137895697648027913

`A185544(2*A282488(n))`
-/

namespace A282486.P12137895697648027913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A282488 n).toNat

end

end A282486.P12137895697648027913

/-!
# A282487: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 481", based on the 5-celled von Neumann neighborhood.

The programs for A282487, there is no canonical definition to state claims against.
-/

/-! ## A282487.P15514749583082146368

`A007088(A282489(n))`
-/

namespace A282487.P15514749583082146368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A282489 n).toNat

end

end A282487.P15514749583082146368

/-! ## A282487.P10595071901456566805

`A185544(2*A282489(n))`
-/

namespace A282487.P10595071901456566805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A282489 n).toNat

end

end A282487.P10595071901456566805

/-!
# A282490: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 483", based on the 5-celled von Neumann neighborhood.

The programs for A282490, there is no canonical definition to state claims against.
-/

/-! ## A282490.P1054991990682143654

`A007088(A282492(n))`
-/

namespace A282490.P1054991990682143654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A282492 n).toNat

end

end A282490.P1054991990682143654

/-! ## A282490.P12614798015895315539

`A185544(2*A282492(n))`
-/

namespace A282490.P12614798015895315539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A282492 n).toNat

end

end A282490.P12614798015895315539

/-!
# A282491: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 483", based on the 5-celled von Neumann neighborhood.

The programs for A282491, there is no canonical definition to state claims against.
-/

/-! ## A282491.P1431065120559932103

`A007088(A282493(n))`
-/

namespace A282491.P1431065120559932103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A282493 n).toNat

end

end A282491.P1431065120559932103

/-! ## A282491.P11638353982662209723

`A185544(2*A282493(n))`
-/

namespace A282491.P11638353982662209723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A282493 n).toNat

end

end A282491.P11638353982662209723

/-!
# A282496: 'Somos expansion' of Pi: Pi=a(0)*sqrt(a(1)*sqrt(a(2)*sqrt(a(3)*sqrt(...)))). a(n)=floor(x(n)), x(n)=x(n-1)^2/a(n-1)^2, x(0)=Pi.

The programs for A282496, there is no canonical definition to state claims against.
-/

/-! ## A282496.P10677920640511342070

`A124010(or(A002324(n+1), A225511(n+1)))`
-/

namespace A282496.P10677920640511342070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (Int.lor (A002324 (n + 1)) (A225511 (n + 1))).toNat

end

end A282496.P10677920640511342070

/-! ## A282496.P18247662589182949413

`Δ[lt[A114579(n+1), A114578(2*(n+1))]]`
-/

namespace A282496.P18247662589182949413
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114579 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114578 (2 * (n + 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A282496.P18247662589182949413

/-! ## A282496.P333343311767852131

`A328194(A301722(n)*A384073(n+4))`
-/

namespace A282496.P333343311767852131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328194 (A301722 n * A384073 (n + 4)).toNat

end

end A282496.P333343311767852131

/-! ## A282496.P9029454589450515542

`A109004(p?[A213922(n+1)]²)`
-/

namespace A282496.P9029454589450515542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109004 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2).toNat

end

end A282496.P9029454589450515542

/-! ## A282496.P3916137896993200376

`A375708(A209723(n+5)-A350951(2*n+5))`
-/

namespace A282496.P3916137896993200376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375708 (A209723 (n + 5) - A350951 (2 * n + 5)).toNat

end

end A282496.P3916137896993200376

/-!
# A282497: 'Somos expansion' of e: e=a(0)*sqrt(a(1)*sqrt(a(2)*sqrt(a(3)*sqrt(...)))). a(n)=floor(x(n)), x(n)=x(n-1)^2/a(n-1)^2, x(0)=e.

The programs for A282497, there is no canonical definition to state claims against.
-/

/-! ## A282497.P7134584780405516160

`A110569(lcm(5, A123655(n+1)))`
-/

namespace A282497.P7134584780405516160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110569 (Int.lcm 5 (A123655 (n + 1)))

end

end A282497.P7134584780405516160

/-! ## A282497.P4524889364659160057

`A206437(A241945(n+1)+A055998(n))`
-/

namespace A282497.P4524889364659160057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206437 (A241945 (n + 1) + A055998 n).toNat

end

end A282497.P4524889364659160057

/-! ## A282497.P16154461989456119684

`A066099(A035513(n+1)*A070023(3*n+2))`
-/

namespace A282497.P16154461989456119684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A035513 (n + 1) * A070023 (3 * n + 2)).toNat

end

end A282497.P16154461989456119684

/-! ## A282497.P4021827781711503192

`A030368(C(A030355(2*n+3), A030348(n+1)))`
-/

namespace A282497.P4021827781711503192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030368 (Nat.choose (A030355 (2 * n + 3)).toNat (A030348 (n + 1)).toNat)

end

end A282497.P4021827781711503192

/-! ## A282497.P7808328963103568539

`a(A138107(A077168(n-1)))` with `a(0)=2, a(1)=1, a(2)=3`
-/

namespace A282497.P7808328963103568539
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 3] fun n a =>
  a (A138107 (A077168 (n - 1)).toNat).toNat

end

end A282497.P7808328963103568539

/-!
# A282498: a(n) = nearest integer to Pi*prime(n).

The programs for A282498, the canonical program `A282498.P13881064398935451950` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A282498 has offset 1).

The definition of A282498 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A282498.P13881064398935451950

`round(π*A000040(n+1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A282498

/-- `round(π*A000040(n+1))` -/
def P13881064398935451950.Spec : Prop :=
  ∀ n, P13881064398935451950.a n = A282498 (n + 1)

theorem P13881064398935451950.correct : P13881064398935451950.Spec := by
  intro n
  simp only [A282498, Nat.add_sub_cancel]

end A282498

/-! ## A282498.P12638256341758935282

`round(π*p?[abs(xor(n, -2))])`
-/

namespace A282498.P12638256341758935282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.pi * (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A282498.P12638256341758935282

namespace A282498

/-- `round(π*p?[abs(xor(n, -2))])` -/
def P12638256341758935282.Spec : Prop :=
  ∀ n, P12638256341758935282.a n = A282498 (n + 1)

end A282498

/-! ## A282498.P453307391802873566

`round(π*p?[xor(1, n)+1])`
-/

namespace A282498.P453307391802873566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.pi * (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℝ))

end

end A282498.P453307391802873566

namespace A282498

/-- `round(π*p?[xor(1, n)+1])` -/
def P453307391802873566.Spec : Prop :=
  ∀ n, P453307391802873566.a n = A282498 (n + 1)

end A282498

/-! ## A282498.P4057493589315580723

`round(π*p?[ceil(2/acot(n))])`
-/

namespace A282498.P4057493589315580723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.pi * (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A282498.P4057493589315580723

namespace A282498

/-- `round(π*p?[ceil(2/acot(n))])` -/
def P4057493589315580723.Spec : Prop :=
  ∀ n, P4057493589315580723.a n = A282498 (n + 1)

end A282498

/-! ## A282498.P18156058145093231081

`round(π*p?[n-(-1)^n])`
-/

namespace A282498.P18156058145093231081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.pi * (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A282498.P18156058145093231081

namespace A282498

/-- `round(π*p?[n-(-1)^n])` -/
def P18156058145093231081.Spec : Prop :=
  ∀ n, P18156058145093231081.a n = A282498 (n + 1)

end A282498

/-! ## A282498.P15947446880312239342

`round(4*p?[round(8*n/7)]*atan(1))`
-/

namespace A282498.P15947446880312239342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ) * Real.arctan (1 : ℝ))

end

end A282498.P15947446880312239342

namespace A282498

/-- `round(4*p?[round(8*n/7)]*atan(1))` -/
def P15947446880312239342.Spec : Prop :=
  ∀ n, P15947446880312239342.a n = A282498 (n + 1)

end A282498

/-! ## A282498.P3530554949086271298

`round(4*p?[round(8*n/7)]*acot(1))`
-/

namespace A282498.P3530554949086271298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ) * SequenceMachineLib.acot (1 : ℝ))

end

end A282498.P3530554949086271298

namespace A282498

/-- `round(4*p?[round(8*n/7)]*acot(1))` -/
def P3530554949086271298.Spec : Prop :=
  ∀ n, P3530554949086271298.a n = A282498 (n + 1)

end A282498

/-! ## A282498.P13592638354517918240

`record[round(π*A006530(n+2))]`
-/

namespace A282498.P13592638354517918240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.pi * (A006530 (n + 2) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A282498.P13592638354517918240

namespace A282498

/-- `record[round(π*A006530(n+2))]` -/
def P13592638354517918240.Spec : Prop :=
  ∀ n, P13592638354517918240.a n = A282498 (n + 1)

end A282498

/-! ## A282498.P1742733306440789923

`record[round(π*A020639(n+2))]`
-/

namespace A282498.P1742733306440789923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.pi * (A020639 (n + 2) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A282498.P1742733306440789923

namespace A282498

/-- `record[round(π*A020639(n+2))]` -/
def P1742733306440789923.Spec : Prop :=
  ∀ n, P1742733306440789923.a n = A282498 (n + 1)

end A282498

/-! ## A282498.P11811183932111480042

`A022853(A000040(n+1))`
-/

namespace A282498.P11811183932111480042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022853 (A000040 (n + 1)).toNat

end

end A282498.P11811183932111480042

namespace A282498

/-- `A022853(A000040(n+1))` -/
def P11811183932111480042.Spec : Prop :=
  ∀ n, P11811183932111480042.a n = A282498 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11811183932111480042.correct : P11811183932111480042.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A282498] [A282498.P11811183932111480042.a, A282498.P13881064398935451950.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A022853, A022853.P734346419560010823.a]

end A282498

