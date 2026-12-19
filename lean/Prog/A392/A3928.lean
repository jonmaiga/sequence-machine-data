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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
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
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A392801: Integers k such that the sum of the first k squarefree numbers is a square.

The programs for A392801, there is no canonical definition to state claims against.
-/

/-! ## A392801.P6177521388350036186

`eq[2, A007913(A173143(n+1))+1]+1`
-/

namespace A392801.P6177521388350036186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A173143 (n + 1)).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A392801.P6177521388350036186

/-!
# A392804: Number of partitions of n into parts of n+1 kinds.

The programs for A392804, there is no canonical definition to state claims against.
-/

/-! ## A392804.P5926644297185943038

`(1+n)*A109085(n)`
-/

namespace A392804.P5926644297185943038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A109085 n

end

end A392804.P5926644297185943038

/-! ## A392804.P14810763682655171858

`A060850((n+1)²+n²)`
-/

namespace A392804.P14810763682655171858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060850 ((n + 1) ^ 2 + n ^ 2)

end

end A392804.P14810763682655171858

/-! ## A392804.P3983200620304301234

`A144064(A056220(n+1))`
-/

namespace A392804.P3983200620304301234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144064 (A056220 (n + 1)).toNat

end

end A392804.P3983200620304301234

/-!
# A392805: a(n) = (-1)^n*A387347(n,n).

The programs for A392805, there is no canonical definition to state claims against.
-/

/-! ## A392805.P1429983646427447850

`round(sqrt(A195962(a(n-1)²)*n))²` with `a(0)=1`
-/

namespace A392805.P1429983646427447850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (A195962 (a (n - 1) ^ 2).toNat * (n : ℤ) : ℝ)) ^ 2

end

end A392805.P1429983646427447850

/-! ## A392805.P12184231796086589724

`A257503(lcm((n+1)/∏{p}[n+1, #], a(n-1)))²` with `a(0)=1, a(1)=1`
-/

namespace A392805.P12184231796086589724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A257503 (Int.lcm (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))) (a (n - 1))) ^ 2

end

end A392805.P12184231796086589724

/-!
# A392807: Number of plane partitions of n with 3 parts.

The programs for A392807, the canonical program `A392807.P3043267967174591191` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392807 has offset 3).

The definition of A392807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392807.P3043267967174591191

`∑[a(n-2)+4]-(a(n-1)+a(n-2))` with `a(0)=3, a(1)=3`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392807

/-- `∑[a(n-2)+4]-(a(n-1)+a(n-2))` -/
def P3043267967174591191.Spec : Prop :=
  ∀ n, P3043267967174591191.a n = A392807 (n + 3)

theorem P3043267967174591191.correct : P3043267967174591191.Spec := by
  intro n
  simp only [A392807, Nat.add_sub_cancel]

end A392807

/-! ## A392807.P11913069476765595388

`A128012(n)+∑[A008615(n)]`
-/

namespace A392807.P11913069476765595388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128012 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392807.P11913069476765595388

namespace A392807

/-- `A128012(n)+∑[A008615(n)]` -/
def P11913069476765595388.Spec : Prop :=
  ∀ n, P11913069476765595388.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P1576412506127103298

`A128012(n)+A069905(1+n)`
-/

namespace A392807.P1576412506127103298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128012 n + A069905 (1 + n)

end

end A392807.P1576412506127103298

namespace A392807

/-- `A128012(n)+A069905(1+n)` -/
def P1576412506127103298.Spec : Prop :=
  ∀ n, P1576412506127103298.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P964620410337352397

`A387996(3+n)+A001399(n)`
-/

namespace A392807.P964620410337352397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387996 (3 + n) + A001399 n

end

end A392807.P964620410337352397

namespace A392807

/-- `A387996(3+n)+A001399(n)` -/
def P964620410337352397.Spec : Prop :=
  ∀ n, P964620410337352397.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P8268022860455438754

`4*A001399(n)-A008620(n)`
-/

namespace A392807.P8268022860455438754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A001399 n - A008620 n

end

end A392807.P8268022860455438754

namespace A392807

/-- `4*A001399(n)-A008620(n)` -/
def P8268022860455438754.Spec : Prop :=
  ∀ n, P8268022860455438754.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P10298735026875866307

`A387996(n+3)+∑[A103221(n)]`
-/

namespace A392807.P10298735026875866307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387996 (n + 3) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392807.P10298735026875866307

namespace A392807

/-- `A387996(n+3)+∑[A103221(n)]` -/
def P10298735026875866307.Spec : Prop :=
  ∀ n, P10298735026875866307.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P5636935843556973908

`A387996(n+3)+A128012(n)/3`
-/

namespace A392807.P5636935843556973908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A387996 (n + 3) : ℚ) + (A128012 n : ℚ) / 3

end

end A392807.P5636935843556973908

namespace A392807

/-- `A387996(n+3)+A128012(n)/3` -/
def P5636935843556973908.Spec : Prop :=
  ∀ n, P5636935843556973908.a n = (A392807 (n + 3) : ℚ)

end A392807

/-! ## A392807.P9468151526307492416

`A001399(n)+A128012(n)-A008620(n)`
-/

namespace A392807.P9468151526307492416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n + (A128012 n - A008620 n)

end

end A392807.P9468151526307492416

namespace A392807

/-- `A001399(n)+A128012(n)-A008620(n)` -/
def P9468151526307492416.Spec : Prop :=
  ∀ n, P9468151526307492416.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P11383518857787980883

`A008747(n+1)+A156040(n)+A051274(n)`
-/

namespace A392807.P11383518857787980883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008747 (n + 1) + (A156040 n + A051274 n)

end

end A392807.P11383518857787980883

namespace A392807

/-- `A008747(n+1)+A156040(n)+A051274(n)` -/
def P11383518857787980883.Spec : Prop :=
  ∀ n, P11383518857787980883.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P12698009032155509497

`∑[A133310(n+1)+(-1)^n]`
-/

namespace A392807.P12698009032155509497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133310 (n + 1) + (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392807.P12698009032155509497

namespace A392807

/-- `∑[A133310(n+1)+(-1)^n]` -/
def P12698009032155509497.Spec : Prop :=
  ∀ n, P12698009032155509497.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P2779875029788046430

`A387996(n+3)+A069905(n+3)`
-/

namespace A392807.P2779875029788046430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387996 (n + 3) + A069905 (n + 3)

end

end A392807.P2779875029788046430

namespace A392807

/-- `A387996(n+3)+A069905(n+3)` -/
def P2779875029788046430.Spec : Prop :=
  ∀ n, P2779875029788046430.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P16139028950538686676

`A001399(2*(n+1))-Δ[A103221(n)]`
-/

namespace A392807.P16139028950538686676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (2 * (n + 1)) - (f1 (n + 1) - f1 n)

end

end A392807.P16139028950538686676

namespace A392807

/-- `A001399(2*(n+1))-Δ[A103221(n)]` -/
def P16139028950538686676.Spec : Prop :=
  ∀ n, P16139028950538686676.a n = A392807 (n + 3)

end A392807

/-! ## A392807.P2890583323918517745

`∑[A101675(3*n+4)-A101677(2*(n+2))]`
-/

namespace A392807.P2890583323918517745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101675 (3 * n + 4) - A101677 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392807.P2890583323918517745

namespace A392807

/-- `∑[A101675(3*n+4)-A101677(2*(n+2))]` -/
def P2890583323918517745.Spec : Prop :=
  ∀ n, P2890583323918517745.a n = A392807 (n + 3)

end A392807

/-!
# A392811: Number of transfer systems on the horizontal join lattice [n]*[n].

The programs for A392811, there is no canonical definition to state claims against.
-/

/-! ## A392811.P18221453234311822244

`∑[A014320(A153398(n))]`
-/

namespace A392811.P18221453234311822244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014320 (A153398 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392811.P18221453234311822244

/-!
# A392814: Additive with a(p^e) = p mod e.

The programs for A392814, the canonical program `A392814.P8950680628207234601` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392814 has offset 1).

The definition of A392814 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392814.P8950680628207234601

`∑{p}[n+1, #%val(n+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392814

/-- `∑{p}[n+1, #%val(n+1, #)]` -/
def P8950680628207234601.Spec : Prop :=
  ∀ n, (P8950680628207234601.a n : ℤ) = A392814 (n + 1)

theorem P8950680628207234601.correct : P8950680628207234601.Spec := by
  intro n
  simp only [A392814, Nat.add_sub_cancel]

end A392814

/-! ## A392814.P6757714371152297217

`A243501(A130780(n))%A000189(n+1)`
-/

namespace A392814.P6757714371152297217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A243501 (A130780 n).toNat) (A000189 (n + 1))

end

end A392814.P6757714371152297217

namespace A392814

/-- `A243501(A130780(n))%A000189(n+1)` -/
def P6757714371152297217.Spec : Prop :=
  ∀ n, P6757714371152297217.a n = A392814 (n + 1)

end A392814

/-! ## A392814.P17779697849761626181

`A111076(A057660(3*n+1))%∏{e}[n+1, #]`
-/

namespace A392814.P17779697849761626181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A111076 (A057660 (3 * n + 1)).toNat) ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A392814.P17779697849761626181

namespace A392814

/-- `A111076(A057660(3*n+1))%∏{e}[n+1, #]` -/
def P17779697849761626181.Spec : Prop :=
  ∀ n, P17779697849761626181.a n = A392814 (n + 1)

end A392814

/-! ## A392814.P16636476161928175645

`A171057(A247026(n))%A000688(n+1)`
-/

namespace A392814.P16636476161928175645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A171057 (A247026 n).toNat) (A000688 (n + 1))

end

end A392814.P16636476161928175645

namespace A392814

/-- `A171057(A247026(n))%A000688(n+1)` -/
def P16636476161928175645.Spec : Prop :=
  ∀ n, P16636476161928175645.a n = A392814 (n + 1)

end A392814

/-! ## A392814.P6596189782422278718

`A020639(∑[A000330(n)]+n+1)%∏{e}[1+n, #]`
-/

namespace A392814.P6596189782422278718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020639 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)).toNat) ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ)

end

end A392814.P6596189782422278718

namespace A392814

/-- `A020639(∑[A000330(n)]+n+1)%∏{e}[1+n, #]` -/
def P6596189782422278718.Spec : Prop :=
  ∀ n, P6596189782422278718.a n = A392814 (n + 1)

end A392814

/-!
# A392815: Numbers k for which A392814(k) > 0.

The programs for A392815, the canonical program `A392815.P4427710930653309411` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392815 has offset 1).

The definition of A392815 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2703 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392815.P4427710930653309411

`lt[0, A392814(n+1)]+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A392815

/-- `lt[0, A392814(n+1)]+1` -/
def P4427710930653309411.Spec : Prop :=
  ∀ n, (P4427710930653309411.a n : ℤ) = A392815 (n + 1)

theorem P4427710930653309411.correct : P4427710930653309411.Spec := by
  intro n
  simp only [A392815, Nat.add_sub_cancel]

end A392815

/-! ## A392815.P4364904679216093537

`lt[A007947(n+1), A381588(n+1)]+1`
-/

namespace A392815.P4364904679216093537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381588 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A392815.P4364904679216093537

namespace A392815

/-- `lt[A007947(n+1), A381588(n+1)]+1` -/
def P4364904679216093537.Spec : Prop :=
  ∀ n, (P4364904679216093537.a n : ℤ) = A392815 (n + 1)

end A392815

/-! ## A392815.P2917389348999330069

`lt[12, A250277(A360722(n+1))]+1`
-/

namespace A392815.P2917389348999330069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250277 (A360722 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A392815.P2917389348999330069

namespace A392815

/-- `lt[12, A250277(A360722(n+1))]+1` -/
def P2917389348999330069.Spec : Prop :=
  ∀ n, (P2917389348999330069.a n : ℤ) = A392815 (n + 1)

end A392815

/-! ## A392815.P735608466162695301

`A046790(record[A257126(C(4, n)!%2+2*n)])`
-/

namespace A392815.P735608466162695301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257126 (Nat.factorial (Nat.choose 4 n) % 2 + 2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046790 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A392815.P735608466162695301

namespace A392815

/-- `A046790(record[A257126(C(4, n)!%2+2*n)])` -/
def P735608466162695301.Spec : Prop :=
  ∀ n, P735608466162695301.a n = A392815 (n + 1)

end A392815

/-! ## A392815.P3081035894223795635

`A322109(lt[A250287(n+3), A242861(n)²])`
-/

namespace A392815.P3081035894223795635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250287 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242861 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322109 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A392815.P3081035894223795635

namespace A392815

/-- `A322109(lt[A250287(n+3), A242861(n)²])` -/
def P3081035894223795635.Spec : Prop :=
  ∀ n, P3081035894223795635.a n = A392815 (n + 1)

end A392815

/-!
# A392816: Number of occurrences of n in A392781.

The programs for A392816, there is no canonical definition to state claims against.
-/

/-! ## A392816.P698478744179616404

`∑[A056556(A048777(n))]`
-/

namespace A392816.P698478744179616404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (A048777 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392816.P698478744179616404

/-! ## A392816.P17412004249233810831

`∑[∑[A064515(A001611(n+1))]]`
-/

namespace A392816.P17412004249233810831
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064515 (A001611 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392816.P17412004249233810831

/-! ## A392816.P8512849323713927525

`∑[record[A011971(A384770(n+1))]]`
-/

namespace A392816.P8512849323713927525
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A384770 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392816.P8512849323713927525

/-! ## A392816.P4542208059211911427

`∑[A011972(n)%A400883(n+1)]`
-/

namespace A392816.P4542208059211911427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A011972 n) (A400883 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392816.P4542208059211911427

/-! ## A392816.P3220412534991035138

`∑[record[A106436(n)%A140525(2*n+5)]]`
-/

namespace A392816.P3220412534991035138
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106436 n) (A140525 (2 * n + 5))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392816.P3220412534991035138

/-!
# A392817: Square array A(n,k), n>=0, k>=0, read by antidiagonals downwards, where column k is the expansion of e.g.f. 1/(1 - x*(exp(x) - 1)^k).

The programs for A392817, there is no canonical definition to state claims against.
-/

/-! ## A392817.P17261656237563751316

`A106442(A355609(n))`
-/

namespace A392817.P17261656237563751316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106442 (A355609 n).toNat

end

end A392817.P17261656237563751316

/-! ## A392817.P17832311982988219406

`A300856(A392822(n))`
-/

namespace A392817.P17832311982988219406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300856 (A392822 n).toNat

end

end A392817.P17832311982988219406

/-!
# A392819: Numbers k such that p + e divides k for every prime power p^e in the canonical prime factorization of k.

The programs for A392819, there is no canonical definition to state claims against.
-/

/-! ## A392819.P17437921242126810311

`eq[n+1, A393351(n+1)]+1`
-/

namespace A392819.P17437921242126810311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393351 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A392819.P17437921242126810311

/-! ## A392819.P8121898316678001884

`lt[A393351(n+1), A336063(n+1)]+1`
-/

namespace A392819.P8121898316678001884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336063 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A392819.P8121898316678001884

/-!
# A392820: Expansion of e.g.f. 1/(1 - x*(exp(x) - 1)^2).

The programs for A392820, there is no canonical definition to state claims against.
-/

/-! ## A392820.P15139661690663585325

`A392817(∑[3+n])`
-/

namespace A392820.P15139661690663585325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392817 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A392820.P15139661690663585325

/-!
# A392821: Expansion of e.g.f. 1/(1 - x*(exp(x) - 1)^3).

The programs for A392821, there is no canonical definition to state claims against.
-/

/-! ## A392821.P11257075280449956283

`A392817(C(n+4, 2)+n)`
-/

namespace A392821.P11257075280449956283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392817 (Nat.choose (n + 4) 2 + n)

end

end A392821.P11257075280449956283

/-!
# A392822: Square array A(n,k), n>=0, k>=0, read by antidiagonals downwards, where column k is the expansion of e.g.f. 1/(1 - x*(-log(1-x))^k).

The programs for A392822, there is no canonical definition to state claims against.
-/

/-! ## A392822.P5005431579239050373

`A130685(A355609(n))`
-/

namespace A392822.P5005431579239050373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130685 (A355609 n).toNat

end

end A392822.P5005431579239050373

/-! ## A392822.P11008433708947275943

`A265552(A392817(n))`
-/

namespace A392822.P11008433708947275943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265552 (A392817 n).toNat

end

end A392822.P11008433708947275943

/-! ## A392822.P739535773162833993

`and(A106442(A392817(n)), A355665(n))`
-/

namespace A392822.P739535773162833993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A106442 (A392817 n).toNat) (A355665 n)

end

end A392822.P739535773162833993

/-! ## A392822.P17989091782327310761

`and(A265552(A355609(n)), A355665(n))`
-/

namespace A392822.P17989091782327310761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A265552 (A355609 n).toNat) (A355665 n)

end

end A392822.P17989091782327310761

/-!
# A392823: Expansion of e.g.f. 1/(1 - x*log(1-x)^2).

The programs for A392823, there is no canonical definition to state claims against.
-/

/-! ## A392823.P7719932583806650652

`A392915(n)+A010054(A063727(n))`
-/

namespace A392823.P7719932583806650652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392915 n + A010054 (A063727 n).toNat

end

end A392823.P7719932583806650652

/-! ## A392823.P15175970418842689198

`A392915(n)+A121373(A132835(n))`
-/

namespace A392823.P15175970418842689198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392915 n + A121373 (A132835 n).toNat

end

end A392823.P15175970418842689198

/-! ## A392823.P17212654045281352184

`A392915(n)+A010879(A392935(n))`
-/

namespace A392823.P17212654045281352184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392915 n + A010879 (A392935 n).toNat

end

end A392823.P17212654045281352184

/-! ## A392823.P6174486391789716006

`A392915(n)+A010051(A000984(n+1))`
-/

namespace A392823.P6174486391789716006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392915 n + A010051 (A000984 (n + 1)).toNat

end

end A392823.P6174486391789716006

/-! ## A392823.P17794060386508512188

`A392915(n)-A121373(A098960(n+1))`
-/

namespace A392823.P17794060386508512188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392915 n - A121373 (A098960 (n + 1)).toNat

end

end A392823.P17794060386508512188

/-!
# A392824: Expansion of e.g.f. 1/(1 + x*log(1-x)^3).

The programs for A392824, there is no canonical definition to state claims against.
-/

/-! ## A392824.P12950343580766877233

`A392918(n)+A052344(A157117(n))`
-/

namespace A392824.P12950343580766877233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392918 n + A052344 (A157117 n).toNat

end

end A392824.P12950343580766877233

/-! ## A392824.P2022878025094762947

`A392918(n)+A255738(A002878(n))`
-/

namespace A392824.P2022878025094762947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392918 n + A255738 (A002878 n).toNat

end

end A392824.P2022878025094762947

/-! ## A392824.P6120624326165731186

`A392918(n)+A121373(A221886(n+1))`
-/

namespace A392824.P6120624326165731186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392918 n + A121373 (A221886 (n + 1)).toNat

end

end A392824.P6120624326165731186

/-! ## A392824.P12448022040259289568

`A392918(n)+A216230(A011782(n+3))`
-/

namespace A392824.P12448022040259289568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392918 n + A216230 (A011782 (n + 3)).toNat

end

end A392824.P12448022040259289568

/-! ## A392824.P14411601642705162292

`A392918(n)+A000122(A071397(2*n))`
-/

namespace A392824.P14411601642705162292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392918 n + A000122 (A071397 (2 * n)).toNat

end

end A392824.P14411601642705162292

/-!
# A392825: E.g.f. A(x) satisfies A(x) = 1/(1 - x*(exp(x*A(x)) - 1)^2).

The programs for A392825, there is no canonical definition to state claims against.
-/

/-! ## A392825.P9006400593792931574

`A078898(A392826(n)+A392766(n))`
-/

namespace A392825.P9006400593792931574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A392826 n + A392766 n).toNat

end

end A392825.P9006400593792931574

/-!
# A392827: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + x^2*(exp(x) - 1)^2) ).

The programs for A392827, there is no canonical definition to state claims against.
-/

/-! ## A392827.P12326016237664646250

`A186421(A392767(n))`
-/

namespace A392827.P12326016237664646250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186421 (A392767 n).toNat

end

end A392827.P12326016237664646250

/-! ## A392827.P16283475684539147785

`A004525(2*A392767(n))`
-/

namespace A392827.P16283475684539147785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (2 * A392767 n).toNat

end

end A392827.P16283475684539147785

/-! ## A392827.P14904731576795939282

`A006370(2*A392767(n))`
-/

namespace A392827.P14904731576795939282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (2 * A392767 n).toNat

end

end A392827.P14904731576795939282

/-! ## A392827.P13936168519649517394

`A014682(2*A392767(n))`
-/

namespace A392827.P13936168519649517394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (2 * A392767 n).toNat

end

end A392827.P13936168519649517394

/-!
# A392828: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + x^2*(exp(x) - 1)^3) ).

The programs for A392828, there is no canonical definition to state claims against.
-/

/-! ## A392828.P9798811948978693302

`A052777(n)+A000007(A180664(n))`
-/

namespace A392828.P9798811948978693302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052777 n + A000007 (A180664 n).toNat

end

end A392828.P9798811948978693302

/-! ## A392828.P8747254085648425307

`A240328(A260006(n))+A052777(n)`
-/

namespace A392828.P8747254085648425307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240328 (A260006 n).toNat + A052777 n

end

end A392828.P8747254085648425307

/-! ## A392828.P10840884878431676737

`A052777(n)-A240328(A002387(n))`
-/

namespace A392828.P10840884878431676737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052777 n - A240328 (A002387 n).toNat

end

end A392828.P10840884878431676737

/-! ## A392828.P14434715075494504814

`A052777(n)^A352894(A174470(n))`
-/

namespace A392828.P14434715075494504814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052777 n : ℚ) ^ (A352894 (A174470 n).toNat : ℤ)

end

end A392828.P14434715075494504814

/-! ## A392828.P13670801471608516741

`A052777(n)+A037213(A002805(n+1))`
-/

namespace A392828.P13670801471608516741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052777 n + A037213 (A002805 (n + 1)).toNat

end

end A392828.P13670801471608516741

/-!
# A392829: E.g.f. A(x) satisfies A(x) = 1/(1 - x*log(1-x*A(x))^2).

The programs for A392829, there is no canonical definition to state claims against.
-/

/-! ## A392829.P13997022195588791627

`A392760(n^xor(1, T(n-1,k)))` with `a(0)=1`
-/

namespace A392829.P13997022195588791627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A392760 (SequenceMachineLib.roundAway ((n : ℚ) ^ (Int.xor 1 (SequenceMachineLib.triUp a n) : ℤ))).toNat

end

end A392829.P13997022195588791627

/-! ## A392829.P9270155774156108192

`A392823(n^xor(1, T(n-1,k)))` with `a(0)=1`
-/

namespace A392829.P9270155774156108192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A392823 (SequenceMachineLib.roundAway ((n : ℚ) ^ (Int.xor 1 (SequenceMachineLib.triUp a n) : ℤ))).toNat

end

end A392829.P9270155774156108192

/-!
# A392831: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + x^2*log(1-x)^2) ).

The programs for A392831, there is no canonical definition to state claims against.
-/

/-! ## A392831.P4195014662393328249

`A222254(A392761(n))`
-/

namespace A392831.P4195014662393328249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222254 (A392761 n).toNat

end

end A392831.P4195014662393328249

/-! ## A392831.P13679233463965453804

`A006370(2*A392761(n))`
-/

namespace A392831.P13679233463965453804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (2 * A392761 n).toNat

end

end A392831.P13679233463965453804

/-! ## A392831.P9969869792293470083

`A392761(n^A000700(n))`
-/

namespace A392831.P9969869792293470083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392761 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A000700 n : ℤ))).toNat

end

end A392831.P9969869792293470083

/-!
# A392832: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 - x^2*log(1-x)^3) ).

The programs for A392832, there is no canonical definition to state claims against.
-/

/-! ## A392832.P18017100521955619083

`A154271(A000984(n))+A052765(n)`
-/

namespace A392832.P18017100521955619083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154271 (A000984 n).toNat + A052765 n

end

end A392832.P18017100521955619083

/-! ## A392832.P2309651266378219677

`A052765(n)+A000007(A180664(n))`
-/

namespace A392832.P2309651266378219677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052765 n + A000007 (A180664 n).toNat

end

end A392832.P2309651266378219677

/-! ## A392832.P3334025907743903746

`A052765(n)^A352894(A174470(n))`
-/

namespace A392832.P3334025907743903746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052765 n : ℚ) ^ (A352894 (A174470 n).toNat : ℤ)

end

end A392832.P3334025907743903746

/-! ## A392832.P18249655692339181302

`A052765(n)+A037213(A002805(n+1))`
-/

namespace A392832.P18249655692339181302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052765 n + A037213 (A002805 (n + 1)).toNat

end

end A392832.P18249655692339181302

/-! ## A392832.P6613048971714700963

`A154271(A081411(n+1))+A052765(n)`
-/

namespace A392832.P6613048971714700963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154271 (A081411 (n + 1)).toNat + A052765 n

end

end A392832.P6613048971714700963

/-!
# A392833: Cube of 3, then 33, then 333, increasing the number of threes by one each time.

The programs for A392833, the canonical program `A392833.P16042263981263256168` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392833 has offset 1).

The definition of A392833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392833.P9325085470590352023

`((10^(n+1)-1)/3)^3`
-/

namespace A392833.P9325085470590352023
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((10 ^ (n + 1) : ℤ) - 1 : ℚ) / 3) ^ 3

end

end A392833.P9325085470590352023

namespace A392833

/-- `((10^(n+1)-1)/3)^3` -/
def P9325085470590352023.Spec : Prop :=
  ∀ n, P9325085470590352023.a n = (A392833 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9325085470590352023.correct : P9325085470590352023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392833] [A392833.P9325085470590352023.a, A392833.P16042263981263256168.a] [A002277, A002277.P12879065700277818312.a, A075412, A075412.P250540107073247414.a]

end A392833

/-! ## A392833.P10082932127956209408

`∑[10*a(n-1)]^3` with `a(0)=3`
-/

namespace A392833.P10082932127956209408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A392833.P10082932127956209408

namespace A392833

/-- `∑[10*a(n-1)]^3` -/
def P10082932127956209408.Spec : Prop :=
  ∀ n, (P10082932127956209408.a n : ℤ) = A392833 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10082932127956209408.correct : P10082932127956209408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392833] [A392833.P10082932127956209408.f1, A392833.P10082932127956209408.a, A392833.P16042263981263256168.a] [A002277, A002277.P12879065700277818312.a, A075412, A075412.P250540107073247414.a]

end A392833

/-! ## A392833.P16042263981263256168

`A002277(n+1)*A075412(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A392833

/-- `A002277(n+1)*A075412(n+1)` -/
def P16042263981263256168.Spec : Prop :=
  ∀ n, P16042263981263256168.a n = A392833 (n + 1)

theorem P16042263981263256168.correct : P16042263981263256168.Spec := by
  intro n
  simp only [A392833, Nat.add_sub_cancel]

end A392833

/-! ## A392833.P15273392376196127453

`A002275(n+1)*A178631(n+1)`
-/

namespace A392833.P15273392376196127453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (n + 1) * A178631 (n + 1)

end

end A392833.P15273392376196127453

namespace A392833

/-- `A002275(n+1)*A178631(n+1)` -/
def P15273392376196127453.Spec : Prop :=
  ∀ n, P15273392376196127453.a n = A392833 (n + 1)

end A392833

/-!
# A392834: Time taken to get n people from one side of a bridge to the other where (a) the only flashlight must be carried when crossing; (b) at most three people may cross at the same time; (c) a group crosses at the speed of the slowest member; and (d) the k-th person requires k seconds to cross the bridge.

The programs for A392834, the canonical program `A392834.P6839175613878818088` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392834 has offset 1).

The definition of A392834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392834.P6839175613878818088

`ogf((1+x+2x^3+x^5-2x^6-x^7+x^10-x^11)/(1-x-x^2+x^4+x^5-x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392834

/-- `ogf((1+x+2x^3+x^5-2x^6-x^7+x^10-x^11)/(1-x-x^2+x^4+x^5-x^6))` -/
def P6839175613878818088.Spec : Prop :=
  ∀ n, P6839175613878818088.a n = A392834 (n + 1)

theorem P6839175613878818088.correct : P6839175613878818088.Spec := by
  intro n
  simp only [A392834, Nat.add_sub_cancel]

end A392834

/-! ## A392834.P1491586191789131939

`A070939(A394864(n))+∑[A000523(n+1)]`
-/

namespace A392834.P1491586191789131939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A394864 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392834.P1491586191789131939

namespace A392834

/-- `A070939(A394864(n))+∑[A000523(n+1)]` -/
def P1491586191789131939.Spec : Prop :=
  ∀ n, P1491586191789131939.a n = A392834 (n + 1)

end A392834

/-!
# A392836: Primes that cannot be written as p + r where p is a prime and r is an anagram of p.

The programs for A392836, there is no canonical definition to state claims against.
-/

/-! ## A392836.P7568255709309812050

`A000040(lt[A113308(n+1), A093892(n)])`
-/

namespace A392836.P7568255709309812050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A392836.P7568255709309812050

/-! ## A392836.P13101132213102553069

`A000040(lt[A219107(n), A049345(n)])`
-/

namespace A392836.P13101132213102553069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219107 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A392836.P13101132213102553069

/-! ## A392836.P8562964949712930070

`∩[A098767(n+1), A100546(n)]`
-/

namespace A392836.P8562964949712930070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098767 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100546 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392836.P8562964949712930070

/-!
# A392837: a(n) = 2^(n-1)*(L(4*n + 1) + 9 - 5*n)/5, where L(n) = A000032(n).

The programs for A392837, the canonical program `A392837.P5172730101375875008` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392837 has offset 0).

The definition of A392837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392837.P8957877482118889429

`ogf((1-15x+40x^2-8x^3)/(1-18x+64x^2-72x^3+16x^4))`
-/

namespace A392837.P8957877482118889429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -15, 40, -8] [1, -18, 64, -72, 16] n

end

end A392837.P8957877482118889429

namespace A392837

/-- `ogf((1-15x+40x^2-8x^3)/(1-18x+64x^2-72x^3+16x^4))` -/
def P8957877482118889429.Spec : Prop :=
  ∀ n, P8957877482118889429.a n = A392837 n

/-- Found by the tactic `generating_function`. -/
theorem P8957877482118889429.correct : P8957877482118889429.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392837, Nat.add_sub_cancel, A392837.P8957877482118889429.a, A392837.P5172730101375875008.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A392837

/-! ## A392837.P5172730101375875008

`18*a(n-1)-64*a(n-2)+72*a(n-3)-16*a(n-4)` with `a(0)=1, a(1)=3, a(2)=30, a(3)=412`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392837

/-- `18*a(n-1)-64*a(n-2)+72*a(n-3)-16*a(n-4)` -/
def P5172730101375875008.Spec : Prop :=
  ∀ n, P5172730101375875008.a n = A392837 n

theorem P5172730101375875008.correct : P5172730101375875008.Spec := by
  intro n
  simp only [A392837]

end A392837

/-! ## A392837.P17610599497463531284

`2^(n-1)*(A000032(4*n+1)+9-5*n)/5`
-/

namespace A392837.P17610599497463531284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A000032 (4 * n + 1) + 9 - (5 * n : ℤ) : ℚ) / 5

end

end A392837.P17610599497463531284

namespace A392837

/-- `2^(n-1)*(A000032(4*n+1)+9-5*n)/5` -/
def P17610599497463531284.Spec : Prop :=
  ∀ n, P17610599497463531284.a n = (A392837 n : ℚ)

end A392837

/-!
# A392838: a(n) = (F(4*n + 3) - F(4*n - 1) + 5*n - 1)/5, where F(n) = A000045(n).

The programs for A392838, the canonical program `A392838.P15727283444503708815` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392838 has offset 0).

The definition of A392838 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392838.P8789529329985903629

`ogf((3x-10x^2+2x^3)/(1-9x+16x^2-9x^3+x^4))`
-/

namespace A392838.P8789529329985903629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -10, 2] [1, -9, 16, -9, 1] n

end

end A392838.P8789529329985903629

namespace A392838

/-- `ogf((3x-10x^2+2x^3)/(1-9x+16x^2-9x^3+x^4))` -/
def P8789529329985903629.Spec : Prop :=
  ∀ n, P8789529329985903629.a n = A392838 n

/-- Found by the tactic `generating_function`. -/
theorem P8789529329985903629.correct : P8789529329985903629.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392838, Nat.add_sub_cancel, A392838.P8789529329985903629.a, A392838.P15727283444503708815.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A392838

/-! ## A392838.P15727283444503708815

`9*a(n-1)-16*a(n-2)+9*a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=17, a(3)=107`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392838

/-- `9*a(n-1)-16*a(n-2)+9*a(n-3)-a(n-4)` -/
def P15727283444503708815.Spec : Prop :=
  ∀ n, P15727283444503708815.a n = A392838 n

theorem P15727283444503708815.correct : P15727283444503708815.Spec := by
  intro n
  simp only [A392838]

end A392838

/-! ## A392838.P5252087033210877888

`∑[floor(ϕ²²*a(n-1))]-1+n` with `a(0)=1, a(1)=2`
-/

namespace A392838.P5252087033210877888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ⌊(Real.goldenRatio ^ 2) ^ 2 * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1 + (n : ℤ)

end

end A392838.P5252087033210877888

namespace A392838

/-- `∑[floor(ϕ²²*a(n-1))]-1+n` -/
def P5252087033210877888.Spec : Prop :=
  ∀ n, P5252087033210877888.a n = A392838 n

end A392838

/-! ## A392838.P10686883351401942033

`A081018(n)+n`
-/

namespace A392838.P10686883351401942033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081018 n + (n : ℤ)

end

end A392838.P10686883351401942033

namespace A392838

/-- `A081018(n)+n` -/
def P10686883351401942033.Spec : Prop :=
  ∀ n, P10686883351401942033.a n = A392838 n

end A392838

/-! ## A392838.P17530857025278037381

`A001654(2*n)+n`
-/

namespace A392838.P17530857025278037381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 (2 * n) + (n : ℤ)

end

end A392838.P17530857025278037381

namespace A392838

/-- `A001654(2*n)+n` -/
def P17530857025278037381.Spec : Prop :=
  ∀ n, P17530857025278037381.a n = A392838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17530857025278037381.correct : P17530857025278037381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392838] [A392838.P17530857025278037381.a, A392838.P15727283444503708815.a] [A001654, A001654.P2587154079132953885.a]

end A392838

/-! ## A392838.P1220524200170887982

`A059840(Δ[n²])+n`
-/

namespace A392838.P1220524200170887982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059840 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + (n : ℤ)

end

end A392838.P1220524200170887982

namespace A392838

/-- `A059840(Δ[n²])+n` -/
def P1220524200170887982.Spec : Prop :=
  ∀ n, P1220524200170887982.a n = A392838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1220524200170887982.correct : P1220524200170887982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392838] [A392838.P1220524200170887982.f1, A392838.P1220524200170887982.a, A392838.P15727283444503708815.a] [A059840, A059840.P6850656294531445308.a]

end A392838

/-! ## A392838.P17263199336984630389

`A206351(n+1)-1+n`
-/

namespace A392838.P17263199336984630389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206351 (n + 1) - 1 + (n : ℤ)

end

end A392838.P17263199336984630389

namespace A392838

/-- `A206351(n+1)-1+n` -/
def P17263199336984630389.Spec : Prop :=
  ∀ n, P17263199336984630389.a n = A392838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17263199336984630389.correct : P17263199336984630389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392838] [A392838.P17263199336984630389.a, A392838.P15727283444503708815.a] [A206351, A206351.P17748833291416380630.a]

end A392838

/-! ## A392838.P2572813645981777530

`A260259(2*n)+n+1`
-/

namespace A392838.P2572813645981777530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260259 (2 * n) + (n + 1 : ℤ)

end

end A392838.P2572813645981777530

namespace A392838

/-- `A260259(2*n)+n+1` -/
def P2572813645981777530.Spec : Prop :=
  ∀ n, P2572813645981777530.a n = A392838 n

end A392838

/-! ## A392838.P935311819989188119

`A226205(2*n+1)+n-1`
-/

namespace A392838.P935311819989188119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226205 (2 * n + 1) + ((n : ℤ) - 1)

end

end A392838.P935311819989188119

namespace A392838

/-- `A226205(2*n+1)+n-1` -/
def P935311819989188119.Spec : Prop :=
  ∀ n, P935311819989188119.a n = A392838 n

end A392838

/-! ## A392838.P671805273429369316

`n-1-A121646(2*n+1)`
-/

namespace A392838.P671805273429369316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 - A121646 (2 * n + 1)

end

end A392838.P671805273429369316

namespace A392838

/-- `n-1-A121646(2*n+1)` -/
def P671805273429369316.Spec : Prop :=
  ∀ n, P671805273429369316.a n = A392838 n

end A392838

/-! ## A392838.P1638887653027458807

`A081017(n)/5+n`
-/

namespace A392838.P1638887653027458807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081017 n : ℚ) / 5 + (n : ℚ)

end

end A392838.P1638887653027458807

namespace A392838

/-- `A081017(n)/5+n` -/
def P1638887653027458807.Spec : Prop :=
  ∀ n, P1638887653027458807.a n = (A392838 n : ℚ)

end A392838

/-!
# A392839: a(n) = (F(4*n + 3) - F(4*n - 1) - 5*n + 9)/5, where F(n) = A000045(n).

The programs for A392839, the canonical program `A392839.P14156472917058135261` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392839 has offset 0).

The definition of A392839 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392839.P2740513177491863856

`ogf((2-15x+20x^2-2x^3)/(1-9x+16x^2-9x^3+x^4))`
-/

namespace A392839.P2740513177491863856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -15, 20, -2] [1, -9, 16, -9, 1] n

end

end A392839.P2740513177491863856

namespace A392839

/-- `ogf((2-15x+20x^2-2x^3)/(1-9x+16x^2-9x^3+x^4))` -/
def P2740513177491863856.Spec : Prop :=
  ∀ n, P2740513177491863856.a n = A392839 n

/-- Found by the tactic `generating_function`. -/
theorem P2740513177491863856.correct : P2740513177491863856.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392839, Nat.add_sub_cancel, A392839.P2740513177491863856.a, A392839.P14156472917058135261.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A392839

/-! ## A392839.P14156472917058135261

`9*a(n-1)-16*a(n-2)+9*a(n-3)-a(n-4)` with `a(0)=2, a(1)=3, a(2)=15, a(3)=103`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392839

/-- `9*a(n-1)-16*a(n-2)+9*a(n-3)-a(n-4)` -/
def P14156472917058135261.Spec : Prop :=
  ∀ n, P14156472917058135261.a n = A392839 n

theorem P14156472917058135261.correct : P14156472917058135261.Spec := by
  intro n
  simp only [A392839]

end A392839

/-! ## A392839.P13905116040544565146

`∑[floor(ϕ²²*a(n-1))]-1-n` with `a(0)=3, a(1)=2`
-/

namespace A392839.P13905116040544565146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n f1 =>
  ⌊(Real.goldenRatio ^ 2) ^ 2 * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1 - (n : ℤ)

end

end A392839.P13905116040544565146

namespace A392839

/-- `∑[floor(ϕ²²*a(n-1))]-1-n` -/
def P13905116040544565146.Spec : Prop :=
  ∀ n, P13905116040544565146.a n = A392839 n

end A392839

/-! ## A392839.P2224658087256031889

`A081018(n)+2-n`
-/

namespace A392839.P2224658087256031889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081018 n + (2 - (n : ℤ))

end

end A392839.P2224658087256031889

namespace A392839

/-- `A081018(n)+2-n` -/
def P2224658087256031889.Spec : Prop :=
  ∀ n, P2224658087256031889.a n = A392839 n

end A392839

/-! ## A392839.P1140138072641333959

`∑[A128534(2*n)]+2`
-/

namespace A392839.P1140138072641333959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128534 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A392839.P1140138072641333959

namespace A392839

/-- `∑[A128534(2*n)]+2` -/
def P1140138072641333959.Spec : Prop :=
  ∀ n, P1140138072641333959.a n = A392839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1140138072641333959.correct : P1140138072641333959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392839] [A392839.P1140138072641333959.f1, A392839.P1140138072641333959.a, A392839.P14156472917058135261.a] [A128534, A128534.P16204297167918983794.a]

end A392839

/-! ## A392839.P8099250272100725722

`∑[A172968(n)]-n+1`
-/

namespace A392839.P8099250272100725722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ) + 1

end

end A392839.P8099250272100725722

namespace A392839

/-- `∑[A172968(n)]-n+1` -/
def P8099250272100725722.Spec : Prop :=
  ∀ n, P8099250272100725722.a n = A392839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8099250272100725722.correct : P8099250272100725722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392839] [A392839.P8099250272100725722.f1, A392839.P8099250272100725722.a, A392839.P14156472917058135261.a] [A172968, A172968.P2615953842054391302.a]

end A392839

/-! ## A392839.P12114443462585105838

`A206351(n+1)+1-n`
-/

namespace A392839.P12114443462585105838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206351 (n + 1) + (1 - (n : ℤ))

end

end A392839.P12114443462585105838

namespace A392839

/-- `A206351(n+1)+1-n` -/
def P12114443462585105838.Spec : Prop :=
  ∀ n, P12114443462585105838.a n = A392839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12114443462585105838.correct : P12114443462585105838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392839] [A392839.P12114443462585105838.a, A392839.P14156472917058135261.a] [A206351, A206351.P17748833291416380630.a]

end A392839

/-! ## A392839.P13526055960691958047

`A001654(2*n)+2-n`
-/

namespace A392839.P13526055960691958047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 (2 * n) + (2 - (n : ℤ))

end

end A392839.P13526055960691958047

namespace A392839

/-- `A001654(2*n)+2-n` -/
def P13526055960691958047.Spec : Prop :=
  ∀ n, P13526055960691958047.a n = A392839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13526055960691958047.correct : P13526055960691958047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392839] [A392839.P13526055960691958047.a, A392839.P14156472917058135261.a] [A001654, A001654.P2587154079132953885.a]

end A392839

/-! ## A392839.P6527656634823226025

`∑[A001519(2*n)]+1-n`
-/

namespace A392839.P6527656634823226025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 - (n : ℤ)

end

end A392839.P6527656634823226025

namespace A392839

/-- `∑[A001519(2*n)]+1-n` -/
def P6527656634823226025.Spec : Prop :=
  ∀ n, P6527656634823226025.a n = A392839 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6527656634823226025.correct : P6527656634823226025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392839] [A392839.P6527656634823226025.f1, A392839.P6527656634823226025.a, A392839.P14156472917058135261.a] [A001519, A001519.P3024448327137573148.a]

end A392839

/-! ## A392839.P812608499574852973

`A226205(2*n+1)-(n-1)`
-/

namespace A392839.P812608499574852973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226205 (2 * n + 1) - ((n : ℤ) - 1)

end

end A392839.P812608499574852973

namespace A392839

/-- `A226205(2*n+1)-(n-1)` -/
def P812608499574852973.Spec : Prop :=
  ∀ n, P812608499574852973.a n = A392839 n

end A392839

/-! ## A392839.P9858667587283928924

`(A000032(4*n+1)+9-5*n)/5`
-/

namespace A392839.P9858667587283928924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (4 * n + 1) + 9 - (5 * n : ℤ) : ℚ) / 5

end

end A392839.P9858667587283928924

namespace A392839

/-- `(A000032(4*n+1)+9-5*n)/5` -/
def P9858667587283928924.Spec : Prop :=
  ∀ n, P9858667587283928924.a n = (A392839 n : ℚ)

end A392839

/-!
# A392841: Number of trailing zeros in a type of Zeckendorf expansion based on the Fibonacci numbers of odd index.

The programs for A392841, the canonical program `A392841.P5224296855695962585` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392841 has offset 1).

The definition of A392841 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 609 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392841.P5224296855695962585

`val(A165404(1+n), 2)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A392841

/-- `val(A165404(1+n), 2)` -/
def P5224296855695962585.Spec : Prop :=
  ∀ n, (P5224296855695962585.a n : ℤ) = A392841 (n + 1)

theorem P5224296855695962585.correct : P5224296855695962585.Spec := by
  intro n
  simp only [A392841, Nat.add_sub_cancel]

end A392841

/-! ## A392841.P14333870487727529948

`val(A165406(1+n), 2)`
-/

namespace A392841.P14333870487727529948
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A165406 (1 + n)).toNat 2

end

end A392841.P14333870487727529948

namespace A392841

/-- `val(A165406(1+n), 2)` -/
def P14333870487727529948.Spec : Prop :=
  ∀ n, (P14333870487727529948.a n : ℤ) = A392841 (n + 1)

end A392841

/-! ## A392841.P6297397561236535538

`A007814(A165404(1+n))`
-/

namespace A392841.P6297397561236535538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A165404 (1 + n)).toNat

end

end A392841.P6297397561236535538

namespace A392841

/-- `A007814(A165404(1+n))` -/
def P6297397561236535538.Spec : Prop :=
  ∀ n, P6297397561236535538.a n = A392841 (n + 1)

end A392841

/-! ## A392841.P4550325932108586920

`A029837(A165404(n+1)-A165404(n))`
-/

namespace A392841.P4550325932108586920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A165404 (n + 1) - A165404 n).toNat

end

end A392841.P4550325932108586920

namespace A392841

/-- `A029837(A165404(n+1)-A165404(n))` -/
def P4550325932108586920.Spec : Prop :=
  ∀ n, P4550325932108586920.a n = A392841 (n + 1)

end A392841

/-! ## A392841.P16679822598024183556

`val(A163901(n+1), 4)`
-/

namespace A392841.P16679822598024183556
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A163901 (n + 1)).toNat 4

end

end A392841.P16679822598024183556

namespace A392841

/-- `val(A163901(n+1), 4)` -/
def P16679822598024183556.Spec : Prop :=
  ∀ n, (P16679822598024183556.a n : ℤ) = A392841 (n + 1)

end A392841

/-!
# A392842: Number of trailing zeros in a type of Zeckendorf expansion based on Fibonacci numbers of even index.

The programs for A392842, the canonical program `A392842.P10202073856946613228` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392842 has offset 1).

The definition of A392842 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 377 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392842.P10202073856946613228

`A007814(record[A109168(3*n+2)])`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392842

/-- `A007814(record[A109168(3*n+2)])` -/
def P10202073856946613228.Spec : Prop :=
  ∀ n, P10202073856946613228.a n = A392842 (n + 1)

theorem P10202073856946613228.correct : P10202073856946613228.Spec := by
  intro n
  simp only [A392842, Nat.add_sub_cancel]

end A392842

/-! ## A392842.P7476963516769558117

`val(A391394(2+n), 2)`
-/

namespace A392842.P7476963516769558117
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A391394 (2 + n)).toNat 2

end

end A392842.P7476963516769558117

namespace A392842

/-- `val(A391394(2+n), 2)` -/
def P7476963516769558117.Spec : Prop :=
  ∀ n, (P7476963516769558117.a n : ℤ) = A392842 (n + 1)

end A392842

/-! ## A392842.P10256045217928817516

`A007814(A391394(2+n))`
-/

namespace A392842.P10256045217928817516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A391394 (2 + n)).toNat

end

end A392842.P10256045217928817516

namespace A392842

/-- `A007814(A391394(2+n))` -/
def P10256045217928817516.Spec : Prop :=
  ∀ n, P10256045217928817516.a n = A392842 (n + 1)

end A392842

/-!
# A392843: a(n) is the least divisor d of n such that n is the product of distinct elements of 1..d.

The programs for A392843, there is no canonical definition to state claims against.
-/

/-! ## A392843.P16721446481926325032

`A140271(A353897(n+1)%A114612(2*n+1))`
-/

namespace A392843.P16721446481926325032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140271 (Int.tmod (A353897 (n + 1)) (A114612 (2 * n + 1))).toNat

end

end A392843.P16721446481926325032

/-! ## A392843.P15185540615939838592

`A140271(A353897(n+1))%A329395(2*n+3)`
-/

namespace A392843.P15185540615939838592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A140271 (A353897 (n + 1)).toNat) (A329395 (2 * n + 3))

end

end A392843.P15185540615939838592

/-!
# A392844: Stellated octahemioctahedral numbers.

The programs for A392844, the canonical program `A392844.P4021648935066291138` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392844 has offset 1).

The definition of A392844 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392844.P4021648935066291138

`8*(n+1)^3-12*(n+1)+5`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392844

/-- `8*(n+1)^3-12*(n+1)+5` -/
def P4021648935066291138.Spec : Prop :=
  ∀ n, P4021648935066291138.a n = A392844 (n + 1)

theorem P4021648935066291138.correct : P4021648935066291138.Spec := by
  intro n
  simp only [A392844, Nat.add_sub_cancel]

end A392844

/-! ## A392844.P13131169953522534522

`Δ[n²]*A082112(n)`
-/

namespace A392844.P13131169953522534522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A082112 n

end

end A392844.P13131169953522534522

namespace A392844

/-- `Δ[n²]*A082112(n)` -/
def P13131169953522534522.Spec : Prop :=
  ∀ n, P13131169953522534522.a n = A392844 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13131169953522534522.correct : P13131169953522534522.Spec := by
  intro n
  simp only [A392844, Nat.add_sub_cancel, A392844.P13131169953522534522.f1, A392844.P13131169953522534522.a, A392844.P4021648935066291138.a, A082112, A082112.P18049472820534468049.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392844

/-! ## A392844.P9473912358775440670

`A082112(n)*A317439(n+1)`
-/

namespace A392844.P9473912358775440670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082112 n * A317439 (n + 1)

end

end A392844.P9473912358775440670

namespace A392844

/-- `A082112(n)*A317439(n+1)` -/
def P9473912358775440670.Spec : Prop :=
  ∀ n, P9473912358775440670.a n = A392844 (n + 1)

end A392844

/-! ## A392844.P3826412930772552499

`A090197(2*n)`
-/

namespace A392844.P3826412930772552499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090197 (2 * n)

end

end A392844.P3826412930772552499

namespace A392844

/-- `A090197(2*n)` -/
def P3826412930772552499.Spec : Prop :=
  ∀ n, P3826412930772552499.a n = A392844 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3826412930772552499.correct : P3826412930772552499.Spec := by
  intro n
  simp only [A392844, Nat.add_sub_cancel, A392844.P3826412930772552499.a, A392844.P4021648935066291138.a, A090197, A090197.P16054348597824220922.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392844

/-! ## A392844.P14792909283016955305

`A192845(2*n+1)/4`
-/

namespace A392844.P14792909283016955305
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192845 (2 * n + 1) : ℚ) / 4

end

end A392844.P14792909283016955305

namespace A392844

/-- `A192845(2*n+1)/4` -/
def P14792909283016955305.Spec : Prop :=
  ∀ n, P14792909283016955305.a n = (A392844 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14792909283016955305.correct : P14792909283016955305.Spec := by
  intro n
  simp only [A392844, Nat.add_sub_cancel, A392844.P14792909283016955305.a, A392844.P4021648935066291138.a, A192845, A192845.P10036743651103174878.a, A090197, A090197.P16054348597824220922.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392844

/-! ## A392844.P17152582796530534305

`xor(3, A229013(2*n+1))`
-/

namespace A392844.P17152582796530534305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A229013 (2 * n + 1))

end

end A392844.P17152582796530534305

namespace A392844

/-- `xor(3, A229013(2*n+1))` -/
def P17152582796530534305.Spec : Prop :=
  ∀ n, P17152582796530534305.a n = A392844 (n + 1)

end A392844

/-! ## A392844.P16521697318847740618

`record[A090197(n+1)^(n%2)]`
-/

namespace A392844.P16521697318847740618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090197 (n + 1) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392844.P16521697318847740618

namespace A392844

/-- `record[A090197(n+1)^(n%2)]` -/
def P16521697318847740618.Spec : Prop :=
  ∀ n, P16521697318847740618.a n = A392844 (n + 1)

end A392844

/-! ## A392844.P16367700563752102166

`(2*n+1)*A082111(2*n)`
-/

namespace A392844.P16367700563752102166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A082111 (2 * n)

end

end A392844.P16367700563752102166

namespace A392844

/-- `(2*n+1)*A082111(2*n)` -/
def P16367700563752102166.Spec : Prop :=
  ∀ n, P16367700563752102166.a n = A392844 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16367700563752102166.correct : P16367700563752102166.Spec := by
  intro n
  simp only [A392844, Nat.add_sub_cancel, A392844.P16367700563752102166.a, A392844.P4021648935066291138.a, A082111, A082111.P6693655869700550753.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392844

/-! ## A392844.P4439484145151705522

`A014107(A014107(n+2))/(n+2)`
-/

namespace A392844.P4439484145151705522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014107 (A014107 (n + 2)).toNat : ℚ) / (n + 2 : ℚ)

end

end A392844.P4439484145151705522

namespace A392844

/-- `A014107(A014107(n+2))/(n+2)` -/
def P4439484145151705522.Spec : Prop :=
  ∀ n, P4439484145151705522.a n = (A392844 (n + 1) : ℚ)

end A392844

/-!
# A392845: Numbers k for which the period length of the binary expansion of 1/k is a prime number.

The programs for A392845, there is no canonical definition to state claims against.
-/

/-! ## A392845.P7364390124407415190

`eq[1, A001222(A007733(n+1))]+1`
-/

namespace A392845.P7364390124407415190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007733 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A392845.P7364390124407415190

/-! ## A392845.P12334384806738075565

`lt[A006519(A000041(n)), A089309(n)]`
-/

namespace A392845.P12334384806738075565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A000041 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392845.P12334384806738075565

/-!
# A392848: Number of 4-regular planar graphs with n vertices whose diagonal graphs are exactly 2-vertex connected and 3-edge connected.

The programs for A392848, there is no canonical definition to state claims against.
-/

/-! ## A392848.P8122413137200320748

`A007022(n+10)-A002880(n+10)`
-/

namespace A392848.P8122413137200320748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007022 (n + 10) - A002880 (n + 10)

end

end A392848.P8122413137200320748

/-! ## A392848.P10648847735991969893

`A255350(A370274(n+1))`
-/

namespace A392848.P10648847735991969893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255350 (A370274 (n + 1)).toNat

end

end A392848.P10648847735991969893

/-! ## A392848.P5153186564664919774

`A157135(n)+A004092(A184953(n))`
-/

namespace A392848.P5153186564664919774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157135 n + A004092 (A184953 n).toNat

end

end A392848.P5153186564664919774

/-!
# A392849: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + (exp(x) - 1)^2) ).

The programs for A392849, there is no canonical definition to state claims against.
-/

/-! ## A392849.P13081634503253847771

`A117193(A156303(n)+A094508(n+1))`
-/

namespace A392849.P13081634503253847771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117193 (A156303 n + A094508 (n + 1)).toNat

end

end A392849.P13081634503253847771

/-!
# A392850: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + (exp(x) - 1)^3) ).

The programs for A392850, there is no canonical definition to state claims against.
-/

/-! ## A392850.P6835300421708461189

`A357087(n)+A004526(A052785(n))`
-/

namespace A392850.P6835300421708461189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357087 n + A004526 (A052785 n).toNat

end

end A392850.P6835300421708461189

/-! ## A392850.P2177566852901967256

`A357087(n)+A004526(A052792(n))`
-/

namespace A392850.P2177566852901967256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357087 n + A004526 (A052792 n).toNat

end

end A392850.P2177566852901967256

/-! ## A392850.P17245504474259829098

`A004525(A357087(n)+A357025(n))`
-/

namespace A392850.P17245504474259829098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A357087 n + A357025 n).toNat

end

end A392850.P17245504474259829098

/-!
# A392852: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + log(1-x)^2) ).

The programs for A392852, there is no canonical definition to state claims against.
-/

/-! ## A392852.P13601188771064769738

`A004526(A357092(n)+A357028(n))`
-/

namespace A392852.P13601188771064769738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A357092 n + A357028 n).toNat

end

end A392852.P13601188771064769738

/-! ## A392852.P16386229566513650834

`A006370(A357092(n)+A357028(n))`
-/

namespace A392852.P16386229566513650834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A357092 n + A357028 n).toNat

end

end A392852.P16386229566513650834

/-!
# A392858: a(n) = A028234(A276086(n)), where A276086 is the primorial base exp-function, and A028234 completely removes the smallest prime factor of its argument.

The programs for A392858, the canonical program `A392858.P10695519907855377116` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392858 has offset 0).

The definition of A392858 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392858.P10695519907855377116

`A028234(A276086(n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A392858

/-- `A028234(A276086(n))` -/
def P10695519907855377116.Spec : Prop :=
  ∀ n, P10695519907855377116.a n = A392858 n

theorem P10695519907855377116.correct : P10695519907855377116.Spec := by
  intro n
  simp only [A392858]

end A392858

/-! ## A392858.P8416176756843124378

`A276086(A276093(n))`
-/

namespace A392858.P8416176756843124378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A276093 n).toNat

end

end A392858.P8416176756843124378

namespace A392858

/-- `A276086(A276093(n))` -/
def P8416176756843124378.Spec : Prop :=
  ∀ n, P8416176756843124378.a n = A392858 n

end A392858

/-! ## A392858.P13629270094773868920

`A324895(A276093(n)+1)`
-/

namespace A392858.P13629270094773868920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324895 (A276093 n + 1).toNat

end

end A392858.P13629270094773868920

namespace A392858

/-- `A324895(A276093(n)+1)` -/
def P13629270094773868920.Spec : Prop :=
  ∀ n, P13629270094773868920.a n = A392858 n

end A392858

/-! ## A392858.P1149824127264838016

`A358764(A276093(n)+1)`
-/

namespace A392858.P1149824127264838016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358764 (A276093 n + 1).toNat

end

end A392858.P1149824127264838016

namespace A392858

/-- `A358764(A276093(n)+1)` -/
def P1149824127264838016.Spec : Prop :=
  ∀ n, P1149824127264838016.a n = A392858 n

end A392858

/-! ## A392858.P15082625637020221920

`A276086(n)/A276086(A276094(n))`
-/

namespace A392858.P15082625637020221920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A276086 (A276094 n).toNat : ℚ)

end

end A392858.P15082625637020221920

namespace A392858

/-- `A276086(n)/A276086(A276094(n))` -/
def P15082625637020221920.Spec : Prop :=
  ∀ n, P15082625637020221920.a n = (A392858 n : ℚ)

end A392858

/-! ## A392858.P16451246747396794482

`A328475(lcm(2, A276093(n)))`
-/

namespace A392858.P16451246747396794482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328475 (Int.lcm 2 (A276093 n))

end

end A392858.P16451246747396794482

namespace A392858

/-- `A328475(lcm(2, A276093(n)))` -/
def P16451246747396794482.Spec : Prop :=
  ∀ n, P16451246747396794482.a n = A392858 n

end A392858

/-!
# A392860: a(n) = 1 + Sum_{i=1..n} (p_i - 2)*(p_i#/p_i), where p_i stands for the i-th prime, and p_i# = A002110(i), the i-th primorial number.

The programs for A392860, there is no canonical definition to state claims against.
-/

/-! ## A392860.P16647052831693127668

`A006862(n)-A084737(n+1)`
-/

namespace A392860.P16647052831693127668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006862 n - A084737 (n + 1)

end

end A392860.P16647052831693127668

/-! ## A392860.P11850680533068069078

`2*A002110(n)-A143293(n)`
-/

namespace A392860.P11850680533068069078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002110 n - A143293 n

end

end A392860.P11850680533068069078

/-! ## A392860.P11256331773310085704

`A002110(n)-record[A346105(n+1)]`
-/

namespace A392860.P11256331773310085704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346105 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392860.P11256331773310085704

/-! ## A392860.P10591513270564565575

`A002110(n)-A084737(n+1)+1`
-/

namespace A392860.P10591513270564565575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n - A084737 (n + 1) + 1

end

end A392860.P10591513270564565575

/-! ## A392860.P5589223022282351668

`A002110(n)-A276156(A000225(n))`
-/

namespace A392860.P5589223022282351668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n - A276156 (A000225 n).toNat

end

end A392860.P5589223022282351668

/-!
# A392861: a(n) = A392860(1+n) - A006093(1+n)*A392860(n), where A006093(n) is prime(n)-1.

The programs for A392861, there is no canonical definition to state claims against.
-/

/-! ## A392861.P18040341038312231047

`(A000040(1+n)-2)*(A002110(n)-A392860(n))`
-/

namespace A392861.P18040341038312231047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000040 (1 + n) - 2) * (A002110 n - A392860 n)

end

end A392861.P18040341038312231047

/-! ## A392861.P7557635180266664594

`A392860(1+n)-A006093(1+n)*A392860(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392861.P7557635180266664594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392860 (1 + n) - A006093 (1 + n) * A392860 n

end

end A392861.P7557635180266664594

/-! ## A392861.P11394902908666182584

`A040976(n+1)*A276156(A000225(n))`
-/

namespace A392861.P11394902908666182584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) * A276156 (A000225 n).toNat

end

end A392861.P11394902908666182584

/-!
# A392863: a(n) = Sum_{i=1..n} (A143293(n) mod prime(i))*A002110(i-1), where A002110 are the primorial numbers, and A143293 give their partial sums.

The programs for A392863, there is no canonical definition to state claims against.
-/

/-! ## A392863.P2764133792618124063

`∑{#}[n-1, A143293(n)%A000040(#+1)*A002110(#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392863.P2764133792618124063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Int.tmod (A143293 n) (A000040 (k + 1)) * A002110 k

end

end A392863.P2764133792618124063

/-! ## A392863.P12827464141383904420

`∑{#}[n-1, A143293(n)%A000040(#+1)*A002110(#+1-1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392863.P12827464141383904420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Int.tmod (A143293 n) (A000040 (k + 1)) * A002110 (k + 1 - 1)

end

end A392863.P12827464141383904420

/-! ## A392863.P11318939544531370661

`A391930(A143293(n)-A392860(n))`
-/

namespace A392863.P11318939544531370661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391930 (A143293 n - A392860 n).toNat

end

end A392863.P11318939544531370661

/-!
# A392864: a(n) = Sum_{i=1..n} (A392614(1+n) mod prime(i))*A002110(i-1).

The programs for A392864, there is no canonical definition to state claims against.
-/

/-! ## A392864.P13771201275816930313

`∑{#}[n-1, A392614(1+n)%A000040(#+1)*A002110(#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392864.P13771201275816930313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Int.tmod (A392614 (1 + n)) (A000040 (k + 1)) * A002110 k

end

end A392864.P13771201275816930313

/-! ## A392864.P8811949534463887038

`∑{#}[n-1, A392614(1+n)%A000040(#+1)*A002110(#+1-1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392864.P8811949534463887038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Int.tmod (A392614 (1 + n)) (A000040 (k + 1)) * A002110 (k + 1 - 1)

end

end A392864.P8811949534463887038

/-!
# A392865: a(n) = n mod A117366(n), where A117366 gives the smallest prime greater than the largest prime dividing n.

The programs for A392865, the canonical program `A392865.P3837088784219684153` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392865 has offset 1).

The definition of A392865 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A117366, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392865.P3837088784219684153

`(n+1)%A117366(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392865

/-- `(n+1)%A117366(n+1)` -/
def P3837088784219684153.Spec : Prop :=
  ∀ n, P3837088784219684153.a n = A392865 (n + 1)

theorem P3837088784219684153.correct : P3837088784219684153.Spec := by
  intro n
  simp only [A392865, Nat.add_sub_cancel]

end A392865

/-! ## A392865.P7111054049154955204

`n%A117366(1+n)+1`
-/

namespace A392865.P7111054049154955204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A117366 (1 + n)) + 1

end

end A392865.P7111054049154955204

namespace A392865

/-- `n%A117366(1+n)+1` -/
def P7111054049154955204.Spec : Prop :=
  ∀ n, P7111054049154955204.a n = A392865 (n + 1)

end A392865

/-! ## A392865.P17503076227806159750

`(1+n)%A151800(A006530(n+1))`
-/

namespace A392865.P17503076227806159750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 + n : ℤ) (A151800 (A006530 (n + 1)).toNat)

end

end A392865.P17503076227806159750

namespace A392865

/-- `(1+n)%A151800(A006530(n+1))` -/
def P17503076227806159750.Spec : Prop :=
  ∀ n, P17503076227806159750.a n = A392865 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17503076227806159750.correct : P17503076227806159750.Spec := by
  intro n
  simp only [A392865, Nat.add_sub_cancel, A392865.P17503076227806159750.a, A392865.P3837088784219684153.a, A006530, A006530.P7497384957521200611.a, A117366, A117366.P12979558578758758009.a, A151800, A151800.P4570031678714564115.a, A007918, A007918.P9623913995348804173.f2, A007918.P9623913995348804173.f1, A007918.P9623913995348804173.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392865

/-! ## A392865.P9692577267428890766

`A000027(n+1)%A000040(A061395(n+1)+1)`
-/

namespace A392865.P9692577267428890766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (n + 1)) (A000040 (A061395 (n + 1) + 1).toNat)

end

end A392865.P9692577267428890766

namespace A392865

/-- `A000027(n+1)%A000040(A061395(n+1)+1)` -/
def P9692577267428890766.Spec : Prop :=
  ∀ n, P9692577267428890766.a n = A392865 (n + 1)

end A392865

/-! ## A392865.P313378357471334806

`A061395(A000040(n+1))%A065091(A061395(2*n+2))`
-/

namespace A392865.P313378357471334806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A061395 (A000040 (n + 1)).toNat) (A065091 (A061395 (2 * n + 2)).toNat)

end

end A392865.P313378357471334806

namespace A392865

/-- `A061395(A000040(n+1))%A065091(A061395(2*n+2))` -/
def P313378357471334806.Spec : Prop :=
  ∀ n, P313378357471334806.a n = A392865 (n + 1)

end A392865

/-! ## A392865.P8676571845005926674

`A142150(2*(n+1))%A006530(A003961(2*(n+1)))`
-/

namespace A392865.P8676571845005926674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A142150 (2 * (n + 1))) (A006530 (A003961 (2 * (n + 1))).toNat)

end

end A392865.P8676571845005926674

namespace A392865

/-- `A142150(2*(n+1))%A006530(A003961(2*(n+1)))` -/
def P8676571845005926674.Spec : Prop :=
  ∀ n, P8676571845005926674.a n = A392865 (n + 1)

end A392865

/-! ## A392865.P12143733033368956315

`A000027(n+1)%A006530(A045967(n+1))`
-/

namespace A392865.P12143733033368956315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (n + 1)) (A006530 (A045967 (n + 1)).toNat)

end

end A392865.P12143733033368956315

namespace A392865

/-- `A000027(n+1)%A006530(A045967(n+1))` -/
def P12143733033368956315.Spec : Prop :=
  ∀ n, P12143733033368956315.a n = A392865 (n + 1)

end A392865

/-! ## A392865.P1873875661001344503

`A392870((n+1)*A392870((n+1)²))`
-/

namespace A392865.P1873875661001344503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392870 ((n + 1 : ℤ) * A392870 ((n + 1) ^ 2)).toNat

end

end A392865.P1873875661001344503

namespace A392865

/-- `A392870((n+1)*A392870((n+1)²))` -/
def P1873875661001344503.Spec : Prop :=
  ∀ n, P1873875661001344503.a n = A392865 (n + 1)

end A392865

/-!
# A392866: a(n) = A276086(n) mod A117366(A276086(n)), where A117366 gives the smallest prime greater than the largest prime dividing n, and A276086 is the primorial base exp-function.

The programs for A392866, the canonical program `A392866.P15497313350302913952` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392866 has offset 0).

The definition of A392866 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392866.P15497313350302913952

`A276086(n)%A000040(1+A235224(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A392866

/-- `A276086(n)%A000040(1+A235224(n))` -/
def P15497313350302913952.Spec : Prop :=
  ∀ n, P15497313350302913952.a n = A392866 n

theorem P15497313350302913952.correct : P15497313350302913952.Spec := by
  intro n
  simp only [A392866]

end A392866

/-! ## A392866.P16030756533278167803

`A392865(A276086(n))`
-/

namespace A392866.P16030756533278167803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392865 (A276086 n).toNat

end

end A392866.P16030756533278167803

namespace A392866

/-- `A392865(A276086(n))` -/
def P16030756533278167803.Spec : Prop :=
  ∀ n, P16030756533278167803.a n = A392866 n

end A392866

/-! ## A392866.P12057815890109781286

`A276086(n)%A117366(A276086(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392866.P12057815890109781286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276086 n) (A117366 (A276086 n).toNat)

end

end A392866.P12057815890109781286

namespace A392866

/-- `A276086(n)%A117366(A276086(n))` -/
def P12057815890109781286.Spec : Prop :=
  ∀ n, P12057815890109781286.a n = A392866 n

end A392866

/-! ## A392866.P12661431253885242362

`A392874(A277022(n))`
-/

namespace A392866.P12661431253885242362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392874 (A277022 n).toNat

end

end A392866.P12661431253885242362

namespace A392866

/-- `A392874(A277022(n))` -/
def P12661431253885242362.Spec : Prop :=
  ∀ n, P12661431253885242362.a n = A392866 n

end A392866

/-! ## A392866.P7087351546374749341

`A392872(A122111(A276076(n)))`
-/

namespace A392866.P7087351546374749341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392872 (A122111 (A276076 n).toNat).toNat

end

end A392866.P7087351546374749341

namespace A392866

/-- `A392872(A122111(A276076(n)))` -/
def P7087351546374749341.Spec : Prop :=
  ∀ n, P7087351546374749341.a n = A392866 n

end A392866

/-!
# A392867: Numbers k such that A276086(A003415(k)) <= k, where A003415 is the arithmetic derivative and A276086 is the primorial base exp-function.

The programs for A392867, the canonical program `A392867.P13474362034397928387` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392867 has offset 1).

The definition of A392867 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6140 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392867.P5151143353765454227

`fp[A393057(n+1)]+1`
-/

namespace A392867.P5151143353765454227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393057 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A392867.P5151143353765454227

namespace A392867

/-- `fp[A393057(n+1)]+1` -/
def P5151143353765454227.Spec : Prop :=
  ∀ n, (P5151143353765454227.a n : ℤ) = A392867 (n + 1)

end A392867

/-! ## A392867.P13474362034397928387

`lt[0, A393067(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A392867

/-- `lt[0, A393067(n+1)]+1` -/
def P13474362034397928387.Spec : Prop :=
  ∀ n, (P13474362034397928387.a n : ℤ) = A392867 (n + 1)

theorem P13474362034397928387.correct : P13474362034397928387.Spec := by
  intro n
  simp only [A392867, Nat.add_sub_cancel]

end A392867

/-! ## A392867.P4181850486868004017

`filter[A171521(1+n), A393067(#)]`
-/

namespace A392867.P4181850486868004017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171521 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393067 (f1 j).toNat = 1) n)

end

end A392867.P4181850486868004017

namespace A392867

/-- `filter[A171521(1+n), A393067(#)]` -/
def P4181850486868004017.Spec : Prop :=
  ∀ n, P4181850486868004017.a n = A392867 (n + 1)

end A392867

/-! ## A392867.P13567921774853499605

`filter[A068937(1+n), A393067(#)]`
-/

namespace A392867.P13567921774853499605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068937 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393067 (f1 j).toNat = 1) n)

end

end A392867.P13567921774853499605

namespace A392867

/-- `filter[A068937(1+n), A393067(#)]` -/
def P13567921774853499605.Spec : Prop :=
  ∀ n, P13567921774853499605.a n = A392867 (n + 1)

end A392867

/-! ## A392867.P12348911880401385283

`lt[A327859(n), n+1]`
-/

namespace A392867.P12348911880401385283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327859 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A392867.P12348911880401385283

namespace A392867

/-- `lt[A327859(n), n+1]` -/
def P12348911880401385283.Spec : Prop :=
  ∀ n, (P12348911880401385283.a n : ℤ) = A392867 (n + 1)

end A392867

/-! ## A392867.P12636618100497807452

`filter[A038459(n+1), A393067(#)]`
-/

namespace A392867.P12636618100497807452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393067 (f1 j).toNat = 1) n)

end

end A392867.P12636618100497807452

namespace A392867

/-- `filter[A038459(n+1), A393067(#)]` -/
def P12636618100497807452.Spec : Prop :=
  ∀ n, P12636618100497807452.a n = A392867 (n + 1)

end A392867

/-! ## A392867.P11395677883047144546

`filter[A194375(n+1), A393067(#)]`
-/

namespace A392867.P11395677883047144546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194375 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393067 (f1 j).toNat = 1) n)

end

end A392867.P11395677883047144546

namespace A392867

/-- `filter[A194375(n+1), A393067(#)]` -/
def P11395677883047144546.Spec : Prop :=
  ∀ n, P11395677883047144546.a n = A392867 (n + 1)

end A392867

/-! ## A392867.P10136152550451329169

`lt[A276086(A003415(n)), n+1]`
-/

namespace A392867.P10136152550451329169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A003415 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A392867.P10136152550451329169

namespace A392867

/-- `lt[A276086(A003415(n)), n+1]` -/
def P10136152550451329169.Spec : Prop :=
  ∀ n, (P10136152550451329169.a n : ℤ) = A392867 (n + 1)

end A392867

/-!
# A392868: Numbers k such that A276086(A003415(k)) <= k and the least prime not dividing A003415(k) is equal to the least prime dividing k, where A003415 is the arithmetic derivative and A276086 is the primorial base exp-function.

The programs for A392868, there is no canonical definition to state claims against.
-/

/-! ## A392868.P12773532225890093061

`filter[A305810(n+1), A393068(#)]`
-/

namespace A392868.P12773532225890093061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P12773532225890093061

/-! ## A392868.P7110017871168180043

`filter[A305904(n+1), A393068(#)]`
-/

namespace A392868.P7110017871168180043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P7110017871168180043

/-! ## A392868.P12043845079774261446

`filter[A305903(n+1), A393068(#)]`
-/

namespace A392868.P12043845079774261446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P12043845079774261446

/-! ## A392868.P17209949054678069610

`filter[A305801(n+1), A393068(#)]`
-/

namespace A392868.P17209949054678069610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P17209949054678069610

/-! ## A392868.P8649274900510267800

`filter[A305900(n+1), A393068(#)]`
-/

namespace A392868.P8649274900510267800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P8649274900510267800

/-! ## A392868.P13845472205789966728

`filter[A319704(n+1), A393068(#)]`
-/

namespace A392868.P13845472205789966728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P13845472205789966728

/-! ## A392868.P10696127488393569007

`filter[A319705(n+1), A393068(#)]`
-/

namespace A392868.P10696127488393569007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P10696127488393569007

/-! ## A392868.P15685194695889017921

`filter[A319707(n+1), A393068(#)]`
-/

namespace A392868.P15685194695889017921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P15685194695889017921

/-! ## A392868.P937700466501581451

`filter[A331304(n+1), A393068(#)]`
-/

namespace A392868.P937700466501581451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P937700466501581451

/-! ## A392868.P8232116632946863004

`filter[A379000(n+1), A393068(#)]`
-/

namespace A392868.P8232116632946863004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P8232116632946863004

/-! ## A392868.P16793732102094026513

`filter[A305890(n+1), A393068(#)]`
-/

namespace A392868.P16793732102094026513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P16793732102094026513

/-! ## A392868.P6650603460942980834

`filter[A392867(n+1), A393068(#)]`
-/

namespace A392868.P6650603460942980834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392867 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P6650603460942980834

/-! ## A392868.P2731621056973502947

`fp[A393058(n+1)]+1`
-/

namespace A392868.P2731621056973502947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393058 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A392868.P2731621056973502947

/-! ## A392868.P338291767762404543

`filter[A305901(n+1), A393068(#)]`
-/

namespace A392868.P338291767762404543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P338291767762404543

/-! ## A392868.P688645730576962327

`filter[A317945(n+1), A393068(#)]`
-/

namespace A392868.P688645730576962327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317945 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P688645730576962327

/-! ## A392868.P13664365960734380553

`filter[A392867(n+1), A391844(#)]`
-/

namespace A392868.P13664365960734380553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392867 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391844 (f1 j).toNat = 1) n)

end

end A392868.P13664365960734380553

/-! ## A392868.P6696423091971902228

`filter[A302780(n+2), A393068(#)]`
-/

namespace A392868.P6696423091971902228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302780 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P6696423091971902228

/-! ## A392868.P10006652835130399166

`filter[A324401(n+1), A393068(#)]`
-/

namespace A392868.P10006652835130399166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P10006652835130399166

/-! ## A392868.P543406604266337980

`filter[A305902(n+1), A393068(#)]`
-/

namespace A392868.P543406604266337980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P543406604266337980

/-! ## A392868.P18118850855445461147

`filter[A319701(n+1), A393068(#)]`
-/

namespace A392868.P18118850855445461147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393068 (f1 j).toNat = 1) n)

end

end A392868.P18118850855445461147

/-!
# A392869: Numbers k for which A003415(k) >= A276085(k), where A003415 is the arithmetic derivative and A276085 is the primorial base log-function.

The programs for A392869, there is no canonical definition to state claims against.
-/

/-! ## A392869.P4039510206396941254

`lt[A373146(n+1), A391237(n+5)]+1`
-/

namespace A392869.P4039510206396941254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373146 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391237 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A392869.P4039510206396941254

/-! ## A392869.P6320267975754943776

`lt[A276085(n+1), A325248(n+1)]+1`
-/

namespace A392869.P6320267975754943776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325248 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A392869.P6320267975754943776

/-! ## A392869.P3800815075249215436

`lt[A001792(A300982(n)), A205138(3*n+2)]`
-/

namespace A392869.P3800815075249215436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 (A300982 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205138 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392869.P3800815075249215436

/-! ## A392869.P9374509144612656824

`record[gcd(A053640(2*n+3), A134478(n))]`
-/

namespace A392869.P9374509144612656824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053640 (2 * n + 3)) (A134478 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392869.P9374509144612656824

/-! ## A392869.P2757525017221846852

`lt[A177911(n+1), A250120(A325830(n))]`
-/

namespace A392869.P2757525017221846852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 (A325830 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392869.P2757525017221846852

/-!
# A392871: Numbers k such that k == 1 mod A117366(k), where A117366(n) gives the smallest prime greater than the largest prime dividing n.

The programs for A392871, the canonical program `A392871.P11237529172868183968` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392871 has offset 1).

The definition of A392871 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392871.P11237529172868183968

`eq[1, A392865(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A392871

/-- `eq[1, A392865(n+1)]+1` -/
def P11237529172868183968.Spec : Prop :=
  ∀ n, (P11237529172868183968.a n : ℤ) = A392871 (n + 1)

theorem P11237529172868183968.correct : P11237529172868183968.Spec := by
  intro n
  simp only [A392871, Nat.add_sub_cancel]

end A392871

/-! ## A392871.P6236584897266048760

`eq[1, A392870(n+1)]+1`
-/

namespace A392871.P6236584897266048760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392870 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A392871.P6236584897266048760

namespace A392871

/-- `eq[1, A392870(n+1)]+1` -/
def P6236584897266048760.Spec : Prop :=
  ∀ n, (P6236584897266048760.a n : ℤ) = A392871 (n + 1)

end A392871

/-! ## A392871.P419306326166113980

`eq[0, n%A117366(n+1)]+1`
-/

namespace A392871.P419306326166113980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A117366 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A392871.P419306326166113980

namespace A392871

/-- `eq[0, n%A117366(n+1)]+1` -/
def P419306326166113980.Spec : Prop :=
  ∀ n, (P419306326166113980.a n : ℤ) = A392871 (n + 1)

end A392871

/-! ## A392871.P9677927841193300528

`eq[1, n%A117366(A028310(n))]`
-/

namespace A392871.P9677927841193300528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A117366 (A028310 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A392871.P9677927841193300528

namespace A392871

/-- `eq[1, n%A117366(A028310(n))]` -/
def P9677927841193300528.Spec : Prop :=
  ∀ n, (P9677927841193300528.a n : ℤ) = A392871 (n + 1)

end A392871

/-! ## A392871.P10484582129624861152

`eq[2, A392865(A004277(n))]`
-/

namespace A392871.P10484582129624861152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392865 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A392871.P10484582129624861152

namespace A392871

/-- `eq[2, A392865(A004277(n))]` -/
def P10484582129624861152.Spec : Prop :=
  ∀ n, (P10484582129624861152.a n : ℤ) = A392871 (n + 1)

end A392871

/-!
# A392872: a(n) = A122111(n) mod prime(1+bigomega(n)).

The programs for A392872, the canonical program `A392872.P9743280895304921278` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392872 has offset 1).

The definition of A392872 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392872.P9743280895304921278

`A122111(n+1)%A000040(1+A001222(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392872

/-- `A122111(n+1)%A000040(1+A001222(n+1))` -/
def P9743280895304921278.Spec : Prop :=
  ∀ n, P9743280895304921278.a n = A392872 (n + 1)

theorem P9743280895304921278.correct : P9743280895304921278.Spec := by
  intro n
  simp only [A392872, Nat.add_sub_cancel]

end A392872

/-! ## A392872.P17011526918379499434

`A392865(A122111(n+1))`
-/

namespace A392872.P17011526918379499434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392865 (A122111 (n + 1)).toNat

end

end A392872.P17011526918379499434

namespace A392872

/-- `A392865(A122111(n+1))` -/
def P17011526918379499434.Spec : Prop :=
  ∀ n, P17011526918379499434.a n = A392872 (n + 1)

end A392872

/-! ## A392872.P2466930358306438996

`A122111(n+1)%A000040(∑{e}[1+n, #]+1)`
-/

namespace A392872.P2466930358306438996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122111 (n + 1)) (A000040 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + 1))

end

end A392872.P2466930358306438996

namespace A392872

/-- `A122111(n+1)%A000040(∑{e}[1+n, #]+1)` -/
def P2466930358306438996.Spec : Prop :=
  ∀ n, P2466930358306438996.a n = A392872 (n + 1)

end A392872

/-! ## A392872.P12120961287113863482

`A122111(n+1)%A000040(A073093(n+1))`
-/

namespace A392872.P12120961287113863482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122111 (n + 1)) (A000040 (A073093 (n + 1)).toNat)

end

end A392872.P12120961287113863482

namespace A392872

/-- `A122111(n+1)%A000040(A073093(n+1))` -/
def P12120961287113863482.Spec : Prop :=
  ∀ n, P12120961287113863482.a n = A392872 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12120961287113863482.correct : P12120961287113863482.Spec := by
  intro n
  simp only [A392872, Nat.add_sub_cancel, A392872.P12120961287113863482.a, A392872.P9743280895304921278.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A073093, A073093.P258081957281391684.a, A122111, A122111.P18124015185857335041.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A392872

/-! ## A392872.P15162497601931880277

`A392874(A253564(n+1))`
-/

namespace A392872.P15162497601931880277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392874 (A253564 (n + 1)).toNat

end

end A392872.P15162497601931880277

namespace A392872

/-- `A392874(A253564(n+1))` -/
def P15162497601931880277.Spec : Prop :=
  ∀ n, P15162497601931880277.a n = A392872 (n + 1)

end A392872

/-!
# A392873: Nonsquarefree numbers k such that A276086(A003415(k)) <= k, where A003415 is the arithmetic derivative and A276086 is the primorial base exp-function.

The programs for A392873, the canonical program `A392873.P17324125929529599337` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392873 has offset 1).

The definition of A392873 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392873.P17324125929529599337

`∩[A013929(n+1), A392867(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A392873

/-- `∩[A013929(n+1), A392867(n+1)]` -/
def P17324125929529599337.Spec : Prop :=
  ∀ n, (P17324125929529599337.a n : ℤ) = A392873 (n + 1)

theorem P17324125929529599337.correct : P17324125929529599337.Spec := by
  intro n
  simp only [A392873, Nat.add_sub_cancel]

end A392873

/-! ## A392873.P981849491052894726

`filter[A013929(n+1), A393067(#)]`
-/

namespace A392873.P981849491052894726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393067 (f1 j).toNat = 1) n)

end

end A392873.P981849491052894726

namespace A392873

/-- `filter[A013929(n+1), A393067(#)]` -/
def P981849491052894726.Spec : Prop :=
  ∀ n, P981849491052894726.a n = A392873 (n + 1)

end A392873

/-! ## A392873.P4511664978904537239

`filter[A392867(n+2), A087049(#)]`
-/

namespace A392873.P4511664978904537239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392867 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A392873.P4511664978904537239

namespace A392873

/-- `filter[A392867(n+2), A087049(#)]` -/
def P4511664978904537239.Spec : Prop :=
  ∀ n, P4511664978904537239.a n = A392873 (n + 1)

end A392873

/-! ## A392873.P3904832037094837702

`filter[A080756(n+1), A393067(#)]`
-/

namespace A392873.P3904832037094837702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393067 (f1 j).toNat = 1) n)

end

end A392873.P3904832037094837702

namespace A392873

/-- `filter[A080756(n+1), A393067(#)]` -/
def P3904832037094837702.Spec : Prop :=
  ∀ n, P3904832037094837702.a n = A392873 (n + 1)

end A392873

/-! ## A392873.P14310938721926112967

`filter[A162966(n+2), A393067(#)]`
-/

namespace A392873.P14310938721926112967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393067 (f1 j).toNat = 1) n)

end

end A392873.P14310938721926112967

namespace A392873

/-- `filter[A162966(n+2), A393067(#)]` -/
def P14310938721926112967.Spec : Prop :=
  ∀ n, P14310938721926112967.a n = A392873 (n + 1)

end A392873

/-! ## A392873.P13131537799796155500

`∩[A080756(n+1), A392867(n+1)]`
-/

namespace A392873.P13131537799796155500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392867 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392873.P13131537799796155500

namespace A392873

/-- `∩[A080756(n+1), A392867(n+1)]` -/
def P13131537799796155500.Spec : Prop :=
  ∀ n, (P13131537799796155500.a n : ℤ) = A392873 (n + 1)

end A392873

/-!
# A392874: a(n) = A005940(1+n) mod A117366(A005940(1+n)), where A117366 gives the smallest prime greater than the largest prime dividing n, and A005940 is Doudna-sequence.

The programs for A392874, the canonical program `A392874.P4495398404350110704` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392874 has offset 0).

The definition of A392874 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A117366, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392874.P5664820162676611572

`A005940(1+n)%A000040(1+A290251(n))`
-/

namespace A392874.P5664820162676611572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005940 (1 + n)) (A000040 (1 + A290251 n).toNat)

end

end A392874.P5664820162676611572

namespace A392874

/-- `A005940(1+n)%A000040(1+A290251(n))` -/
def P5664820162676611572.Spec : Prop :=
  ∀ n, P5664820162676611572.a n = A392874 n

end A392874

/-! ## A392874.P4881717719182176863

`A392865(A005940(1+n))`
-/

namespace A392874.P4881717719182176863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392865 (A005940 (1 + n)).toNat

end

end A392874.P4881717719182176863

namespace A392874

/-- `A392865(A005940(1+n))` -/
def P4881717719182176863.Spec : Prop :=
  ∀ n, P4881717719182176863.a n = A392874 n

end A392874

/-! ## A392874.P4495398404350110704

`A005940(1+n)%A117366(A005940(1+n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A392874

/-- `A005940(1+n)%A117366(A005940(1+n))` -/
def P4495398404350110704.Spec : Prop :=
  ∀ n, P4495398404350110704.a n = A392874 n

theorem P4495398404350110704.correct : P4495398404350110704.Spec := by
  intro n
  simp only [A392874]

end A392874

/-! ## A392874.P1146449090787350914

`A392872(A253563(n))`
-/

namespace A392874.P1146449090787350914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392872 (A253563 n).toNat

end

end A392874.P1146449090787350914

namespace A392874

/-- `A392872(A253563(n))` -/
def P1146449090787350914.Spec : Prop :=
  ∀ n, P1146449090787350914.a n = A392874 n

end A392874

/-!
# A392875: a(n) = A019565(n) mod A117366(A276086(n)), where A117366 gives the smallest prime greater than the largest prime dividing n, and A019565 is the base-2 exp-function.

The programs for A392875, there is no canonical definition to state claims against.
-/

/-! ## A392875.P3218753846253505366

`A019565(n)%A000040(A070941(n))`
-/

namespace A392875.P3218753846253505366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A019565 n) (A000040 (A070941 n).toNat)

end

end A392875.P3218753846253505366

/-! ## A392875.P879615441377861748

`A392865(A019565(n))`
-/

namespace A392875.P879615441377861748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392865 (A019565 n).toNat

end

end A392875.P879615441377861748

/-! ## A392875.P9331581729530685541

`A019565(n)%A019565(2^ceil(log2(n+1)))`
-/

namespace A392875.P9331581729530685541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A019565 n) (A019565 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ))).toNat)

end

end A392875.P9331581729530685541

/-! ## A392875.P4336606522945880433

`A392874(A048678(n))`
-/

namespace A392875.P4336606522945880433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392874 (A048678 n).toNat

end

end A392875.P4336606522945880433

/-! ## A392875.P11478733058476101783

`A392876(A059590(n))`
-/

namespace A392875.P11478733058476101783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392876 (A059590 n).toNat

end

end A392875.P11478733058476101783

/-! ## A392875.P8496030047343800167

`A392866(A276156(n))`
-/

namespace A392875.P8496030047343800167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392866 (A276156 n).toNat

end

end A392875.P8496030047343800167

/-! ## A392875.P4201838395883596583

`A392872(A057335(n))`
-/

namespace A392875.P4201838395883596583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392872 (A057335 n).toNat

end

end A392875.P4201838395883596583

/-!
# A392876: a(n) = A276076(n) mod A117366(A276076(n)), where A117366 gives the smallest prime greater than the largest prime dividing n, and A276076 is the factorial base exp-function.

The programs for A392876, the canonical program `A392876.P12816247048569082513` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392876 has offset 0).

The definition of A392876 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A117366, A276076, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392876.P5668583680203552813

`A276076(n)%A000040(1+A084558(n))`
-/

namespace A392876.P5668583680203552813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276076 n) (A000040 (1 + A084558 n).toNat)

end

end A392876.P5668583680203552813

namespace A392876

/-- `A276076(n)%A000040(1+A084558(n))` -/
def P5668583680203552813.Spec : Prop :=
  ∀ n, P5668583680203552813.a n = A392876 n

end A392876

/-! ## A392876.P15783348340147718776

`A392865(A276076(n))`
-/

namespace A392876.P15783348340147718776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392865 (A276076 n).toNat

end

end A392876.P15783348340147718776

namespace A392876

/-- `A392865(A276076(n))` -/
def P15783348340147718776.Spec : Prop :=
  ∀ n, P15783348340147718776.a n = A392876 n

end A392876

/-! ## A392876.P12816247048569082513

`A276076(n)%A117366(A276076(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392876

/-- `A276076(n)%A117366(A276076(n))` -/
def P12816247048569082513.Spec : Prop :=
  ∀ n, P12816247048569082513.a n = A392876 n

theorem P12816247048569082513.correct : P12816247048569082513.Spec := by
  intro n
  simp only [A392876]

end A392876

/-! ## A392876.P7717838716099168084

`A392866(A351576(n))`
-/

namespace A392876.P7717838716099168084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392866 (A351576 n).toNat

end

end A392876.P7717838716099168084

namespace A392876

/-- `A392866(A351576(n))` -/
def P7717838716099168084.Spec : Prop :=
  ∀ n, P7717838716099168084.a n = A392876 n

end A392876

/-! ## A392876.P13441371937645812106

`A392874(A277012(n))`
-/

namespace A392876.P13441371937645812106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392874 (A277012 n).toNat

end

end A392876.P13441371937645812106

namespace A392876

/-- `A392874(A277012(n))` -/
def P13441371937645812106.Spec : Prop :=
  ∀ n, P13441371937645812106.a n = A392876 n

end A392876

/-!
# A392877: a(n) = A276076(A276075(n)), where A276075 and A276076 are factorial base log and exp-functions.

The programs for A392877, there is no canonical definition to state claims against.
-/

/-! ## A392877.P3093033926311392021

`1-A376417(1+n)+n`
-/

namespace A392877.P3093033926311392021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A376417 (1 + n) + (n : ℤ)

end

end A392877.P3093033926311392021

/-!
# A392878: a(n) = A276086(A276085(n)), where A276085 and A276086 are primorial base log and exp-functions.

The programs for A392878, there is no canonical definition to state claims against.
-/

/-! ## A392878.P6710819880018747284

`n+1-A376418(n+1)`
-/

namespace A392878.P6710819880018747284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A376418 (n + 1)

end

end A392878.P6710819880018747284

/-! ## A392878.P10754620376013467228

`1-A376418(n+1)+n`
-/

namespace A392878.P10754620376013467228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A376418 (n + 1) + (n : ℤ)

end

end A392878.P10754620376013467228

/-! ## A392878.P15386872546863066003

`A048103(A372575(1+n))`
-/

namespace A392878.P15386872546863066003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (A372575 (1 + n)).toNat

end

end A392878.P15386872546863066003

/-! ## A392878.P17138571862156993377

`A392879(A392879(1+n))`
-/

namespace A392878.P17138571862156993377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392879 (A392879 (1 + n)).toNat

end

end A392878.P17138571862156993377

/-! ## A392878.P3332458846408367696

`A276076(A276075(n+1))`
-/

namespace A392878.P3332458846408367696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276076 (A276075 (n + 1)).toNat

end

end A392878.P3332458846408367696

/-!
# A392880: a(n) is the number of iterations of map k -> A392879(k) needed to reach the fixed point A392878(n), when starting iterating from k=n.

The programs for A392880, there is no canonical definition to state claims against.
-/

/-! ## A392880.P10107671819440322188

`A352822(A372918(1+n))`
-/

namespace A392880.P10107671819440322188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352822 (A372918 (1 + n)).toNat

end

end A392880.P10107671819440322188

/-! ## A392880.P14106508496821328772

`A000043(n+3)%A385128(A085731(n+1))`
-/

namespace A392880.P14106508496821328772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000043 (n + 3)) (A385128 (A085731 (n + 1)).toNat)

end

end A392880.P14106508496821328772

/-! ## A392880.P1182466969293213142

`A002487(A237604(n+1)%A000188(n+1))`
-/

namespace A392880.P1182466969293213142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (Int.tmod (A237604 (n + 1)) (A000188 (n + 1))).toNat

end

end A392880.P1182466969293213142

/-! ## A392880.P6688353576691584606

`A063962(A085731(n+1)%A358507(n+4))`
-/

namespace A392880.P6688353576691584606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063962 (Int.tmod (A085731 (n + 1)) (A358507 (n + 4))).toNat

end

end A392880.P6688353576691584606

/-! ## A392880.P10463694215537439261

`and(A128367(n+1), A398302(n+1))`
-/

namespace A392880.P10463694215537439261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A128367 (n + 1)) (A398302 (n + 1))

end

end A392880.P10463694215537439261

/-!
# A392884: a(n) is the minimum total surface area of four-element sets of distinct integer-sided cuboids that fill an n X n X n cube.

The programs for A392884, the canonical program `A392884.P5211202424227521369` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392884 has offset 3).

The definition of A392884 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392884.P5733905362777928351

`ogf((80-102x+38x^2)/(1-3x+3x^2-x^3))`
-/

namespace A392884.P5733905362777928351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [80, -102, 38] [1, -3, 3, -1] n

end

end A392884.P5733905362777928351

namespace A392884

/-- `ogf((80-102x+38x^2)/(1-3x+3x^2-x^3))` -/
def P5733905362777928351.Spec : Prop :=
  ∀ n, P5733905362777928351.a n = A392884 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P5733905362777928351.correct : P5733905362777928351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392884, Nat.add_sub_cancel, A392884.P5733905362777928351.a, A392884.P5211202424227521369.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A392884

/-! ## A392884.P5211202424227521369

`8*(n+3)²+2*(n+3)+2`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392884

/-- `8*(n+3)²+2*(n+3)+2` -/
def P5211202424227521369.Spec : Prop :=
  ∀ n, (P5211202424227521369.a n : ℤ) = A392884 (n + 3)

theorem P5211202424227521369.correct : P5211202424227521369.Spec := by
  intro n
  simp only [A392884, Nat.add_sub_cancel]

end A392884

/-! ## A392884.P3382167323795467785

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=80, a(1)=138, a(2)=212`
-/

namespace A392884.P3382167323795467785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [80, 138, 212] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A392884.P3382167323795467785

namespace A392884

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P3382167323795467785.Spec : Prop :=
  ∀ n, P3382167323795467785.a n = A392884 (n + 3)

/-- Found by the tactic `recursion_induction`. -/
theorem P3382167323795467785.correct : P3382167323795467785.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A392884, Nat.add_sub_cancel, A392884.P3382167323795467785.a, A392884.P5211202424227521369.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A392884, Nat.add_sub_cancel, A392884.P3382167323795467785.a, A392884.P5211202424227521369.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A392884

/-! ## A392884.P4978941831908483226

`C(4*n+13, 2)+2`
-/

namespace A392884.P4978941831908483226
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 * n + 13) 2 + 2

end

end A392884.P4978941831908483226

namespace A392884

/-- `C(4*n+13, 2)+2` -/
def P4978941831908483226.Spec : Prop :=
  ∀ n, (P4978941831908483226.a n : ℤ) = A392884 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P4978941831908483226.correct : P4978941831908483226.Spec := by
  intro n
  simp only [A392884, Nat.add_sub_cancel, A392884.P4978941831908483226.a, A392884.P5211202424227521369.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A392884

/-! ## A392884.P14949213850503276038

`8*(record[(n-3)²]+1)+2*n`
-/

namespace A392884.P14949213850503276038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 3) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1) + (2 * n : ℤ)

end

end A392884.P14949213850503276038

namespace A392884

/-- `8*(record[(n-3)²]+1)+2*n` -/
def P14949213850503276038.Spec : Prop :=
  ∀ n, P14949213850503276038.a n = A392884 (n + 3)

end A392884

/-! ## A392884.P18409872048363820276

`A325958(n+3)/2`
-/

namespace A392884.P18409872048363820276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325958 (n + 3) : ℚ) / 2

end

end A392884.P18409872048363820276

namespace A392884

/-- `A325958(n+3)/2` -/
def P18409872048363820276.Spec : Prop :=
  ∀ n, P18409872048363820276.a n = (A392884 (n + 3) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18409872048363820276.correct : P18409872048363820276.Spec := by
  intro n
  simp only [A392884, Nat.add_sub_cancel, A392884.P18409872048363820276.a, A392884.P5211202424227521369.a, A325958, A325958.P3897492207661601591.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392884

/-! ## A392884.P17278722797589467807

`2*A054567(n+4)`
-/

namespace A392884.P17278722797589467807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054567 (n + 4)

end

end A392884.P17278722797589467807

namespace A392884

/-- `2*A054567(n+4)` -/
def P17278722797589467807.Spec : Prop :=
  ∀ n, P17278722797589467807.a n = A392884 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P17278722797589467807.correct : P17278722797589467807.Spec := by
  intro n
  simp only [A392884, Nat.add_sub_cancel, A392884.P17278722797589467807.a, A392884.P5211202424227521369.a, A054567, A054567.P492713919854177401.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392884

/-! ## A392884.P5526477933323220095

`A096376(2*(n+3))`
-/

namespace A392884.P5526477933323220095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096376 (2 * (n + 3))

end

end A392884.P5526477933323220095

namespace A392884

/-- `A096376(2*(n+3))` -/
def P5526477933323220095.Spec : Prop :=
  ∀ n, P5526477933323220095.a n = A392884 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P5526477933323220095.correct : P5526477933323220095.Spec := by
  intro n
  simp only [A392884, Nat.add_sub_cancel, A392884.P5526477933323220095.a, A392884.P5211202424227521369.a, A096376, A096376.P11198902843790965061.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392884

/-! ## A392884.P132900658811745306

`A116735(2*(n+4))`
-/

namespace A392884.P132900658811745306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116735 (2 * (n + 4))

end

end A392884.P132900658811745306

namespace A392884

/-- `A116735(2*(n+4))` -/
def P132900658811745306.Spec : Prop :=
  ∀ n, P132900658811745306.a n = A392884 (n + 3)

end A392884

/-! ## A392884.P18310727538949651591

`A316671(4*(n+3))`
-/

namespace A392884.P18310727538949651591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316671 (4 * (n + 3))

end

end A392884.P18310727538949651591

namespace A392884

/-- `A316671(4*(n+3))` -/
def P18310727538949651591.Spec : Prop :=
  ∀ n, P18310727538949651591.a n = A392884 (n + 3)

end A392884

/-! ## A392884.P3697017559130502352

`A373662(4*(n+3))`
-/

namespace A392884.P3697017559130502352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373662 (4 * (n + 3))

end

end A392884.P3697017559130502352

namespace A392884

/-- `A373662(4*(n+3))` -/
def P3697017559130502352.Spec : Prop :=
  ∀ n, P3697017559130502352.a n = A392884 (n + 3)

end A392884

/-! ## A392884.P15881570526311496443

`A133263(4*(n+3))`
-/

namespace A392884.P15881570526311496443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 (4 * (n + 3))

end

end A392884.P15881570526311496443

namespace A392884

/-- `A133263(4*(n+3))` -/
def P15881570526311496443.Spec : Prop :=
  ∀ n, P15881570526311496443.a n = A392884 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15881570526311496443.correct : P15881570526311496443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392884] [A392884.P15881570526311496443.a, A392884.P5211202424227521369.a] [A133263, A133263.P2239587293626440969.a]

end A392884

/-! ## A392884.P16647506314028549014

`A266663(4*(n+3))`
-/

namespace A392884.P16647506314028549014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266663 (4 * (n + 3))

end

end A392884.P16647506314028549014

namespace A392884

/-- `A266663(4*(n+3))` -/
def P16647506314028549014.Spec : Prop :=
  ∀ n, P16647506314028549014.a n = A392884 (n + 3)

end A392884

/-! ## A392884.P1086286375499438515

`A022856(A124354(n+4))`
-/

namespace A392884.P1086286375499438515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022856 (A124354 (n + 4)).toNat

end

end A392884.P1086286375499438515

namespace A392884

/-- `A022856(A124354(n+4))` -/
def P1086286375499438515.Spec : Prop :=
  ∀ n, P1086286375499438515.a n = A392884 (n + 3)

end A392884

/-!
# A392886: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 - log(1-x^3)/x^2) ).

The programs for A392886, there is no canonical definition to state claims against.
-/

/-! ## A392886.P3302422369195252034

`n*A157318(a(n-1))` with `a(0)=1`
-/

namespace A392886.P3302422369195252034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A157318 (a (n - 1)).toNat

end

end A392886.P3302422369195252034

/-!
# A392887: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + log(1-x^2)^2/x) ).

The programs for A392887, there is no canonical definition to state claims against.
-/

/-! ## A392887.P10843322048872729238

`A392891(n)^A022172(n)`
-/

namespace A392887.P10843322048872729238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A392891 n : ℚ) ^ (A022172 n : ℤ)

end

end A392887.P10843322048872729238

/-! ## A392887.P14839665611301534652

`A392891(n)^A154231(n)`
-/

namespace A392887.P14839665611301534652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A392891 n : ℚ) ^ (A154231 n : ℤ)

end

end A392887.P14839665611301534652

/-! ## A392887.P6746868873184076666

`A022173(n)!*A392891(n)`
-/

namespace A392887.P6746868873184076666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A022173 n).toNat : ℤ) * A392891 n

end

end A392887.P6746868873184076666

/-!
# A392888: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + log(1-x^3)^2/x^2) ).

The programs for A392888, there is no canonical definition to state claims against.
-/

/-! ## A392888.P7888451965177364462

`A392892(A029965(n+1))`
-/

namespace A392888.P7888451965177364462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392892 (A029965 (n + 1)).toNat

end

end A392888.P7888451965177364462

/-! ## A392888.P12234475362251013951

`A007949(A292265(n)+1)*n!`
-/

namespace A392888.P12234475362251013951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A292265 n + 1).toNat * (Nat.factorial n : ℤ)

end

end A392888.P12234475362251013951

/-!
# A392889: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + (exp(x^2) - 1)/x) ).

The programs for A392889, there is no canonical definition to state claims against.
-/

/-! ## A392889.P7759538489361499683

`A090632(A046787(n))`
-/

namespace A392889.P7759538489361499683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090632 (A046787 n).toNat

end

end A392889.P7759538489361499683

/-! ## A392889.P12656102854521735969

`A005185(A276550(1+2*n²)+1)`
-/

namespace A392889.P12656102854521735969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (A276550 (1 + 2 * n ^ 2) + 1).toNat

end

end A392889.P12656102854521735969

/-!
# A392896: a(n) = least k >= 2 such that Sum_{i=2..k} 1/log(i) >= n.

The programs for A392896, the canonical program `A392896.P8491750775999253884` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392896 has offset 1).

The definition of A392896 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392896.P8491750775999253884

`fp[A047740(n+2)]+2`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A392896

/-- `fp[A047740(n+2)]+2` -/
def P8491750775999253884.Spec : Prop :=
  ∀ n, (P8491750775999253884.a n : ℤ) = A392896 (n + 1)

theorem P8491750775999253884.correct : P8491750775999253884.Spec := by
  intro n
  simp only [A392896, Nat.add_sub_cancel]

end A392896

/-! ## A392896.P4629250672393880410

`fp[A047742(n+2)-1]+2`
-/

namespace A392896.P4629250672393880410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047742 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 2

end

end A392896.P4629250672393880410

namespace A392896

/-- `fp[A047742(n+2)-1]+2` -/
def P4629250672393880410.Spec : Prop :=
  ∀ n, (P4629250672393880410.a n : ℤ) = A392896 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4629250672393880410.correct : P4629250672393880410.Spec := by
  intro n
  simp only [A392896, Nat.add_sub_cancel, A392896.P4629250672393880410.f1, A392896.P4629250672393880410.a, A392896.P8491750775999253884.f1, A392896.P8491750775999253884.a, A047740, A047740.P14145267987326548843.f1, A047740.P14145267987326548843.a, A047742, A047742.P2652561409493939309.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392896

/-! ## A392896.P11660647732606631641

`ceil(log2(A052841(n+2)+A052007(n+1)))-n`
-/

namespace A392896.P11660647732606631641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A052841 (n + 2) + A052007 (n + 1) : ℝ)⌉ - (n : ℤ)

end

end A392896.P11660647732606631641

namespace A392896

/-- `ceil(log2(A052841(n+2)+A052007(n+1)))-n` -/
def P11660647732606631641.Spec : Prop :=
  ∀ n, P11660647732606631641.a n = A392896 (n + 1)

end A392896

/-! ## A392896.P17680382357981342564

`A391618(A299269(n))+2`
-/

namespace A392896.P17680382357981342564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391618 (A299269 n).toNat + 2

end

end A392896.P17680382357981342564

namespace A392896

/-- `A391618(A299269(n))+2` -/
def P17680382357981342564.Spec : Prop :=
  ∀ n, P17680382357981342564.a n = A392896 (n + 1)

end A392896

/-! ## A392896.P7334569347733301870

`row(∑[A327473(A000040(n+1))])`
-/

namespace A392896.P7334569347733301870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327473 (A000040 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A392896.P7334569347733301870

namespace A392896

/-- `row(∑[A327473(A000040(n+1))])` -/
def P7334569347733301870.Spec : Prop :=
  ∀ n, (P7334569347733301870.a n : ℤ) = A392896 (n + 1)

end A392896

/-!
# A392898: a(n) = a(n-1) + a(n-2) + n! with a(0)=0, a(1)=1.

The programs for A392898, the canonical program `A392898.P13758147942873924454` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392898 has offset 0).

The definition of A392898 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+n!` (program `A392898.P13758147942873924454`, by `A392898.P13758147942873924454.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392898.P13758147942873924454

`a(n-1)+a(n-2)+n!` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392898

/-- `a(n-1)+a(n-2)+n!` -/
def P13758147942873924454.Spec : Prop :=
  ∀ n, (P13758147942873924454.a n : ℤ) = A392898 n

theorem P13758147942873924454.correct : P13758147942873924454.Spec := by
  intro n
  simp only [A392898]

end A392898

/-! ## A392898.P2117319896471643155

`(n+1)*a(n-1)-(n-1)*a(n-2)-n*a(n-3)` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A392898.P2117319896471643155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  (n + 1 : ℤ) * a (n - 1) - ((n : ℤ) - 1) * a (n - 2) - (n : ℤ) * a (n - 3)

end

end A392898.P2117319896471643155

namespace A392898

/-- `(n+1)*a(n-1)-(n-1)*a(n-2)-n*a(n-3)` -/
def P2117319896471643155.Spec : Prop :=
  ∀ n, P2117319896471643155.a n = A392898 n

end A392898

/-! ## A392898.P2033907791343598018

`A192744(n)+A192745(n)-A000045(n+1)`
-/

namespace A392898.P2033907791343598018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192744 n + A192745 n - A000045 (n + 1)

end

end A392898.P2033907791343598018

namespace A392898

/-- `A192744(n)+A192745(n)-A000045(n+1)` -/
def P2033907791343598018.Spec : Prop :=
  ∀ n, P2033907791343598018.a n = A392898 n

end A392898

/-! ## A392898.P11228218405039075501

`a(n-1)+A000142(n)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A392898.P11228218405039075501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (A000142 n + a (n - 2))

end

end A392898.P11228218405039075501

namespace A392898

/-- `a(n-1)+A000142(n)+a(n-2)` -/
def P11228218405039075501.Spec : Prop :=
  ∀ n, P11228218405039075501.a n = A392898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11228218405039075501.correct : P11228218405039075501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392898] [A392898.P11228218405039075501.a, A392898.P13758147942873924454.a] [A000142, A000142.P3272619076580183195.a]

end A392898

/-! ## A392898.P3690628884403066722

`A192745(n+1)-A000045(n+1)`
-/

namespace A392898.P3690628884403066722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192745 (n + 1) - A000045 (n + 1)

end

end A392898.P3690628884403066722

namespace A392898

/-- `A192745(n+1)-A000045(n+1)` -/
def P3690628884403066722.Spec : Prop :=
  ∀ n, P3690628884403066722.a n = A392898 n

end A392898

/-!
# A392899: Number of bipartite complete simple games with a maximum number of minimal winning pairs.

The programs for A392899, the canonical program `A392899.P12394355961179912852` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392899 has offset 1).

The definition of A392899 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392899.P12394355961179912852

`ogf((x+x^2+3x^3-x^4-3x^5)/(1-3x^2+3x^4-x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392899

/-- `ogf((x+x^2+3x^3-x^4-3x^5)/(1-3x^2+3x^4-x^6))` -/
def P12394355961179912852.Spec : Prop :=
  ∀ n, P12394355961179912852.a n = A392899 (n + 1)

theorem P12394355961179912852.correct : P12394355961179912852.Spec := by
  intro n
  simp only [A392899, Nat.add_sub_cancel]

end A392899

/-! ## A392899.P5291411682147324915

`A228708(eq[2, A374996(n)])`
-/

namespace A392899.P5291411682147324915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374996 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228708 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A392899.P5291411682147324915

namespace A392899

/-- `A228708(eq[2, A374996(n)])` -/
def P5291411682147324915.Spec : Prop :=
  ∀ n, P5291411682147324915.a n = A392899 (n + 1)

end A392899

