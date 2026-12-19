import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C005
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C001
import Seq.B006.C001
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A233000: Let L(n) = Fibonacci(n-1)+Fibonacci(n+1) (cf. A000045, A000032); if n is even then a(n) = (L(n)+2)^2 otherwise a(n) = L(2*n)+2.

The programs for A233000, the canonical program `A233000.P13601172907716920844` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A233000 has offset 0).

The definition of A233000 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A233000.P13601172907716920844

`ogf((16-43x-38x^2+122x^3+6x^4-70x^5+10x^6+5x^7)/(1-3x-3x^2+12x^3-12x^5+3x^6+3x^7-x^8))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A233000

/-- `ogf((16-43x-38x^2+122x^3+6x^4-70x^5+10x^6+5x^7)/(1-3x-3x^2+12x^3-12x^5+3x^6+3x^7-x^8))` -/
def P13601172907716920844.Spec : Prop :=
  ∀ n, P13601172907716920844.a n = A233000 n

theorem P13601172907716920844.correct : P13601172907716920844.Spec := by
  intro n
  simp only [A233000]

end A233000

/-! ## A233000.P9625870352812873065

`A000211(A109043(n))^gcd(2, n)`
-/

namespace A233000.P9625870352812873065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 (A109043 n).toNat ^ Nat.gcd 2 n

end

end A233000.P9625870352812873065

namespace A233000

/-- `A000211(A109043(n))^gcd(2, n)` -/
def P9625870352812873065.Spec : Prop :=
  ∀ n, P9625870352812873065.a n = A233000 n

end A233000

/-! ## A233000.P10830616672217641855

`A000211(A109043(n))^Δ[A007494(n)]`
-/

namespace A233000.P10830616672217641855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000211 (A109043 n).toNat : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A233000.P10830616672217641855

namespace A233000

/-- `A000211(A109043(n))^Δ[A007494(n)]` -/
def P10830616672217641855.Spec : Prop :=
  ∀ n, P10830616672217641855.a n = (A233000 n : ℚ)

end A233000

/-! ## A233000.P2816499331869732783

`A000211(A109043(n))^A028920(A016777(n))`
-/

namespace A233000.P2816499331869732783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000211 (A109043 n).toNat : ℚ) ^ (A028920 (A016777 n).toNat : ℤ)

end

end A233000.P2816499331869732783

namespace A233000

/-- `A000211(A109043(n))^A028920(A016777(n))` -/
def P2816499331869732783.Spec : Prop :=
  ∀ n, P2816499331869732783.a n = (A233000 n : ℚ)

end A233000

/-! ## A233000.P13594120624053492704

`A000211(A109043(n))^A204992(A006519(n+1))`
-/

namespace A233000.P13594120624053492704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000211 (A109043 n).toNat : ℚ) ^ (A204992 (A006519 (n + 1)).toNat : ℤ)

end

end A233000.P13594120624053492704

namespace A233000

/-- `A000211(A109043(n))^A204992(A006519(n+1))` -/
def P13594120624053492704.Spec : Prop :=
  ∀ n, P13594120624053492704.a n = (A233000 n : ℚ)

end A233000

/-! ## A233000.P18441928991722073894

`A000211(A109043(n))^A006519(n²+2)`
-/

namespace A233000.P18441928991722073894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000211 (A109043 n).toNat : ℚ) ^ (A006519 (n ^ 2 + 2) : ℤ)

end

end A233000.P18441928991722073894

namespace A233000

/-- `A000211(A109043(n))^A006519(n²+2)` -/
def P18441928991722073894.Spec : Prop :=
  ∀ n, P18441928991722073894.a n = (A233000 n : ℚ)

end A233000

/-!
# A233001: a(n) = A005271(n)^2.

The programs for A233001, there is no canonical definition to state claims against.
-/

/-! ## A233001.P14789583789402700289

`A005271(n+1)²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A233001.P14789583789402700289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005271 (n + 1) ^ 2

end

end A233001.P14789583789402700289

/-! ## A233001.P5830058594468535726

`A005271(n+1)^A005310(A005308(n+1))`
-/

namespace A233001.P5830058594468535726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005271 (n + 1) : ℚ) ^ (A005310 (A005308 (n + 1)).toNat : ℤ)

end

end A233001.P5830058594468535726

/-!
# A233003: (n!)^2 mod Pt(n), where Pt(n) is product of first n positive triangular numbers (A000217).

The programs for A233003, there is no canonical definition to state claims against.
-/

/-! ## A233003.P13556742478976792892

`∏[(n+1)²]%∏[∑[n+1]]`
-/

namespace A233003.P13556742478976792892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) % (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A233003.P13556742478976792892

/-! ## A233003.P10721889203128886620

`A053604(∑[A005649(n)])²`
-/

namespace A233003.P10721889203128886620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053604 (∑ j ∈ Finset.range (n + 1), f1 j).toNat ^ 2

end

end A233003.P10721889203128886620

/-!
# A233004: Pt(n) mod n!, where Pt(n) is product of first n positive triangular numbers (A000217).

The programs for A233004, there is no canonical definition to state claims against.
-/

/-! ## A233004.P7435266116631564263

`∏[∑[n+1]]%(n+1)!`
-/

namespace A233004.P7435266116631564263
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) % Nat.factorial (n + 1)

end

end A233004.P7435266116631564263

/-! ## A233004.P7976437969680261430

`∏[∑[n+1]]%record[A098361(n)]`
-/

namespace A233004.P7976437969680261430
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n))

end

end A233004.P7976437969680261430

/-! ## A233004.P10215796295465016924

`A006472(n+2)%A000142(n+1)`
-/

namespace A233004.P10215796295465016924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006472 (n + 2)) (A000142 (n + 1))

end

end A233004.P10215796295465016924

/-! ## A233004.P3333384253953697160

`∏[A000217(n+1)]%A081123(2*n+3)`
-/

namespace A233004.P3333384253953697160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ j ∈ Finset.range (n + 1), f1 j) (A081123 (2 * n + 3))

end

end A233004.P3333384253953697160

/-!
# A233005: a(n) = floor(Pt(n)/n!), where Pt(n) is product of first n positive triangular numbers (A000217).

The programs for A233005, the canonical program `A233005.P10586204714592784254` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A233005 has offset 1).

The definition of A233005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A233005.P10586204714592784254

`floor((n+2)!/2^(n+1))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A233005

/-- `floor((n+2)!/2^(n+1))` -/
def P10586204714592784254.Spec : Prop :=
  ∀ n, P10586204714592784254.a n = A233005 (n + 1)

theorem P10586204714592784254.correct : P10586204714592784254.Spec := by
  intro n
  simp only [A233005, Nat.add_sub_cancel]

end A233005

/-! ## A233005.P7011008960149009754

`floor(∏[n/2+1])`
-/

namespace A233005.P7011008960149009754
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A233005.P7011008960149009754

namespace A233005

/-- `floor(∏[n/2+1])` -/
def P7011008960149009754.Spec : Prop :=
  ∀ n, P7011008960149009754.a n = A233005 (n + 1)

end A233005

/-! ## A233005.P7095562668835946952

`2^-n*and(A000142(n+2)/2, -2^n)`
-/

namespace A233005.P7095562668835946952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (-(n : ℤ) : ℤ) * (Int.land (SequenceMachineLib.roundAway ((A000142 (n + 2) : ℚ) / 2)) (-(2 ^ n : ℤ)) : ℚ)

end

end A233005.P7095562668835946952

namespace A233005

/-- `2^-n*and(A000142(n+2)/2, -2^n)` -/
def P7095562668835946952.Spec : Prop :=
  ∀ n, P7095562668835946952.a n = (A233005 (n + 1) : ℚ)

end A233005

/-! ## A233005.P1803924727364592951

`floor(∑[A062119(n+1)/A000079(n+1)])+1`
-/

namespace A233005.P1803924727364592951
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062119 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ + 1

end

end A233005.P1803924727364592951

namespace A233005

/-- `floor(∑[A062119(n+1)/A000079(n+1)])+1` -/
def P1803924727364592951.Spec : Prop :=
  ∀ n, P1803924727364592951.a n = A233005 (n + 1)

end A233005

/-!
# A233006: Expansion of psi(x) / f(-x^6) in powers of x where psi(), f() are Ramanujan theta functions.

The programs for A233006, there is no canonical definition to state claims against.
-/

/-! ## A233006.P3889384022125264819

`A131576(A103517(A090942(n+1))²)`
-/

namespace A233006.P3889384022125264819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131576 (A103517 (A090942 (n + 1)).toNat ^ 2).toNat

end

end A233006.P3889384022125264819

/-! ## A233006.P3175978147601054701

`and(-A075193(n), A165034(A113374(n)))`
-/

namespace A233006.P3175978147601054701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A075193 n) (A165034 (A113374 n).toNat)

end

end A233006.P3175978147601054701

/-! ## A233006.P1903171637433193310

`A000110(n)%p?[A001222(A039755(n))]`
-/

namespace A233006.P1903171637433193310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A039755 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000110 n) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A233006.P1903171637433193310

/-! ## A233006.P1824186939918899982

`A112607(xor(A129912(n+1), A211701(n+3)))`
-/

namespace A233006.P1824186939918899982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112607 (Int.xor (A129912 (n + 1)) (A211701 (n + 3))).toNat

end

end A233006.P1824186939918899982

/-! ## A233006.P15611102181129989890

`A322353(A061395(n+1)+A029746(2*(n+1)))`
-/

namespace A233006.P15611102181129989890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322353 (A061395 (n + 1) + A029746 (2 * (n + 1))).toNat

end

end A233006.P15611102181129989890

/-!
# A233007: Numbers k such that (k-1)^2 + k^2 + (k+1)^2 is a palindrome.

The programs for A233007, there is no canonical definition to state claims against.
-/

/-! ## A233007.P2074611342767588962

`xor(A085229(A348880(n)), A284238(n))`
-/

namespace A233007.P2074611342767588962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A085229 (A348880 n).toNat) (A284238 n)

end

end A233007.P2074611342767588962

/-! ## A233007.P579276328169784989

`A004526(A003242(n)*A373128(n+1))`
-/

namespace A233007.P579276328169784989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A003242 n * A373128 (n + 1)).toNat

end

end A233007.P579276328169784989

/-!
# A233008: p mod 24, where p is such that 2^p - 1 is prime (see Mersenne primes, A000043).

The programs for A233008, there is no canonical definition to state claims against.
-/

/-! ## A233008.P1417424028871600725

`A000043(n+1)%24`
-/

namespace A233008.P1417424028871600725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000043 (n + 1)) 24

end

end A233008.P1417424028871600725

/-! ## A233008.P15352543045521488318

`(A090748(1+n)+1)%24`
-/

namespace A233008.P15352543045521488318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A090748 (1 + n) + 1) 24

end

end A233008.P15352543045521488318

/-! ## A233008.P8711503115904209981

`(A153798(1+n)+2)%24`
-/

namespace A233008.P8711503115904209981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153798 (1 + n) + 2) 24

end

end A233008.P8711503115904209981

/-! ## A233008.P16534721889578039263

`(A061645(n+1)/2)%24`
-/

namespace A233008.P16534721889578039263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A061645 (n + 1) : ℚ) / 2)) 24

end

end A233008.P16534721889578039263

/-! ## A233008.P16507037736874773443

`ceil(sqrt(A139115(n+1)))%24`
-/

namespace A233008.P16507037736874773443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.sqrt (A139115 (n + 1) : ℝ)⌉ 24

end

end A233008.P16507037736874773443

/-! ## A233008.P5912552569276089141

`((A133033(n+1)+1)/2)%24`
-/

namespace A233008.P5912552569276089141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A133033 (n + 1) + 1 : ℚ) / 2)) 24

end

end A233008.P5912552569276089141

/-! ## A233008.P9864106191634392782

`(A134713(n+1)+n+1)%24`
-/

namespace A233008.P9864106191634392782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A134713 (n + 1) + (n + 1 : ℤ)) 24

end

end A233008.P9864106191634392782

/-! ## A233008.P18302769614558097316

`(A134712(n+1)+n+2)%24`
-/

namespace A233008.P18302769614558097316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A134712 (n + 1) + (n + 2 : ℤ)) 24

end

end A233008.P18302769614558097316

/-! ## A233008.P980823453666854295

`(A134458(n)+a(n-1))%24` with `a(0)=2`
-/

namespace A233008.P980823453666854295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  Int.tmod (A134458 n + a (n - 1)) 24

end

end A233008.P980823453666854295

/-!
# A233009: Exponents p of the Mersenne primes 2^p - 1 (see A000043) read mod 23.

The programs for A233009, there is no canonical definition to state claims against.
-/

/-! ## A233009.P4825010918568254253

`A000043(n+1)%23`
-/

namespace A233009.P4825010918568254253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000043 (n + 1)) 23

end

end A233009.P4825010918568254253

/-! ## A233009.P3059276756135776297

`(A090748(1+n)+1)%23`
-/

namespace A233009.P3059276756135776297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A090748 (1 + n) + 1) 23

end

end A233009.P3059276756135776297

/-! ## A233009.P4927339481457756344

`(A061645(1+n)/2)%23`
-/

namespace A233009.P4927339481457756344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A061645 (1 + n) : ℚ) / 2)) 23

end

end A233009.P4927339481457756344

/-! ## A233009.P2830257755819470686

`ceil(sqrt(A139115(n+1)))%23`
-/

namespace A233009.P2830257755819470686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.sqrt (A139115 (n + 1) : ℝ)⌉ 23

end

end A233009.P2830257755819470686

/-! ## A233009.P13932560877825336573

`(A050475(n+1)-1)%23`
-/

namespace A233009.P13932560877825336573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A050475 (n + 1) - 1) 23

end

end A233009.P13932560877825336573

/-!
# A233010: In balanced ternary notation, either a palindrome or becomes a palindrome if trailing 0's are omitted.

The programs for A233010, there is no canonical definition to state claims against.
-/

/-! ## A233010.P11014225361667191840

`eq[n, A343602(A351702(n))]`
-/

namespace A233010.P11014225361667191840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343602 (A351702 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A233010.P11014225361667191840

/-! ## A233010.P16588103022976188505

`eq[A343603(n), A351702(n)]`
-/

namespace A233010.P16588103022976188505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343603 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351702 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A233010.P16588103022976188505

/-! ## A233010.P11379166894519663126

`eq[A030102(A030102(n)), A134028(n)]`
-/

namespace A233010.P11379166894519663126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030102 (A030102 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134028 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A233010.P11379166894519663126

/-! ## A233010.P17553983088980000364

`eq[n, A160652(n)]`
-/

namespace A233010.P17553983088980000364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160652 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A233010.P17553983088980000364

/-! ## A233010.P8864066313080327049

`lt[(n-A160652(n))², A055642(n)]`
-/

namespace A233010.P8864066313080327049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A160652 n) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A233010.P8864066313080327049

/-! ## A233010.P14499618554560337810

`record[A160652(record[A160652(n)%(n+1)])]`
-/

namespace A233010.P14499618554560337810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A160652 n) (n + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160652 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233010.P14499618554560337810

/-! ## A233010.P17157039203430352725

`A160652(record[n/(1-A160652(n)+n)])`
-/

namespace A233010.P17157039203430352725
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (1 - A160652 n + (n : ℤ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160652 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A233010.P17157039203430352725

/-! ## A233010.P8284320193569352133

`eq[A134028(n), A137305(A137305(n))]`
-/

namespace A233010.P8284320193569352133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134028 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137305 (A137305 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A233010.P8284320193569352133

/-! ## A233010.P11854639793778340384

`eq[n, A038500(A008574(n))*A134028(n)]`
-/

namespace A233010.P11854639793778340384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038500 (A008574 n).toNat * A134028 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A233010.P11854639793778340384

/-!
# A233012: Number of n X n 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233012, there is no canonical definition to state claims against.
-/

/-! ## A233012.P10961327430401088203

`ceil(A068254(n+1)/2)`
-/

namespace A233012.P10961327430401088203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A068254 (n + 1) : ℚ) / 2⌉

end

end A233012.P10961327430401088203

/-! ## A233012.P5009703327744330883

`A233018(∑[4*n]+1)`
-/

namespace A233012.P5009703327744330883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233018 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A233012.P5009703327744330883

/-! ## A233012.P7993526150085912008

`round(A222444(∑[A008574(n)])/2)`
-/

namespace A233012.P7993526150085912008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A222444 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ) / 2)

end

end A233012.P7993526150085912008

/-!
# A233013: Number of n X 3 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233013, there is no canonical definition to state claims against.
-/

/-! ## A233013.P3468177983649567528

`ogf((5-21x+21x^2)/(1-19x+45x^2-27x^3))`
-/

namespace A233013.P3468177983649567528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -21, 21] [1, -19, 45, -27] n

end

end A233013.P3468177983649567528

/-! ## A233013.P12149129744678921025

`ceil(A222439(1+n)/2)`
-/

namespace A233013.P12149129744678921025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A222439 (1 + n) : ℚ) / 2⌉

end

end A233013.P12149129744678921025

/-! ## A233013.P12201953623869666952

`(A222439(n+1)+1)/2`
-/

namespace A233013.P12201953623869666952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222439 (n + 1) + 1 : ℚ) / 2

end

end A233013.P12201953623869666952

/-! ## A233013.P2865522435456143319

`3*A198710(1+n)-1`
-/

namespace A233013.P2865522435456143319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A198710 (1 + n) - 1

end

end A233013.P2865522435456143319

/-! ## A233013.P2942141544566434898

`(3*A355882(n+1)+1)/2`
-/

namespace A233013.P2942141544566434898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A355882 (n + 1) + 1 : ℚ) / 2

end

end A233013.P2942141544566434898

/-! ## A233013.P8832138310975210013

`A355882(n+1)+A198710(n+1)`
-/

namespace A233013.P8832138310975210013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355882 (n + 1) + A198710 (n + 1)

end

end A233013.P8832138310975210013

/-!
# A233014: Number of nX4 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233014, there is no canonical definition to state claims against.
-/

/-! ## A233014.P5935893318539936978

`ceil(A222440(n+1)/2)`
-/

namespace A233014.P5935893318539936978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A222440 (n + 1) : ℚ) / 2⌉

end

end A233014.P5935893318539936978

/-! ## A233014.P12618063279474840386

`3*A198711(1+n)-1`
-/

namespace A233014.P12618063279474840386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A198711 (1 + n) - 1

end

end A233014.P12618063279474840386

/-! ## A233014.P8028236577436632417

`A233018(A374004(n+1))`
-/

namespace A233014.P8028236577436632417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233018 (A374004 (n + 1)).toNat

end

end A233014.P8028236577436632417

/-! ## A233014.P14242659818756140202

`A233018(A141214(n+1))`
-/

namespace A233014.P14242659818756140202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233018 (A141214 (n + 1)).toNat

end

end A233014.P14242659818756140202

/-!
# A233015: Number of nX5 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233015, there is no canonical definition to state claims against.
-/

/-! ## A233015.P1848441287199672414

`ceil(A222441(1+n)/2)`
-/

namespace A233015.P1848441287199672414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A222441 (1 + n) : ℚ) / 2⌉

end

end A233015.P1848441287199672414

/-! ## A233015.P15944365665689165892

`round(A222441(n+1)/2)`
-/

namespace A233015.P15944365665689165892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A222441 (n + 1) : ℚ) / 2)

end

end A233015.P15944365665689165892

/-! ## A233015.P3251695918345278180

`3*A198712(1+n)-1`
-/

namespace A233015.P3251695918345278180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A198712 (1 + n) - 1

end

end A233015.P3251695918345278180

/-! ## A233015.P2502826603418900718

`A233018(A374005(n+1))`
-/

namespace A233015.P2502826603418900718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233018 (A374005 (n + 1)).toNat

end

end A233015.P2502826603418900718

/-!
# A233016: Number of nX6 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233016, there is no canonical definition to state claims against.
-/

/-! ## A233016.P15964811566801627774

`ceil(A222442(n+1)/2)`
-/

namespace A233016.P15964811566801627774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A222442 (n + 1) : ℚ) / 2⌉

end

end A233016.P15964811566801627774

/-! ## A233016.P9079997246733394449

`3*A198713(n+1)-1`
-/

namespace A233016.P9079997246733394449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A198713 (n + 1) - 1

end

end A233016.P9079997246733394449

/-! ## A233016.P5901990533214014240

`A233018(A374007(n+1))`
-/

namespace A233016.P5901990533214014240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233018 (A374007 (n + 1)).toNat

end

end A233016.P5901990533214014240

/-!
# A233017: Number of nX7 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233017, there is no canonical definition to state claims against.
-/

/-! ## A233017.P12483740269597505421

`ceil(A222443(n+1)/2)`
-/

namespace A233017.P12483740269597505421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A222443 (n + 1) : ℚ) / 2⌉

end

end A233017.P12483740269597505421

/-! ## A233017.P15305155779682571281

`3*A198714(n+1)-1`
-/

namespace A233017.P15305155779682571281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A198714 (n + 1) - 1

end

end A233017.P15305155779682571281

/-! ## A233017.P8776358741481215025

`A233018(A374008(n+1))`
-/

namespace A233017.P8776358741481215025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233018 (A374008 (n + 1)).toNat

end

end A233017.P8776358741481215025

/-!
# A233018: T(n,k)=Number of nXk 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233018, there is no canonical definition to state claims against.
-/

/-! ## A233018.P3739550222509999175

`ceil(A222444(1+n)/2)`
-/

namespace A233018.P3739550222509999175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A222444 (1 + n) : ℚ) / 2⌉

end

end A233018.P3739550222509999175

/-! ## A233018.P13512131391206387334

`round(A222444(n+1)/2)`
-/

namespace A233018.P13512131391206387334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A222444 (n + 1) : ℚ) / 2)

end

end A233018.P13512131391206387334

/-! ## A233018.P4698656426433482151

`A000463(A222444(n+1))`
-/

namespace A233018.P4698656426433482151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A222444 (n + 1)).toNat

end

end A233018.P4698656426433482151

/-! ## A233018.P16972490426953972742

`A004525(A222444(n+1)+1)`
-/

namespace A233018.P16972490426953972742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A222444 (n + 1) + 1).toNat

end

end A233018.P16972490426953972742

/-! ## A233018.P13407285344747222340

`A371170(A241130(n+1))`
-/

namespace A233018.P13407285344747222340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371170 (A241130 (n + 1)).toNat

end

end A233018.P13407285344747222340

/-!
# A233019: Number of n X n 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, vertically, diagonally or antidiagonally, and top left element zero.

The programs for A233019, there is no canonical definition to state claims against.
-/

/-! ## A233019.P16061140397798018130

`A233026(∑[4*n]+1)`
-/

namespace A233019.P16061140397798018130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233026 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A233019.P16061140397798018130

/-! ## A233019.P7842864111808121148

`record[gcd(A114327(n), A233026(n+1))]`
-/

namespace A233019.P7842864111808121148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A233026 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233019.P7842864111808121148

/-!
# A233020: Number of n X 2 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, vertically, diagonally or antidiagonally, and top left element zero.

The programs for A233020, the canonical program `A233020.P9075068120088020693` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A233020 has offset 1).

The definition of A233020 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 137 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A233020.P1150201263364954477

`ogf(3/(1-5x-2x^2))`
-/

namespace A233020.P1150201263364954477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3] [1, -5, -2] n

end

end A233020.P1150201263364954477

namespace A233020

/-- `ogf(3/(1-5x-2x^2))` -/
def P1150201263364954477.Spec : Prop :=
  ∀ n, P1150201263364954477.a n = A233020 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1150201263364954477.correct : P1150201263364954477.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A233020, Nat.add_sub_cancel, A233020.P1150201263364954477.a, A233020.P9075068120088020693.a, A015535, A015535.P17810689909325043644.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [3] [1, -5, -2] [1] [1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1] [1, -5, -2] [1] [1, -5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A233020

/-! ## A233020.P4914371495498903280

`5*a(n-1)+2*a(n-2)` with `a(0)=3, a(1)=15`
-/

namespace A233020.P4914371495498903280
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 15] fun n a =>
  5 * a (n - 1) + 2 * a (n - 2)

end

end A233020.P4914371495498903280

namespace A233020

/-- `5*a(n-1)+2*a(n-2)` -/
def P4914371495498903280.Spec : Prop :=
  ∀ n, (P4914371495498903280.a n : ℤ) = A233020 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4914371495498903280.correct : P4914371495498903280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A233020] [A233020.P4914371495498903280.a, A233020.P9075068120088020693.a] [A015535, A015535.P17810689909325043644.a]

end A233020

/-! ## A233020.P9075068120088020693

`3*A015535(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A233020

/-- `3*A015535(n+1)` -/
def P9075068120088020693.Spec : Prop :=
  ∀ n, P9075068120088020693.a n = A233020 (n + 1)

theorem P9075068120088020693.correct : P9075068120088020693.Spec := by
  intro n
  simp only [A233020, Nat.add_sub_cancel]

end A233020

/-! ## A233020.P8640000528556069673

`sqrt(3/11)*(((5+sqrt(33))/2)^(n+1)-((5-sqrt(33))/2)^(n+1))`
-/

namespace A233020.P8640000528556069673
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((3 : ℚ) / 11 : ℝ) * (((5 + Real.sqrt (33 : ℝ)) / 2) ^ (n + 1) - ((5 - Real.sqrt (33 : ℝ)) / 2) ^ (n + 1))

end

end A233020.P8640000528556069673

namespace A233020

/-- `sqrt(3/11)*(((5+sqrt(33))/2)^(n+1)-((5-sqrt(33))/2)^(n+1))` -/
def P8640000528556069673.Spec : Prop :=
  ∀ n, P8640000528556069673.a n = (A233020 (n + 1) : ℝ)

end A233020

/-! ## A233020.P15311570741004985289

`A100638(4*n+3)`
-/

namespace A233020.P15311570741004985289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100638 (4 * n + 3)

end

end A233020.P15311570741004985289

namespace A233020

/-- `A100638(4*n+3)` -/
def P15311570741004985289.Spec : Prop :=
  ∀ n, P15311570741004985289.a n = A233020 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15311570741004985289.correct : P15311570741004985289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A233020] [A233020.P15311570741004985289.a, A233020.P9075068120088020693.a] [A015535, A015535.P17810689909325043644.a, A100638, A100638.P14553309256473864981.a]

end A233020

/-! ## A233020.P11045329466015942988

`∑[3*Δ[A015535(n)]]`
-/

namespace A233020.P11045329466015942988
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015535 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A233020.P11045329466015942988

namespace A233020

/-- `∑[3*Δ[A015535(n)]]` -/
def P11045329466015942988.Spec : Prop :=
  ∀ n, P11045329466015942988.a n = A233020 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11045329466015942988.correct : P11045329466015942988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A233020] [A233020.P11045329466015942988.f2, A233020.P11045329466015942988.f1, A233020.P11045329466015942988.a, A233020.P9075068120088020693.a] [A015535, A015535.P17810689909325043644.a]

end A233020

/-! ## A233020.P5968054992258703398

`A124610(n)+2*A124610(n+1)`
-/

namespace A233020.P5968054992258703398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124610 n + 2 * A124610 (n + 1)

end

end A233020.P5968054992258703398

namespace A233020

/-- `A124610(n)+2*A124610(n+1)` -/
def P5968054992258703398.Spec : Prop :=
  ∀ n, P5968054992258703398.a n = A233020 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5968054992258703398.correct : P5968054992258703398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A233020] [A233020.P5968054992258703398.a, A233020.P9075068120088020693.a] [A015535, A015535.P17810689909325043644.a, A124610, A124610.P17013484124534335142.a]

end A233020

/-! ## A233020.P18213109240474066671

`Δ[A124610(n+1)/2]`
-/

namespace A233020.P18213109240474066671
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124610 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A233020.P18213109240474066671

namespace A233020

/-- `Δ[A124610(n+1)/2]` -/
def P18213109240474066671.Spec : Prop :=
  ∀ n, P18213109240474066671.a n = (A233020 (n + 1) : ℚ)

end A233020

/-! ## A233020.P14300207201497165786

`Δ[A015535(n+1)]-A124610(n+1)`
-/

namespace A233020.P14300207201497165786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015535 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A124610 (n + 1)

end

end A233020.P14300207201497165786

namespace A233020

/-- `Δ[A015535(n+1)]-A124610(n+1)` -/
def P14300207201497165786.Spec : Prop :=
  ∀ n, P14300207201497165786.a n = A233020 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14300207201497165786.correct : P14300207201497165786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A233020] [A233020.P14300207201497165786.f1, A233020.P14300207201497165786.a, A233020.P9075068120088020693.a] [A015535, A015535.P17810689909325043644.a, A124610, A124610.P17013484124534335142.a]

end A233020

/-! ## A233020.P8896589693828104757

`A327765(n+1)-(A124610(n+1)+A124610(n+1))`
-/

namespace A233020.P8896589693828104757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327765 (n + 1) - (A124610 (n + 1) + A124610 (n + 1))

end

end A233020.P8896589693828104757

namespace A233020

/-- `A327765(n+1)-(A124610(n+1)+A124610(n+1))` -/
def P8896589693828104757.Spec : Prop :=
  ∀ n, P8896589693828104757.a n = A233020 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8896589693828104757.correct : P8896589693828104757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A233020] [A233020.P8896589693828104757.a, A233020.P9075068120088020693.a] [A015535, A015535.P17810689909325043644.a, A124610, A124610.P17013484124534335142.a, A327765, A327765.P11346823717103686300.a]

end A233020

/-!
# A233021: Number of n X 3 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, vertically, diagonally or antidiagonally, and top left element zero.

The programs for A233021, there is no canonical definition to state claims against.
-/

/-! ## A233021.P1561464563551945949

`ogf((9-18x+3x^2)/(1-11x+5x^2+11x^3-2x^4))`
-/

namespace A233021.P1561464563551945949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -18, 3] [1, -11, 5, 11, -2] n

end

end A233021.P1561464563551945949

/-! ## A233021.P527567286629034909

`A233026(∑[n+2]+4)`
-/

namespace A233021.P527567286629034909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233026 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A233021.P527567286629034909

/-!
# A233022: Number of nX4 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, vertically, diagonally or antidiagonally, and top left element zero.

The programs for A233022, there is no canonical definition to state claims against.
-/

/-! ## A233022.P8887385512059449814

`ogf((27-186x-117x^2+914x^3+20x^4-469x^5+129x^6)/(1-23x+39x^2+265x^3-180x^4-655x^5+156x^6+127x^7-20x^8))`
-/

namespace A233022.P8887385512059449814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [27, -186, -117, 914, 20, -469, 129] [1, -23, 39, 265, -180, -655, 156, 127, -20] n

end

end A233022.P8887385512059449814

/-! ## A233022.P7340381950731767914

`A233026(A374004(n+1))`
-/

namespace A233022.P7340381950731767914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233026 (A374004 (n + 1)).toNat

end

end A233022.P7340381950731767914

/-! ## A233022.P769172166133285420

`A233026(A141214(n+1))`
-/

namespace A233022.P769172166133285420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233026 (A141214 (n + 1)).toNat

end

end A233022.P769172166133285420

/-!
# A233023: Number of nX5 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, vertically, diagonally or antidiagonally, and top left element zero.

The programs for A233023, there is no canonical definition to state claims against.
-/

/-! ## A233023.P16239149523362520040

`A233026(A374005(n+1))`
-/

namespace A233023.P16239149523362520040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233026 (A374005 (n + 1)).toNat

end

end A233023.P16239149523362520040

/-!
# A233024: Number of nX6 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, vertically, diagonally or antidiagonally, and top left element zero.

The programs for A233024, there is no canonical definition to state claims against.
-/

/-! ## A233024.P2999999552530784082

`A233026(∑[n+5]+16)`
-/

namespace A233024.P2999999552530784082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233026 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A233024.P2999999552530784082

/-!
# A233025: Number of nX7 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, vertically, diagonally or antidiagonally, and top left element zero.

The programs for A233025, there is no canonical definition to state claims against.
-/

/-! ## A233025.P1985313352087453702

`A233026(A374008(n+1))`
-/

namespace A233025.P1985313352087453702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233026 (A374008 (n + 1)).toNat

end

end A233025.P1985313352087453702

/-!
# A233026: T(n,k)=Number of nXk 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, vertically, diagonally or antidiagonally, and top left element zero.

The programs for A233026, there is no canonical definition to state claims against.
-/

/-! ## A233026.P16857522227262846251

`(A269194(n+1)-A269186(n+1))/4`
-/

namespace A233026.P16857522227262846251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269194 (n + 1) - A269186 (n + 1) : ℚ) / 4

end

end A233026.P16857522227262846251

/-! ## A233026.P16872102821637744271

`A000265(A269194(n+1)-A269186(n+1))`
-/

namespace A233026.P16872102821637744271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A269194 (n + 1) - A269186 (n + 1)).toNat

end

end A233026.P16872102821637744271

/-! ## A233026.P3366816615531184469

`A171435(A269194(n+1)-A269186(n+1))`
-/

namespace A233026.P3366816615531184469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A269194 (n + 1) - A269186 (n + 1)).toNat

end

end A233026.P3366816615531184469

/-! ## A233026.P1500902281315553024

`A060819(A269194(n+1)-A269186(n+1))`
-/

namespace A233026.P1500902281315553024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (A269194 (n + 1) - A269186 (n + 1)).toNat

end

end A233026.P1500902281315553024

/-! ## A233026.P18270798935482125716

`A065883(A269194(n+1)-A269186(n+1))`
-/

namespace A233026.P18270798935482125716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065883 (A269194 (n + 1) - A269186 (n + 1)).toNat

end

end A233026.P18270798935482125716

/-!
# A233027: a(n) is number of nonnegative integers not exceeding n which have no decimal digits occurring in n and respectively prime to n.

The programs for A233027, there is no canonical definition to state claims against.
-/

/-! ## A233027.P5591183322959233736

`A053737(and(A112851(n), A216688(n)))`
-/

namespace A233027.P5591183322959233736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (Int.land (A112851 n) (A216688 n)).toNat

end

end A233027.P5591183322959233736

/-! ## A233027.P9418187672922430412

`A001055(n+1)*A001221(A148273(n))`
-/

namespace A233027.P9418187672922430412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1) * A001221 (A148273 n).toNat

end

end A233027.P9418187672922430412

/-! ## A233027.P2406375474578475016

`A001221(A148273(n))*A326334(n+1)`
-/

namespace A233027.P2406375474578475016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A148273 n).toNat * A326334 (n + 1)

end

end A233027.P2406375474578475016

/-! ## A233027.P8658746162014108545

`A214662(n+2)%A006530(A163087(n))`
-/

namespace A233027.P8658746162014108545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A214662 (n + 2)) (A006530 (A163087 n).toNat)

end

end A233027.P8658746162014108545

/-! ## A233027.P6638412870676589467

`A001221(A000105(n+1))*A304465(n+1)`
-/

namespace A233027.P6638412870676589467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A000105 (n + 1)).toNat * A304465 (n + 1)

end

end A233027.P6638412870676589467

/-!
# A233028: Number of (n+1)X(1+1) 0..3 arrays with row and column sums nondecreasing, and no adjacent elements equal.

The programs for A233028, there is no canonical definition to state claims against.
-/

/-! ## A233028.P5010800753405733185

`A233031(∑[n]+1)`
-/

namespace A233028.P5010800753405733185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233031 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A233028.P5010800753405733185

/-! ## A233028.P4027926299081704181

`record[A233031(A114091(n+1))]`
-/

namespace A233028.P4027926299081704181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233031 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233028.P4027926299081704181

/-! ## A233028.P17035945256295874196

`record[A010054(n)*A233031(n+1)]`
-/

namespace A233028.P17035945256295874196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A233031 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233028.P17035945256295874196

/-! ## A233028.P6923953008010506711

`record[A233031(n+1)/A009963(n)]`
-/

namespace A233028.P6923953008010506711
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233031 (n + 1) : ℚ) / (A009963 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233028.P6923953008010506711

/-!
# A233029: Number of (n+1)X(2+1) 0..3 arrays with row and column sums nondecreasing, and no adjacent elements equal.

The programs for A233029, there is no canonical definition to state claims against.
-/

/-! ## A233029.P10627451153485641453

`A233031(∑[n+1]+2)`
-/

namespace A233029.P10627451153485641453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233031 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A233029.P10627451153485641453

/-! ## A233029.P2232275722466849935

`record[A233031(A114091(n+1)+1)]`
-/

namespace A233029.P2232275722466849935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233031 (A114091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233029.P2232275722466849935

/-! ## A233029.P8713200220608822960

`record[A010054(n)*A233031(n+2)]`
-/

namespace A233029.P8713200220608822960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A233031 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233029.P8713200220608822960

/-! ## A233029.P9097850282268430216

`record[A233031(A133263(∏{e}[n+1, #]))]`
-/

namespace A233029.P9097850282268430216
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233031 (A133263 (∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233029.P9097850282268430216

/-! ## A233029.P10228315195203665578

`record[A233031(A133263(val(n+1, 2)+1))]`
-/

namespace A233029.P10228315195203665578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233031 (A133263 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233029.P10228315195203665578

/-!
# A233030: Number of (n+1)X(3+1) 0..3 arrays with row and column sums nondecreasing, and no adjacent elements equal.

The programs for A233030, there is no canonical definition to state claims against.
-/

/-! ## A233030.P11379538886473865681

`A233031(∑[n+2]+4)`
-/

namespace A233030.P11379538886473865681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233031 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A233030.P11379538886473865681

/-!
# A233032: Numbers k such that the equation x + (sum of digits of x) = 10^k has two solutions.

The programs for A233032, there is no canonical definition to state claims against.
-/

/-! ## A233032.P10694285284727799149

`∑[11-((A250219(2*(n+1))-4)%4)%3]`
-/

namespace A233032.P10694285284727799149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 - Int.tmod (Int.tmod (A250219 (2 * (n + 1)) - 4) 4) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A233032.P10694285284727799149

/-! ## A233032.P18224646083735967129

`∑[A317244((n+1)*(∏{digits}[n+1, floor(#/10)+10]-(n+1)))]+1`
-/

namespace A233032.P18224646083735967129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317244 ((n + 1 : ℤ) * (((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => ⌊(x : ℚ) / 10⌋ + 10).prod - (n + 1 : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A233032.P18224646083735967129

/-! ## A233032.P5113299287640178064

`∑[A138751(A005135(3*n)+6)]+1`
-/

namespace A233032.P5113299287640178064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138751 (A005135 (3 * n) + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A233032.P5113299287640178064

/-! ## A233032.P5887135342468271940

`∑[A254046(A294500(∏{p}[n+1, #]))+10]`
-/

namespace A233032.P5887135342468271940
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254046 (A294500 (∏ p ∈ Nat.primeFactors (f2 n), p)).toNat + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A233032.P5887135342468271940

/-! ## A233032.P16384230822955381122

`∑[A091009(A323655(2*n)+1)+12]-n`
-/

namespace A233032.P16384230822955381122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091009 (A323655 (2 * n) + 1).toNat + 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A233032.P16384230822955381122

/-!
# A233034: Expansion of (f(-x^2) / phi(-x^3))^2 in powers of x where phi(), f() are Ramanujan theta functions.

The programs for A233034, there is no canonical definition to state claims against.
-/

/-! ## A233034.P3622911396481051026

`A092848(2*n)`
-/

namespace A233034.P3622911396481051026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092848 (2 * n)

end

end A233034.P3622911396481051026

/-! ## A233034.P10299822928156473444

`A128111(2*n)`
-/

namespace A233034.P10299822928156473444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128111 (2 * n)

end

end A233034.P10299822928156473444

/-! ## A233034.P6144004525865087974

`A182057(4*n)`
-/

namespace A233034.P6144004525865087974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182057 (4 * n)

end

end A233034.P6144004525865087974

/-! ## A233034.P1652108103220532886

`A062242(4*n+1)`
-/

namespace A233034.P1652108103220532886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062242 (4 * n + 1)

end

end A233034.P1652108103220532886

/-! ## A233034.P6377866681497177774

`A182056(4*n+1)`
-/

namespace A233034.P6377866681497177774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182056 (4 * n + 1)

end

end A233034.P6377866681497177774

/-! ## A233034.P14867816673013322527

`-A062244(4*n+1)`
-/

namespace A233034.P14867816673013322527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A062244 (4 * n + 1)

end

end A233034.P14867816673013322527

/-! ## A233034.P13200294317034723937

`A139032(6*n+1)`
-/

namespace A233034.P13200294317034723937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139032 (6 * n + 1)

end

end A233034.P13200294317034723937

/-! ## A233034.P13523479472931664920

`A164615(6*n+1)`
-/

namespace A233034.P13523479472931664920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164615 (6 * n + 1)

end

end A233034.P13523479472931664920

/-! ## A233034.P2610339178109402182

`A128143(12*n+2)`
-/

namespace A233034.P2610339178109402182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128143 (12 * n + 2)

end

end A233034.P2610339178109402182

/-! ## A233034.P15938037348631470569

`A128145(12*n+2)`
-/

namespace A233034.P15938037348631470569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128145 (12 * n + 2)

end

end A233034.P15938037348631470569

/-! ## A233034.P14503175292890194986

`A182036(3*n+1)`
-/

namespace A233034.P14503175292890194986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182036 (3 * n + 1)

end

end A233034.P14503175292890194986

/-!
# A233035: a(n) = n * floor(n/4).

The programs for A233035, the canonical program `A233035.P14288624045752954315` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A233035 has offset 1).

The definition of A233035 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*floor((n+1)/4)` (program `A233035.P14288624045752954315`, by `A233035.P14288624045752954315.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A233035.P14288624045752954315

`(n+1)*floor((n+1)/4)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A233035

/-- `(n+1)*floor((n+1)/4)` -/
def P14288624045752954315.Spec : Prop :=
  ∀ n, P14288624045752954315.a n = A233035 (n + 1)

theorem P14288624045752954315.correct : P14288624045752954315.Spec := by
  intro n
  simp only [A233035, Nat.add_sub_cancel]

end A233035

/-! ## A233035.P14493387577152261219

`((n+1)²-(n+1)*(n+1)%4)/4`
-/

namespace A233035.P14493387577152261219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) - (((n + 1) * ((n + 1) % 4) : ℕ) : ℤ) : ℚ) / 4

end

end A233035.P14493387577152261219

namespace A233035

/-- `((n+1)²-(n+1)*(n+1)%4)/4` -/
def P14493387577152261219.Spec : Prop :=
  ∀ n, P14493387577152261219.a n = (A233035 (n + 1) : ℚ)

end A233035

/-! ## A233035.P7325059698908418338

`ogf((4x^3+x^4+x^5+x^6+x^7)/(1-x-2x^4+2x^5+x^8-x^9))`
-/

namespace A233035.P7325059698908418338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 4, 1, 1, 1, 1] [1, -1, 0, 0, -2, 2, 0, 0, 1, -1] n

end

end A233035.P7325059698908418338

namespace A233035

/-- `ogf((4x^3+x^4+x^5+x^6+x^7)/(1-x-2x^4+2x^5+x^8-x^9))` -/
def P7325059698908418338.Spec : Prop :=
  ∀ n, P7325059698908418338.a n = A233035 (n + 1)

end A233035

/-! ## A233035.P1590711312053456443

`(1+n)*∑[char[or(3, n)]]`
-/

namespace A233035.P1590711312053456443
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233035.P1590711312053456443

namespace A233035

/-- `(1+n)*∑[char[or(3, n)]]` -/
def P1590711312053456443.Spec : Prop :=
  ∀ n, (P1590711312053456443.a n : ℤ) = A233035 (n + 1)

end A233035

/-! ## A233035.P18203261234058220585

`(n+1)*fp[or(3, n)]/4`
-/

namespace A233035.P18203261234058220585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℚ) / 4

end

end A233035.P18203261234058220585

namespace A233035

/-- `(n+1)*fp[or(3, n)]/4` -/
def P18203261234058220585.Spec : Prop :=
  ∀ n, P18203261234058220585.a n = (A233035 (n + 1) : ℚ)

end A233035

/-! ## A233035.P11523201108249299610

`(n+1)*fp[xor(3, n)]/4`
-/

namespace A233035.P11523201108249299610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℚ) / 4

end

end A233035.P11523201108249299610

namespace A233035

/-- `(n+1)*fp[xor(3, n)]/4` -/
def P11523201108249299610.Spec : Prop :=
  ∀ n, P11523201108249299610.a n = (A233035 (n + 1) : ℚ)

end A233035

/-! ## A233035.P17278961593701822414

`(n+1)*and(n+1, -4)/4`
-/

namespace A233035.P17278961593701822414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * Int.land (n + 1 : ℤ) (-4) : ℚ) / 4

end

end A233035.P17278961593701822414

namespace A233035

/-- `(n+1)*and(n+1, -4)/4` -/
def P17278961593701822414.Spec : Prop :=
  ∀ n, P17278961593701822414.a n = (A233035 (n + 1) : ℚ)

end A233035

/-! ## A233035.P14885680400619268748

`(n+1)*∑[and(2, n^3)]/2`
-/

namespace A233035.P14885680400619268748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (n ^ 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℚ) / 2

end

end A233035.P14885680400619268748

namespace A233035

/-- `(n+1)*∑[and(2, n^3)]/2` -/
def P14885680400619268748.Spec : Prop :=
  ∀ n, P14885680400619268748.a n = (A233035 (n + 1) : ℚ)

end A233035

/-! ## A233035.P8603500187695102919

`floor(floor((n+1)/4)/acot(n+1))`
-/

namespace A233035.P8603500187695102919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(n + 1 : ℚ) / 4⌋ : ℝ) / SequenceMachineLib.acot (n + 1 : ℝ)⌋

end

end A233035.P8603500187695102919

namespace A233035

/-- `floor(floor((n+1)/4)/acot(n+1))` -/
def P8603500187695102919.Spec : Prop :=
  ∀ n, P8603500187695102919.a n = A233035 (n + 1)

end A233035

/-! ## A233035.P3709312799583133071

`(n+1)*(or(3, n+1)-3)/4`
-/

namespace A233035.P3709312799583133071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((Nat.lor 3 (n + 1) : ℤ) - 3) : ℚ) / 4

end

end A233035.P3709312799583133071

namespace A233035

/-- `(n+1)*(or(3, n+1)-3)/4` -/
def P3709312799583133071.Spec : Prop :=
  ∀ n, P3709312799583133071.a n = (A233035 (n + 1) : ℚ)

end A233035

/-! ## A233035.P10459536897288971684

`(n+1)*∑[a(n-4)²]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A233035.P10459536897288971684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 1] fun n f1 =>
  f1 (n - 4) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233035.P10459536897288971684

namespace A233035

/-- `(n+1)*∑[a(n-4)²]` -/
def P10459536897288971684.Spec : Prop :=
  ∀ n, (P10459536897288971684.a n : ℤ) = A233035 (n + 1)

end A233035

/-! ## A233035.P8975074902231052515

`(n+1)*∑[floor(a(n-4))]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A233035.P8975074902231052515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 1] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233035.P8975074902231052515

namespace A233035

/-- `(n+1)*∑[floor(a(n-4))]` -/
def P8975074902231052515.Spec : Prop :=
  ∀ n, (P8975074902231052515.a n : ℤ) = A233035 (n + 1)

end A233035

/-! ## A233035.P10478856545570943563

`lcm(n+1, (n+1)*round((n-1)/4))`
-/

namespace A233035.P10478856545570943563
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) ((n + 1 : ℤ) * SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 4))

end

end A233035.P10478856545570943563

namespace A233035

/-- `lcm(n+1, (n+1)*round((n-1)/4))` -/
def P10478856545570943563.Spec : Prop :=
  ∀ n, (P10478856545570943563.a n : ℤ) = A233035 (n + 1)

end A233035

/-! ## A233035.P1351117692805585976

`(n+1)*∑[a(n-4)^3]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A233035.P1351117692805585976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 1] fun n f1 =>
  f1 (n - 4) ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233035.P1351117692805585976

namespace A233035

/-- `(n+1)*∑[a(n-4)^3]` -/
def P1351117692805585976.Spec : Prop :=
  ∀ n, (P1351117692805585976.a n : ℤ) = A233035 (n + 1)

end A233035

/-! ## A233035.P7536081135685575500

`(n+1)*A122461(n+1)/2`
-/

namespace A233035.P7536081135685575500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A122461 (n + 1) : ℚ) / 2

end

end A233035.P7536081135685575500

namespace A233035

/-- `(n+1)*A122461(n+1)/2` -/
def P7536081135685575500.Spec : Prop :=
  ∀ n, P7536081135685575500.a n = (A233035 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7536081135685575500.correct : P7536081135685575500.Spec := by
  intro n
  simp only [A233035, Nat.add_sub_cancel, A233035.P7536081135685575500.a, A233035.P14288624045752954315.a, A122461, A122461.P3987586547876267003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A233035

/-! ## A233035.P2034731590605631339

`∑[Δ[n*(A002265(n)+1)]-1]`
-/

namespace A233035.P2034731590605631339
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A002265 n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A233035.P2034731590605631339

namespace A233035

/-- `∑[Δ[n*(A002265(n)+1)]-1]` -/
def P2034731590605631339.Spec : Prop :=
  ∀ n, P2034731590605631339.a n = A233035 (n + 1)

end A233035

/-! ## A233035.P5198209505202190021

`(n+1)*(A002265(n+1)+1)-n-1`
-/

namespace A233035.P5198209505202190021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A002265 (n + 1) + 1) - (n : ℤ) - 1

end

end A233035.P5198209505202190021

namespace A233035

/-- `(n+1)*(A002265(n+1)+1)-n-1` -/
def P5198209505202190021.Spec : Prop :=
  ∀ n, P5198209505202190021.a n = A233035 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5198209505202190021.correct : P5198209505202190021.Spec := by
  intro n
  simp only [A233035, Nat.add_sub_cancel, A233035.P5198209505202190021.a, A233035.P14288624045752954315.a, A002265, A002265.P2157561802369677908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A233035

/-! ## A233035.P2366939878064638896

`(n+1)*A002265(n+5)-(n+1)`
-/

namespace A233035.P2366939878064638896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A002265 (n + 5) - (n + 1 : ℤ)

end

end A233035.P2366939878064638896

namespace A233035

/-- `(n+1)*A002265(n+5)-(n+1)` -/
def P2366939878064638896.Spec : Prop :=
  ∀ n, P2366939878064638896.a n = A233035 (n + 1)

end A233035

/-! ## A233035.P17013718755943596096

`A118729(A047425(n+2))`
-/

namespace A233035.P17013718755943596096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118729 (A047425 (n + 2)).toNat

end

end A233035.P17013718755943596096

namespace A233035

/-- `A118729(A047425(n+2))` -/
def P17013718755943596096.Spec : Prop :=
  ∀ n, P17013718755943596096.a n = A233035 (n + 1)

end A233035

/-! ## A233035.P9949231908490165864

`A008736(A103127(n+1))`
-/

namespace A233035.P9949231908490165864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008736 (A103127 (n + 1)).toNat

end

end A233035.P9949231908490165864

namespace A233035

/-- `A008736(A103127(n+1))` -/
def P9949231908490165864.Spec : Prop :=
  ∀ n, P9949231908490165864.a n = A233035 (n + 1)

end A233035

/-!
# A233036: The maximum number of I-tetrominoes that can be packed into an n X n array of squares when rotation is allowed.

The programs for A233036, the canonical program `A233036.P12669782294145368033` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A233036 has offset 1).

The definition of A233036 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A233036.P12669782294145368033

`ogf((4x^3-2x^4+2x^6-4x^7+2x^8)/(1-2x+x^2-x^4+2x^5-x^6))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A233036

/-- `ogf((4x^3-2x^4+2x^6-4x^7+2x^8)/(1-2x+x^2-x^4+2x^5-x^6))` -/
def P12669782294145368033.Spec : Prop :=
  ∀ n, P12669782294145368033.a n = A233036 (n + 1)

theorem P12669782294145368033.correct : P12669782294145368033.Spec := by
  intro n
  simp only [A233036, Nat.add_sub_cancel]

end A233036

/-! ## A233036.P10324316661169237910

`floor((∑[2*n]-a(n-2))/3)` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A233036.P10324316661169237910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 2) : ℚ) / 3⌋

end

end A233036.P10324316661169237910

namespace A233036

/-- `floor((∑[2*n]-a(n-2))/3)` -/
def P10324316661169237910.Spec : Prop :=
  ∀ n, P10324316661169237910.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P569561181648300758

`and(A182531(n+1)+1, A182531(n+1))`
-/

namespace A233036.P569561181648300758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A182531 (n + 1) + 1) (A182531 (n + 1))

end

end A233036.P569561181648300758

namespace A233036

/-- `and(A182531(n+1)+1, A182531(n+1))` -/
def P569561181648300758.Spec : Prop :=
  ∀ n, P569561181648300758.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P3002811496602085582

`A182568((n+3)%(2*n+1))`
-/

namespace A233036.P3002811496602085582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182568 ((n + 3) % (2 * n + 1))

end

end A233036.P3002811496602085582

namespace A233036

/-- `A182568((n+3)%(2*n+1))` -/
def P3002811496602085582.Spec : Prop :=
  ∀ n, P3002811496602085582.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P11422820165557528090

`A008819(A005408(n))%A026007(n)`
-/

namespace A233036.P11422820165557528090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008819 (A005408 n).toNat) (A026007 n)

end

end A233036.P11422820165557528090

namespace A233036

/-- `A008819(A005408(n))%A026007(n)` -/
def P11422820165557528090.Spec : Prop :=
  ∀ n, P11422820165557528090.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P11292953554401513614

`A182531(n+1)-A135481(A182531(n+1))`
-/

namespace A233036.P11292953554401513614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182531 (n + 1) - A135481 (A182531 (n + 1)).toNat

end

end A233036.P11292953554401513614

namespace A233036

/-- `A182531(n+1)-A135481(A182531(n+1))` -/
def P11292953554401513614.Spec : Prop :=
  ∀ n, P11292953554401513614.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P3866266144583681245

`A073759(n+1)+A073759(A217123(n+1)-A073759(n+1))`
-/

namespace A233036.P3866266144583681245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073759 (n + 1) + A073759 (A217123 (n + 1) - A073759 (n + 1)).toNat

end

end A233036.P3866266144583681245

namespace A233036

/-- `A073759(n+1)+A073759(A217123(n+1)-A073759(n+1))` -/
def P3866266144583681245.Spec : Prop :=
  ∀ n, P3866266144583681245.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P17910202669700986761

`filter[A182568(n+2), A267621(#)]`
-/

namespace A233036.P17910202669700986761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182568 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267621 (f1 j).toNat = 1) n)

end

end A233036.P17910202669700986761

namespace A233036

/-- `filter[A182568(n+2), A267621(#)]` -/
def P17910202669700986761.Spec : Prop :=
  ∀ n, P17910202669700986761.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P11860505213918831635

`filter[A182568(n+2), A267919(#)]`
-/

namespace A233036.P11860505213918831635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182568 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267919 (f1 j).toNat = 1) n)

end

end A233036.P11860505213918831635

namespace A233036

/-- `filter[A182568(n+2), A267919(#)]` -/
def P11860505213918831635.Spec : Prop :=
  ∀ n, P11860505213918831635.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P913093285921633332

`A073759(A217123(n+1))`
-/

namespace A233036.P913093285921633332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073759 (A217123 (n + 1)).toNat

end

end A233036.P913093285921633332

namespace A233036

/-- `A073759(A217123(n+1))` -/
def P913093285921633332.Spec : Prop :=
  ∀ n, P913093285921633332.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P10429359737291182987

`filter[A182568(n+2), A267043(#)]`
-/

namespace A233036.P10429359737291182987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182568 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A233036.P10429359737291182987

namespace A233036

/-- `filter[A182568(n+2), A267043(#)]` -/
def P10429359737291182987.Spec : Prop :=
  ∀ n, P10429359737291182987.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P16929653484411825709

`A129760(A181385(n)+A008619(n))`
-/

namespace A233036.P16929653484411825709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129760 (A181385 n + A008619 n).toNat

end

end A233036.P16929653484411825709

namespace A233036

/-- `A129760(A181385(n)+A008619(n))` -/
def P16929653484411825709.Spec : Prop :=
  ∀ n, P16929653484411825709.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P4141879204298359328

`A182568(n+3)%A000041(A182568(n+3))`
-/

namespace A233036.P4141879204298359328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182568 (n + 3)) (A000041 (A182568 (n + 3)).toNat)

end

end A233036.P4141879204298359328

namespace A233036

/-- `A182568(n+3)%A000041(A182568(n+3))` -/
def P4141879204298359328.Spec : Prop :=
  ∀ n, P4141879204298359328.a n = A233036 (n + 1)

end A233036

/-! ## A233036.P4021227369771043663

`A182568(n+3)%∑[A182530(n)]`
-/

namespace A233036.P4021227369771043663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182530 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182568 (n + 3)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233036.P4021227369771043663

namespace A233036

/-- `A182568(n+3)%∑[A182530(n)]` -/
def P4021227369771043663.Spec : Prop :=
  ∀ n, P4021227369771043663.a n = A233036 (n + 1)

end A233036

/-!
# A233037: Expansion of 3 * q^(1/3) * phi(q) * psi(q^6) / c(q) in powers of x where phi(), psi() are Ramanujan theta functions and c() is a cubic AGM theta function.

The programs for A233037, there is no canonical definition to state claims against.
-/

/-! ## A233037.P13496505628356109984

`A132179(Δ[n²])`
-/

namespace A233037.P13496505628356109984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132179 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A233037.P13496505628356109984

/-! ## A233037.P6476665751175528922

`-A254525(2*n+1)`
-/

namespace A233037.P6476665751175528922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A254525 (2 * n + 1)

end

end A233037.P6476665751175528922

/-! ## A233037.P2667623986896709396

`A062242(2+4*n)`
-/

namespace A233037.P2667623986896709396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062242 (2 + 4 * n)

end

end A233037.P2667623986896709396

/-! ## A233037.P5891997350683791625

`A062244(4*n+2)`
-/

namespace A233037.P5891997350683791625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062244 (4 * n + 2)

end

end A233037.P5891997350683791625

/-! ## A233037.P953753933610730977

`A132301(4*n+2)`
-/

namespace A233037.P953753933610730977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132301 (4 * n + 2)

end

end A233037.P953753933610730977

/-! ## A233037.P6938990330325078022

`A263526(4*n+2)`
-/

namespace A233037.P6938990330325078022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263526 (4 * n + 2)

end

end A233037.P6938990330325078022

/-! ## A233037.P7523296802556865551

`A182057(4*(n+1)-3)`
-/

namespace A233037.P7523296802556865551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182057 (4 * (n + 1) - 3)

end

end A233037.P7523296802556865551

/-! ## A233037.P12406259881191817983

`A182036(6*n+3)`
-/

namespace A233037.P12406259881191817983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182036 (6 * n + 3)

end

end A233037.P12406259881191817983

/-! ## A233037.P11057359380672206261

`A132302(2*n)-(A254525(2*n+1)+A254346(2*n))`
-/

namespace A233037.P11057359380672206261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132302 (2 * n) - (A254525 (2 * n + 1) + A254346 (2 * n))

end

end A233037.P11057359380672206261

/-!
# A233038: Primes p in prime septuplets (p, p+2, p+8, p+12, p+14, p+18, p+20) at the end of the maximal gaps in A201251.

The programs for A233038, there is no canonical definition to state claims against.
-/

/-! ## A233038.P16574377343420853406

`A201252(n+1)+A201251(n+1)`
-/

namespace A233038.P16574377343420853406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201252 (n + 1) + A201251 (n + 1)

end

end A233038.P16574377343420853406

/-! ## A233038.P3538157442478373510

`A201252(n+1)+record[Δ[A022010(n+1)]]`
-/

namespace A233038.P3538157442478373510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201252 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233038.P3538157442478373510

/-! ## A233038.P9008188443242321353

`A201252(n+1)+record[A022010(n+2)-A022010(n+1)]`
-/

namespace A233038.P9008188443242321353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022010 (n + 2) - A022010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201252 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233038.P9008188443242321353

/-!
# A233039: Larger member of primitive friendly pairs ordered by smallest maximal element.

The programs for A233039, there is no canonical definition to state claims against.
-/

/-! ## A233039.P8663233154607746765

`A050973(A263118(1+n))`
-/

namespace A233039.P8663233154607746765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050973 (A263118 (1 + n)).toNat

end

end A233039.P8663233154607746765

/-!
# A233040: Prime(n), where n is such that (1 + Sum_{i=1..n} prime(i)^7) / n is an integer.

The programs for A233040, there is no canonical definition to state claims against.
-/

/-! ## A233040.P15034478776981055180

`A000040(A128171(n+1))`
-/

namespace A233040.P15034478776981055180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A128171 (n + 1)).toNat

end

end A233040.P15034478776981055180

/-! ## A233040.P13058384876939857712

`A008578(A128171(n+1)+1)`
-/

namespace A233040.P13058384876939857712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A128171 (n + 1) + 1).toNat

end

end A233040.P13058384876939857712

/-! ## A233040.P8916040565525407740

`A182986(A128171(n+1)+1)`
-/

namespace A233040.P8916040565525407740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A128171 (n + 1) + 1).toNat

end

end A233040.P8916040565525407740

/-! ## A233040.P12480363260970834573

`A158611(A128171(n+1)+2)`
-/

namespace A233040.P12480363260970834573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A128171 (n + 1) + 2).toNat

end

end A233040.P12480363260970834573

/-! ## A233040.P11728269718604058212

`∑{d}[A128171(n+1), A007444(#)]`
-/

namespace A233040.P11728269718604058212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128171 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A233040.P11728269718604058212

/-!
# A233041: Prime(n), where n is such that (1 + Sum_{i=1..n} prime(i)^6) / n is an integer.

The programs for A233041, there is no canonical definition to state claims against.
-/

/-! ## A233041.P15143585968137686750

`A000040(A128170(1+n))`
-/

namespace A233041.P15143585968137686750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A128170 (1 + n)).toNat

end

end A233041.P15143585968137686750

/-! ## A233041.P2870953815476904992

`A008578(A128170(1+n)+1)`
-/

namespace A233041.P2870953815476904992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A128170 (1 + n) + 1).toNat

end

end A233041.P2870953815476904992

/-! ## A233041.P654651020322118358

`A182986(A128170(n+1)+1)`
-/

namespace A233041.P654651020322118358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A128170 (n + 1) + 1).toNat

end

end A233041.P654651020322118358

/-! ## A233041.P15674059481352102201

`A158611(A128170(1+n)+2)`
-/

namespace A233041.P15674059481352102201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A128170 (1 + n) + 2).toNat

end

end A233041.P15674059481352102201

/-! ## A233041.P12599331287431262819

`∑{d}[A128170(n+1), A007444(#)]`
-/

namespace A233041.P12599331287431262819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128170 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A233041.P12599331287431262819

/-! ## A233041.P15222416344254445288

`A006005(A128170(n+1))+A000007(n)`
-/

namespace A233041.P15222416344254445288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A128170 (n + 1)).toNat + A000007 n

end

end A233041.P15222416344254445288

/-!
# A233042: Prime(k), where k is such that (1 + Sum_{j=1..k} prime(j)^9) / k is an integer.

The programs for A233042, there is no canonical definition to state claims against.
-/

/-! ## A233042.P15982402318483799537

`A000040(A232964(n+1))`
-/

namespace A233042.P15982402318483799537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A232964 (n + 1)).toNat

end

end A233042.P15982402318483799537

/-! ## A233042.P6755865223434923263

`A008578(A232964(n+1)+1)`
-/

namespace A233042.P6755865223434923263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A232964 (n + 1) + 1).toNat

end

end A233042.P6755865223434923263

/-! ## A233042.P10965964849661009494

`A182986(A232964(n+1)+1)`
-/

namespace A233042.P10965964849661009494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A232964 (n + 1) + 1).toNat

end

end A233042.P10965964849661009494

/-! ## A233042.P8382845844104168182

`A158611(A232964(n+1)+2)`
-/

namespace A233042.P8382845844104168182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A232964 (n + 1) + 2).toNat

end

end A233042.P8382845844104168182

/-! ## A233042.P9578263687268051371

`∑{d}[A232964(n+1), A007444(#)]`
-/

namespace A233042.P9578263687268051371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232964 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A233042.P9578263687268051371

/-!
# A233043: Prime(n), where n is such that (1+sum_{i=1..n} prime(i)^14) / n is an integer.

The programs for A233043, there is no canonical definition to state claims against.
-/

/-! ## A233043.P14404036693600894678

`A000040(A232966(n+1))`
-/

namespace A233043.P14404036693600894678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A232966 (n + 1)).toNat

end

end A233043.P14404036693600894678

/-! ## A233043.P14170294156419312874

`A008578(A232966(n+1)+1)`
-/

namespace A233043.P14170294156419312874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A232966 (n + 1) + 1).toNat

end

end A233043.P14170294156419312874

/-! ## A233043.P376943945756186381

`A182986(A232966(n+1)+1)`
-/

namespace A233043.P376943945756186381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A232966 (n + 1) + 1).toNat

end

end A233043.P376943945756186381

/-! ## A233043.P5759759325770380218

`A158611(A232966(n+1)+2)`
-/

namespace A233043.P5759759325770380218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A232966 (n + 1) + 2).toNat

end

end A233043.P5759759325770380218

/-! ## A233043.P2198406492473401587

`A207790(2*A232966(n+1))`
-/

namespace A233043.P2198406492473401587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207790 (2 * A232966 (n + 1)).toNat

end

end A233043.P2198406492473401587

/-!
# A233046: Number of (n+1)X(1+1) 0..2 arrays x(i,j) with row sums sum{j*x(i,j), j=1..1+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..n+1} nondecreasing.

The programs for A233046, there is no canonical definition to state claims against.
-/

/-! ## A233046.P11927249254467546002

`A233049(∑[n+1])`
-/

namespace A233046.P11927249254467546002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233049 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233046.P11927249254467546002

/-! ## A233046.P12740687371188291108

`record[A233049(A130270(n+1))]`
-/

namespace A233046.P12740687371188291108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233049 (A130270 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233046.P12740687371188291108

/-! ## A233046.P4007460558096438574

`record[A233049(A359279(n+1))]`
-/

namespace A233046.P4007460558096438574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233049 (A359279 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233046.P4007460558096438574

/-! ## A233046.P6600379619509098136

`record[A023531(n)*A233049(n+1)]`
-/

namespace A233046.P6600379619509098136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A233049 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233046.P6600379619509098136

/-!
# A233047: Number of (n+1)X(2+1) 0..2 arrays x(i,j) with row sums sum{j*x(i,j), j=1..2+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..n+1} nondecreasing.

The programs for A233047, there is no canonical definition to state claims against.
-/

/-! ## A233047.P3884231594574126048

`A233049(∑[n+2])`
-/

namespace A233047.P3884231594574126048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233049 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233047.P3884231594574126048

/-!
# A233048: Number of (n+1)X(3+1) 0..2 arrays x(i,j) with row sums sum{j*x(i,j), j=1..3+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..n+1} nondecreasing.

The programs for A233048, there is no canonical definition to state claims against.
-/

/-! ## A233048.P8541034984471002070

`A233049(∑[n+3]+1)`
-/

namespace A233048.P8541034984471002070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233049 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A233048.P8541034984471002070

/-!
# A233050: Number of (1+1)X(n+1) 0..2 arrays x(i,j) with row sums sum{j*x(i,j), j=1..n+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..1+1} nondecreasing.

The programs for A233050, there is no canonical definition to state claims against.
-/

/-! ## A233050.P16202585076546962146

`A233049(∑[n]+1)`
-/

namespace A233050.P16202585076546962146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233049 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A233050.P16202585076546962146

/-! ## A233050.P878305605613605589

`record[A010054(n)*A233049(n+1)]`
-/

namespace A233050.P878305605613605589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A233049 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233050.P878305605613605589

/-!
# A233051: Number of (2+1)X(n+1) 0..2 arrays x(i,j) with row sums sum{j*x(i,j), j=1..n+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..2+1} nondecreasing.

The programs for A233051, there is no canonical definition to state claims against.
-/

/-! ## A233051.P5115973345112051492

`A233049(∑[n+1]+2)`
-/

namespace A233051.P5115973345112051492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233049 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A233051.P5115973345112051492

/-! ## A233051.P3564980407576524020

`record[A233049(n+3)/A114154(n)]`
-/

namespace A233051.P3564980407576524020
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233049 (n + 3) : ℚ) / (A114154 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233051.P3564980407576524020

/-!
# A233052: Number of (3+1) X (n+1) 0..2 arrays x(i,j) with row sums sum{j*x(i,j), j=1..n+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..3+1} nondecreasing.

The programs for A233052, there is no canonical definition to state claims against.
-/

/-! ## A233052.P13383016728898884761

`A233049(∑[n+2]+4)`
-/

namespace A233052.P13383016728898884761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233049 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A233052.P13383016728898884761

/-!
# A233053: Number of (n+1)X(1+1) 0..3 arrays x(i,j) with row sums sum{j*x(i,j), j=1..1+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..n+1} nondecreasing.

The programs for A233053, there is no canonical definition to state claims against.
-/

/-! ## A233053.P6396321233062187536

`A233055(∑[1+n])`
-/

namespace A233053.P6396321233062187536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233055 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233053.P6396321233062187536

/-! ## A233053.P11467728944609636480

`record[A233055(A106255(n+1))]`
-/

namespace A233053.P11467728944609636480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233055 (A106255 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233053.P11467728944609636480

/-! ## A233053.P11948915091125117918

`record[A233055(A115364(n+1))]`
-/

namespace A233053.P11948915091125117918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233055 (A115364 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233053.P11948915091125117918

/-!
# A233054: Number of (n+1)X(2+1) 0..3 arrays x(i,j) with row sums sum{j*x(i,j), j=1..2+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..n+1} nondecreasing.

The programs for A233054, there is no canonical definition to state claims against.
-/

/-! ## A233054.P11360514184366137629

`A233055(∑[2+n])`
-/

namespace A233054.P11360514184366137629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233055 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233054.P11360514184366137629

/-!
# A233056: Number of (1+1)X(n+1) 0..3 arrays x(i,j) with row sums sum{j*x(i,j), j=1..n+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..1+1} nondecreasing.

The programs for A233056, there is no canonical definition to state claims against.
-/

/-! ## A233056.P1651502284129048145

`A233055(∑[n]+1)`
-/

namespace A233056.P1651502284129048145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233055 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A233056.P1651502284129048145

/-! ## A233056.P6783373795474501847

`record[A233055(A114091(n+1))]`
-/

namespace A233056.P6783373795474501847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233055 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233056.P6783373795474501847

/-! ## A233056.P7671906026359264475

`record[A010054(n)*A233055(n+1)]`
-/

namespace A233056.P7671906026359264475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A233055 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233056.P7671906026359264475

/-!
# A233057: Number of (2+1)X(n+1) 0..3 arrays x(i,j) with row sums sum{j*x(i,j), j=1..n+1} nondecreasing, and column sums sum{i^2*x(i,j), i=1..2+1} nondecreasing.

The programs for A233057, there is no canonical definition to state claims against.
-/

/-! ## A233057.P4375106862437219930

`A233055(∑[n+1]+2)`
-/

namespace A233057.P4375106862437219930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233055 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A233057.P4375106862437219930

/-!
# A233058: Number of (n+1)X(1+1) 0..1 arrays x(i,j) with row sums sum{x(i,j), j=1..1+1} nondecreasing, and column sums sum{i*x(i,j), i=1..n+1} nondecreasing.

The programs for A233058, there is no canonical definition to state claims against.
-/

/-! ## A233058.P5954434414136137257

`A233062(∑[1+n])`
-/

namespace A233058.P5954434414136137257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233058.P5954434414136137257

/-! ## A233058.P9543047559677424563

`record[A233062(abs(A122432(n)))]`
-/

namespace A233058.P9543047559677424563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 |A122432 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233058.P9543047559677424563

/-! ## A233058.P15592256536596985328

`record[A233062(A127096(n+1))]`
-/

namespace A233058.P15592256536596985328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (A127096 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233058.P15592256536596985328

/-! ## A233058.P8791791746615862163

`record[A233062(A130270(n+1))]`
-/

namespace A233058.P8791791746615862163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (A130270 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233058.P8791791746615862163

/-! ## A233058.P5450387572047254222

`record[A023531(n)*A233062(n+1)]`
-/

namespace A233058.P5450387572047254222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A233062 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233058.P5450387572047254222

/-!
# A233059: Number of (n+1)X(2+1) 0..1 arrays x(i,j) with row sums sum{x(i,j), j=1..2+1} nondecreasing, and column sums sum{i*x(i,j), i=1..n+1} nondecreasing.

The programs for A233059, there is no canonical definition to state claims against.
-/

/-! ## A233059.P18328507116856652032

`A233062(∑[2+n])`
-/

namespace A233059.P18328507116856652032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A233059.P18328507116856652032

/-!
# A233060: Number of (n+1)X(3+1) 0..1 arrays x(i,j) with row sums sum{x(i,j), j=1..3+1} nondecreasing, and column sums sum{i*x(i,j), i=1..n+1} nondecreasing.

The programs for A233060, there is no canonical definition to state claims against.
-/

/-! ## A233060.P9363307542928252606

`A233062(∑[3+n]+1)`
-/

namespace A233060.P9363307542928252606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A233060.P9363307542928252606

/-!
# A233061: Number of (n+1)X(4+1) 0..1 arrays x(i,j) with row sums sum{x(i,j), j=1..4+1} nondecreasing, and column sums sum{i*x(i,j), i=1..n+1} nondecreasing.

The programs for A233061, there is no canonical definition to state claims against.
-/

/-! ## A233061.P15463216522248754387

`A233062(∑[n+4]+3)`
-/

namespace A233061.P15463216522248754387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A233061.P15463216522248754387

/-!
# A233063: Number of (2+1) X (n+1) 0..1 arrays x(i,j) with row sums sum{x(i,j), j=1..n+1} nondecreasing, and column sums sum{i*x(i,j), i=1..2+1} nondecreasing.

The programs for A233063, there is no canonical definition to state claims against.
-/

/-! ## A233063.P12075256288409071406

`A233062(∑[n+1]+2)`
-/

namespace A233063.P12075256288409071406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A233063.P12075256288409071406

/-! ## A233063.P12354719174246519605

`record[A023531(n)*A233062(n+3)]`
-/

namespace A233063.P12354719174246519605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A233062 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233063.P12354719174246519605

/-! ## A233063.P15888028327542733989

`record[A233062(n+3)/A270236(n+1)]`
-/

namespace A233063.P15888028327542733989
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233062 (n + 3) : ℚ) / (A270236 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A233063.P15888028327542733989

/-!
# A233064: Number of (3+1)X(n+1) 0..1 arrays x(i,j) with row sums sum{x(i,j), j=1..n+1} nondecreasing, and column sums sum{i*x(i,j), i=1..3+1} nondecreasing.

The programs for A233064, there is no canonical definition to state claims against.
-/

/-! ## A233064.P10512456645411791114

`A233062(∑[n+2]+4)`
-/

namespace A233064.P10512456645411791114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A233064.P10512456645411791114

/-!
# A233065: Number of (4+1)X(n+1) 0..1 arrays x(i,j) with row sums sum{x(i,j), j=1..n+1} nondecreasing, and column sums sum{i*x(i,j), i=1..4+1} nondecreasing.

The programs for A233065, there is no canonical definition to state claims against.
-/

/-! ## A233065.P9086638520434737199

`A233062(A141214(n)+7)`
-/

namespace A233065.P9086638520434737199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (A141214 n + 7).toNat

end

end A233065.P9086638520434737199

/-!
# A233066: Number of (5+1)X(n+1) 0..1 arrays x(i,j) with row sums sum{x(i,j), j=1..n+1} nondecreasing, and column sums sum{i*x(i,j), i=1..5+1} nondecreasing.

The programs for A233066, there is no canonical definition to state claims against.
-/

/-! ## A233066.P13380537217597195185

`A233062(∑[n+4]+11)`
-/

namespace A233066.P13380537217597195185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233062 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A233066.P13380537217597195185

/-!
# A233067: Number of n X n 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, antidiagonally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233067, there is no canonical definition to state claims against.
-/

/-! ## A233067.P3405792021893767504

`ceil(A232942(n+1)/2)`
-/

namespace A233067.P3405792021893767504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232942 (n + 1) : ℚ) / 2⌉

end

end A233067.P3405792021893767504

/-! ## A233067.P8740740538630367039

`A233073((n+1)²+n²)`
-/

namespace A233067.P8740740538630367039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233073 ((n + 1) ^ 2 + n ^ 2)

end

end A233067.P8740740538630367039

/-!
# A233068: Number of n X 3 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, antidiagonally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233068, there is no canonical definition to state claims against.
-/

/-! ## A233068.P16971837287551932365

`ogf((5-20x+22x^2-14x^3+6x^4-x^5)/(1-14x+28x^2-24x^3+11x^4-2x^5))`
-/

namespace A233068.P16971837287551932365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -20, 22, -14, 6, -1] [1, -14, 28, -24, 11, -2] n

end

end A233068.P16971837287551932365

/-! ## A233068.P8055549681725328728

`ceil(A232943(1+n)/2)`
-/

namespace A233068.P8055549681725328728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232943 (1 + n) : ℚ) / 2⌉

end

end A233068.P8055549681725328728

/-! ## A233068.P16524166246833023158

`round(A232943(n+1)/2)`
-/

namespace A233068.P16524166246833023158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A232943 (n + 1) : ℚ) / 2)

end

end A233068.P16524166246833023158

/-! ## A233068.P9613348038187590577

`A233073(∑[n+2]+4)`
-/

namespace A233068.P9613348038187590577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233073 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A233068.P9613348038187590577

/-! ## A233068.P12113114414314063058

`ceil(A232948(∑[n+2]+4)/2)`
-/

namespace A233068.P12113114414314063058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232948 (∑ j ∈ Finset.range (n + 1), f1 j + 4) : ℚ) / 2⌉

end

end A233068.P12113114414314063058

/-!
# A233069: Number of nX4 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, antidiagonally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233069, there is no canonical definition to state claims against.
-/

/-! ## A233069.P11814680977971187036

`ceil(A232944(1+n)/2)`
-/

namespace A233069.P11814680977971187036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232944 (1 + n) : ℚ) / 2⌉

end

end A233069.P11814680977971187036

/-! ## A233069.P731111568753747094

`round(A232944(n+1)/2)`
-/

namespace A233069.P731111568753747094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A232944 (n + 1) : ℚ) / 2)

end

end A233069.P731111568753747094

/-! ## A233069.P16737238342287971264

`A233073(A374004(n+1))`
-/

namespace A233069.P16737238342287971264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233073 (A374004 (n + 1)).toNat

end

end A233069.P16737238342287971264

/-! ## A233069.P17207080875004729847

`A233073(A141214(n+1))`
-/

namespace A233069.P17207080875004729847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233073 (A141214 (n + 1)).toNat

end

end A233069.P17207080875004729847

/-!
# A233070: Number of nX5 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, antidiagonally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233070, there is no canonical definition to state claims against.
-/

/-! ## A233070.P2549555030731694807

`ceil(A232945(1+n)/2)`
-/

namespace A233070.P2549555030731694807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232945 (1 + n) : ℚ) / 2⌉

end

end A233070.P2549555030731694807

/-! ## A233070.P10171334485780221570

`round(A232945(n+1)/2)`
-/

namespace A233070.P10171334485780221570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A232945 (n + 1) : ℚ) / 2)

end

end A233070.P10171334485780221570

/-! ## A233070.P6919340797727366954

`A233073(A374005(n+1))`
-/

namespace A233070.P6919340797727366954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233073 (A374005 (n + 1)).toNat

end

end A233070.P6919340797727366954

/-!
# A233071: Number of nX6 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, antidiagonally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233071, there is no canonical definition to state claims against.
-/

/-! ## A233071.P10997315064449824454

`ceil(A232946(n+1)/2)`
-/

namespace A233071.P10997315064449824454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232946 (n + 1) : ℚ) / 2⌉

end

end A233071.P10997315064449824454

/-! ## A233071.P680816911968513837

`A233073(A374007(n+1))`
-/

namespace A233071.P680816911968513837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233073 (A374007 (n + 1)).toNat

end

end A233071.P680816911968513837

/-!
# A233072: Number of nX7 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, antidiagonally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233072, there is no canonical definition to state claims against.
-/

/-! ## A233072.P2617204874284817854

`ceil(A232947(n+1)/2)`
-/

namespace A233072.P2617204874284817854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232947 (n + 1) : ℚ) / 2⌉

end

end A233072.P2617204874284817854

/-! ## A233072.P6490596934374884328

`A233073(A374008(n+1))`
-/

namespace A233072.P6490596934374884328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233073 (A374008 (n + 1)).toNat

end

end A233072.P6490596934374884328

/-!
# A233073: T(n,k)=Number of nXk 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, antidiagonally or vertically, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233073, there is no canonical definition to state claims against.
-/

/-! ## A233073.P9793424158020574762

`ceil(A232948(n+1)/2)`
-/

namespace A233073.P9793424158020574762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232948 (n + 1) : ℚ) / 2⌉

end

end A233073.P9793424158020574762

/-! ## A233073.P2462339814926874964

`(A232948(1+n)+1)/2`
-/

namespace A233073.P2462339814926874964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232948 (1 + n) + 1 : ℚ) / 2

end

end A233073.P2462339814926874964

/-! ## A233073.P17030805346625261085

`A246425(A232948(n+1))`
-/

namespace A233073.P17030805346625261085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246425 (A232948 (n + 1)).toNat

end

end A233073.P17030805346625261085

/-! ## A233073.P4899985276217414336

`A000463(A232948(n+1))`
-/

namespace A233073.P4899985276217414336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A232948 (n + 1)).toNat

end

end A233073.P4899985276217414336

/-! ## A233073.P12204880816804894256

`A006370(A232948(n+1)+1)`
-/

namespace A233073.P12204880816804894256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A232948 (n + 1) + 1).toNat

end

end A233073.P12204880816804894256

/-!
# A233075: Numbers that are midway between the nearest square and the nearest cube.

The programs for A233075, there is no canonical definition to state claims against.
-/

/-! ## A233075.P6968755979811556890

`A075454(A100417(n+1)%A343973(n+4))`
-/

namespace A233075.P6968755979811556890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075454 (Int.tmod (A100417 (n + 1)) (A343973 (n + 4))).toNat

end

end A233075.P6968755979811556890

/-! ## A233075.P14974621287451667097

`A001221(A084730(n+2))*A075454(A100417(n+1))`
-/

namespace A233075.P14974621287451667097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A084730 (n + 2)).toNat * A075454 (A100417 (n + 1)).toNat

end

end A233075.P14974621287451667097

/-!
# A233076: Number of n X n 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233076, there is no canonical definition to state claims against.
-/

/-! ## A233076.P10847909131620738392

`ceil(A223327(n+1)/2)`
-/

namespace A233076.P10847909131620738392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A223327 (n + 1) : ℚ) / 2⌉

end

end A233076.P10847909131620738392

/-! ## A233076.P14644555389302193118

`A233082((n+1)²+n²)`
-/

namespace A233076.P14644555389302193118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233082 ((n + 1) ^ 2 + n ^ 2)

end

end A233076.P14644555389302193118

/-!
# A233077: Number of n X 3 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233077, there is no canonical definition to state claims against.
-/

/-! ## A233077.P6097030900261523231

`ogf((5-15x)/(1-22x+21x^2))`
-/

namespace A233077.P6097030900261523231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -15] [1, -22, 21] n

end

end A233077.P6097030900261523231

/-! ## A233077.P4515507840771854474

`22*a(n-1)-21*a(n-2)` with `a(0)=5, a(1)=95`
-/

namespace A233077.P4515507840771854474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 95] fun n a =>
  22 * a (n - 1) - 21 * a (n - 2)

end

end A233077.P4515507840771854474

/-! ## A233077.P18135373634926358139

`(7+3^(1+n+1)*7^(n+1))/14`
-/

namespace A233077.P18135373634926358139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 + 3 ^ (1 + (n + 1)) * 7 ^ (n + 1) : ℚ) / 14

end

end A233077.P18135373634926358139

/-! ## A233077.P13136529586234146392

`21*a(n-1)-10` with `a(0)=5`
-/

namespace A233077.P13136529586234146392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  21 * a (n - 1) - 10

end

end A233077.P13136529586234146392

/-! ## A233077.P9682509149028423872

`lcm(21, a(n-1))-10` with `a(0)=5`
-/

namespace A233077.P9682509149028423872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  (Int.lcm 21 (a (n - 1)) : ℤ) - 10

end

end A233077.P9682509149028423872

/-! ## A233077.P4201970570672447923

`∑[5*A285400(n)]`
-/

namespace A233077.P4201970570672447923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A285400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A233077.P4201970570672447923

/-! ## A233077.P12750212297948710425

`ceil(A067422(n+1)/2)`
-/

namespace A233077.P12750212297948710425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A067422 (n + 1) : ℚ) / 2⌉

end

end A233077.P12750212297948710425

/-! ## A233077.P12092900631911811996

`ceil(A285400(n+1)/4)`
-/

namespace A233077.P12092900631911811996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A285400 (n + 1) : ℚ) / 4⌉

end

end A233077.P12092900631911811996

/-! ## A233077.P16598815927895892637

`round(A203872(n+1)/12)`
-/

namespace A233077.P16598815927895892637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A203872 (n + 1) : ℚ) / 12)

end

end A233077.P16598815927895892637

/-!
# A233078: Number of n X 4 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233078, there is no canonical definition to state claims against.
-/

/-! ## A233078.P17036802793107026698

`ogf((14-38x)/(1-50x+49x^2))`
-/

namespace A233078.P17036802793107026698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [14, -38] [1, -50, 49] n

end

end A233078.P17036802793107026698

/-! ## A233078.P12107802227406984296

`50*a(n-1)-49*a(n-2)` with `a(0)=14, a(1)=662`
-/

namespace A233078.P12107802227406984296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [14, 662] fun n a =>
  50 * a (n - 1) - 49 * a (n - 2)

end

end A233078.P12107802227406984296

/-! ## A233078.P9198865036935740225

`(49+27*49^(n+1))/98`
-/

namespace A233078.P9198865036935740225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (49 + 27 * 49 ^ (n + 1) : ℚ) / 98

end

end A233078.P9198865036935740225

/-! ## A233078.P15456213623484284070

`49*a(n-1)-24` with `a(0)=14`
-/

namespace A233078.P15456213623484284070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [14] fun n a =>
  49 * a (n - 1) - 24

end

end A233078.P15456213623484284070

/-! ## A233078.P5402284026765717354

`A233083(2*(1+n))`
-/

namespace A233078.P5402284026765717354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233083 (2 * (1 + n))

end

end A233078.P5402284026765717354

/-! ## A233078.P16225022633071158733

`A199417(2*n+1)+A169634(2*n)`
-/

namespace A233078.P16225022633071158733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199417 (2 * n + 1) + A169634 (2 * n)

end

end A233078.P16225022633071158733

/-! ## A233078.P14526048687242366604

`2*7*A000420(n)²-A120741(2*n)`
-/

namespace A233078.P14526048687242366604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (7 * A000420 n ^ 2) - A120741 (2 * n)

end

end A233078.P14526048687242366604

/-! ## A233078.P12829780860291399854

`A199421(2*n+1)-A270471(2*n+1)`
-/

namespace A233078.P12829780860291399854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199421 (2 * n + 1) - A270471 (2 * n + 1)

end

end A233078.P12829780860291399854

/-! ## A233078.P251996463982718724

`2*A000420(2*n+1)-A120741(2*n)`
-/

namespace A233078.P251996463982718724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000420 (2 * n + 1) - A120741 (2 * n)

end

end A233078.P251996463982718724

/-! ## A233078.P8238100048768932180

`2*(A108984(2*n+1)-A108984(2*n))`
-/

namespace A233078.P8238100048768932180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A108984 (2 * n + 1) - A108984 (2 * n))

end

end A233078.P8238100048768932180

/-!
# A233079: Number of n X 5 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233079, there is no canonical definition to state claims against.
-/

/-! ## A233079.P12143062144536802752

`ogf((41-207x+255x^2)/(1-118x+411x^2-294x^3))`
-/

namespace A233079.P12143062144536802752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [41, -207, 255] [1, -118, 411, -294] n

end

end A233079.P12143062144536802752

/-! ## A233079.P13561796833843708762

`ceil(A223328(n+1)/2)`
-/

namespace A233079.P13561796833843708762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A223328 (n + 1) : ℚ) / 2⌉

end

end A233079.P13561796833843708762

/-! ## A233079.P17603539066034575406

`A233082(Δ[A264443(n)])`
-/

namespace A233079.P17603539066034575406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233082 (f1 (n + 1) - f1 n).toNat

end

end A233079.P17603539066034575406

/-!
# A233080: Number of n X 6 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233080, there is no canonical definition to state claims against.
-/

/-! ## A233080.P12851327324609033907

`ceil(A223329(n+1)/2)`
-/

namespace A233080.P12851327324609033907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A223329 (n + 1) : ℚ) / 2⌉

end

end A233080.P12851327324609033907

/-! ## A233080.P4132528928859930538

`A233082(eq[5, A025581(n)]+1)`
-/

namespace A233080.P4132528928859930538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233082 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A233080.P4132528928859930538

/-!
# A233081: Number of nX7 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233081, there is no canonical definition to state claims against.
-/

/-! ## A233081.P13818499764903225119

`ceil(A223330(n+1)/2)`
-/

namespace A233081.P13818499764903225119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A223330 (n + 1) : ℚ) / 2⌉

end

end A233081.P13818499764903225119

/-!
# A233083: Number of 2 X n 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233083, the canonical program `A233083.P3154893985415064798` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A233083 has offset 1).

The definition of A233083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A233083.P4808357646289799230

`ogf((3-10x+4x^2)/(1-8x+7x^2))`
-/

namespace A233083.P4808357646289799230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -10, 4] [1, -8, 7] n

end

end A233083.P4808357646289799230

namespace A233083

/-- `ogf((3-10x+4x^2)/(1-8x+7x^2))` -/
def P4808357646289799230.Spec : Prop :=
  ∀ n, P4808357646289799230.a n = A233083 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4808357646289799230.correct : P4808357646289799230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A233083, Nat.add_sub_cancel, A233083.P4808357646289799230.a, A233083.P3154893985415064798.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A233083

/-! ## A233083.P3305516879921438591

`8*a(n-1)-7*a(n-2)` with `a(0)=3, a(1)=14, a(2)=95`
-/

namespace A233083.P3305516879921438591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 14, 95] fun n a =>
  8 * a (n - 1) - 7 * a (n - 2)

end

end A233083.P3305516879921438591

namespace A233083

/-- `8*a(n-1)-7*a(n-2)` -/
def P3305516879921438591.Spec : Prop :=
  ∀ n, P3305516879921438591.a n = A233083 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3305516879921438591.correct : P3305516879921438591.Spec := by
  sequence_tactic Tactics.keepers_merged [A233083] [A233083.P3305516879921438591.a, A233083.P3154893985415064798.a] []

end A233083

/-! ## A233083.P3154893985415064798

`7*a(n-1)-3` with `a(0)=3, a(1)=14`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A233083

/-- `7*a(n-1)-3` -/
def P3154893985415064798.Spec : Prop :=
  ∀ n, P3154893985415064798.a n = A233083 (n + 1)

theorem P3154893985415064798.correct : P3154893985415064798.Spec := by
  intro n
  simp only [A233083, Nat.add_sub_cancel]

end A233083

/-! ## A233083.P16330723916611771200

`ceil(A199417(n)+3*7^n/7)`
-/

namespace A233083.P16330723916611771200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A199417 n : ℚ) + (3 * 7 ^ n : ℚ) / 7⌉

end

end A233083.P16330723916611771200

namespace A233083

/-- `ceil(A199417(n)+3*7^n/7)` -/
def P16330723916611771200.Spec : Prop :=
  ∀ n, P16330723916611771200.a n = A233083 (n + 1)

end A233083

/-! ## A233083.P12116241764667891661

`A034494(n)+2*A196661(n)`
-/

namespace A233083.P12116241764667891661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034494 n + 2 * A196661 n

end

end A233083.P12116241764667891661

namespace A233083

/-- `A034494(n)+2*A196661(n)` -/
def P12116241764667891661.Spec : Prop :=
  ∀ n, P12116241764667891661.a n = A233083 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12116241764667891661.correct : P12116241764667891661.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A233083] [A233083.P12116241764667891661.a, A233083.P3154893985415064798.a] [A034494, A034494.P6152540667453221608.a, A196661, A196661.P18414715793752164929.a]

end A233083

/-! ## A233083.P1257500323538701797

`A199421(n)-A270471(n)%A000420(n)`
-/

namespace A233083.P1257500323538701797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199421 n - Int.tmod (A270471 n) (A000420 n)

end

end A233083.P1257500323538701797

namespace A233083

/-- `A199421(n)-A270471(n)%A000420(n)` -/
def P1257500323538701797.Spec : Prop :=
  ∀ n, P1257500323538701797.a n = A233083 (n + 1)

end A233083

/-! ## A233083.P13077548917429162903

`A199421(n)-Δ[A270471(n)]%A196661(n)`
-/

namespace A233083.P13077548917429162903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270471 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199421 n - Int.tmod (f1 (n + 1) - f1 n) (A196661 n)

end

end A233083.P13077548917429162903

namespace A233083

/-- `A199421(n)-Δ[A270471(n)]%A196661(n)` -/
def P13077548917429162903.Spec : Prop :=
  ∀ n, P13077548917429162903.a n = A233083 (n + 1)

end A233083

/-!
# A233084: Number of 3 X n 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233084, there is no canonical definition to state claims against.
-/

/-! ## A233084.P3721385236190665419

`ogf((10-68x+117x^2-81x^3+27x^4)/(1-19x+45x^2-27x^3))`
-/

namespace A233084.P3721385236190665419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -68, 117, -81, 27] [1, -19, 45, -27] n

end

end A233084.P3721385236190665419

/-! ## A233084.P169907237496899655

`A233082(∑[n+2]+4)`
-/

namespace A233084.P169907237496899655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233082 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A233084.P169907237496899655

/-!
# A233085: Number of 4Xn 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233085, there is no canonical definition to state claims against.
-/

/-! ## A233085.P309879832341423966

`A233082(A141214(n)+7)`
-/

namespace A233085.P309879832341423966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233082 (A141214 n + 7).toNat

end

end A233085.P309879832341423966

/-!
# A233086: Number of 5Xn 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233086, there is no canonical definition to state claims against.
-/

/-! ## A233086.P3674171382907186949

`A233082(∑[n+4]+11)`
-/

namespace A233086.P3674171382907186949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233082 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A233086.P3674171382907186949

/-!
# A233087: Number of 6Xn 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233087, there is no canonical definition to state claims against.
-/

/-! ## A233087.P11083145573711295432

`A233082(A167614(n+4)+3)`
-/

namespace A233087.P11083145573711295432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233082 (A167614 (n + 4) + 3).toNat

end

end A233087.P11083145573711295432

/-!
# A233088: Number of 7Xn 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233088, there is no canonical definition to state claims against.
-/

/-! ## A233088.P9938166628537078859

`A233082(A167487(n+5))`
-/

namespace A233088.P9938166628537078859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233082 (A167487 (n + 5)).toNat

end

end A233088.P9938166628537078859

/-!
# A233089: Numbers n such that 2n-1 and 2n+1 divide 2^n-1.

The programs for A233089, there is no canonical definition to state claims against.
-/

/-! ## A233089.P10602934320305943359

`floor(A337846(1+n)/2)`
-/

namespace A233089.P10602934320305943359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A337846 (1 + n) : ℚ) / 2⌋

end

end A233089.P10602934320305943359

/-! ## A233089.P10116771879328433419

`(A337846(n+1)-1)/2`
-/

namespace A233089.P10116771879328433419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337846 (n + 1) - 1 : ℚ) / 2

end

end A233089.P10116771879328433419

/-! ## A233089.P5621703843755245189

`∩[A081856(n+1), A186293(n+1)]`
-/

namespace A233089.P5621703843755245189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081856 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A233089.P5621703843755245189

/-! ## A233089.P5936733565512516102

`A014682(A337846(n+1)-1)`
-/

namespace A233089.P5936733565512516102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A337846 (n + 1) - 1).toNat

end

end A233089.P5936733565512516102

/-! ## A233089.P10225702554937907539

`A297381(A337846(n+1))`
-/

namespace A233089.P10225702554937907539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297381 (A337846 (n + 1)).toNat

end

end A233089.P10225702554937907539

/-!
# A233092: Number of n X n 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, diagonally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233092, there is no canonical definition to state claims against.
-/

/-! ## A233092.P14948568657654625818

`ceil(A232949(n+1)/2)`
-/

namespace A233092.P14948568657654625818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232949 (n + 1) : ℚ) / 2⌉

end

end A233092.P14948568657654625818

/-! ## A233092.P16305037474796313586

`A233098((n+1)²+n²)`
-/

namespace A233092.P16305037474796313586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233098 ((n + 1) ^ 2 + n ^ 2)

end

end A233092.P16305037474796313586

/-! ## A233092.P7813774218584393340

`round(A232955(∑[A008574(n)])/2)`
-/

namespace A233092.P7813774218584393340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A232955 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ) / 2)

end

end A233092.P7813774218584393340

/-!
# A233093: Number of n X 3 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, diagonally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233093, there is no canonical definition to state claims against.
-/

/-! ## A233093.P1550889574826727589

`ogf((5-15x+6x^2)/(1-16x+21x^2-6x^3))`
-/

namespace A233093.P1550889574826727589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -15, 6] [1, -16, 21, -6] n

end

end A233093.P1550889574826727589

/-! ## A233093.P10064714836638443191

`16*a(n-1)-21*a(n-2)+6*a(n-3)` with `a(0)=5, a(1)=65, a(2)=941`
-/

namespace A233093.P10064714836638443191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 65, 941] fun n a =>
  16 * a (n - 1) - 21 * a (n - 2) + 6 * a (n - 3)

end

end A233093.P10064714836638443191

/-! ## A233093.P3592582279408911174

`ceil(A232950(n+1)/2)`
-/

namespace A233093.P3592582279408911174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232950 (n + 1) : ℚ) / 2⌉

end

end A233093.P3592582279408911174

/-! ## A233093.P728588466216003733

`A233098(A034856(n+2))`
-/

namespace A233093.P728588466216003733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233098 (A034856 (n + 2)).toNat

end

end A233093.P728588466216003733

/-!
# A233094: Number of n X 4 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, diagonally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233094, there is no canonical definition to state claims against.
-/

/-! ## A233094.P11987350427251243323

`ogf((14-48x+10x^2)/(1-31x+35x^2-5x^3))`
-/

namespace A233094.P11987350427251243323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [14, -48, 10] [1, -31, 35, -5] n

end

end A233094.P11987350427251243323

/-! ## A233094.P5323879436491181406

`ceil(A232951(n+1)/2)`
-/

namespace A233094.P5323879436491181406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232951 (n + 1) : ℚ) / 2⌉

end

end A233094.P5323879436491181406

/-! ## A233094.P14457612444224110645

`round(A232951(n+1)/2+A051881(n+1)/5)`
-/

namespace A233094.P14457612444224110645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A232951 (n + 1) : ℚ) / 2 + (A051881 (n + 1) : ℚ) / 5)

end

end A233094.P14457612444224110645

/-! ## A233094.P13654736538524897841

`A233098(A141214(n+1))`
-/

namespace A233094.P13654736538524897841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233098 (A141214 (n + 1)).toNat

end

end A233094.P13654736538524897841

/-!
# A233095: Number of nX5 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, diagonally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233095, there is no canonical definition to state claims against.
-/

/-! ## A233095.P7677116048963803783

`ceil(A232952(n+1)/2)`
-/

namespace A233095.P7677116048963803783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232952 (n + 1) : ℚ) / 2⌉

end

end A233095.P7677116048963803783

/-! ## A233095.P80090267575882098

`A233098(Δ[A264443(n)])`
-/

namespace A233095.P80090267575882098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233098 (f1 (n + 1) - f1 n).toNat

end

end A233095.P80090267575882098

/-!
# A233096: Number of nX6 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, diagonally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233096, there is no canonical definition to state claims against.
-/

/-! ## A233096.P11500892614807272380

`ceil(A232953(n+1)/2)`
-/

namespace A233096.P11500892614807272380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232953 (n + 1) : ℚ) / 2⌉

end

end A233096.P11500892614807272380

/-! ## A233096.P7117209749302458186

`A233098(A052905(n+3))`
-/

namespace A233096.P7117209749302458186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233098 (A052905 (n + 3)).toNat

end

end A233096.P7117209749302458186

/-!
# A233097: Number of nX7 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, diagonally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233097, there is no canonical definition to state claims against.
-/

/-! ## A233097.P11649368653445825888

`ceil(A232954(n+1)/2)`
-/

namespace A233097.P11649368653445825888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232954 (n + 1) : ℚ) / 2⌉

end

end A233097.P11649368653445825888

/-! ## A233097.P4311472802356204909

`ceil(A232955(eq[2, A219347(n)-2])/2)`
-/

namespace A233097.P4311472802356204909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232955 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 2⌉

end

end A233097.P4311472802356204909

/-!
# A233099: Number of 2 X n 0..3 arrays with no element x(i,j) adjacent to value 3-x(i,j) horizontally, diagonally or antidiagonally, top left element zero, and 1 appearing before 2 in row major order.

The programs for A233099, the canonical program `A233099.P1944040489221690890` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A233099 has offset 1).

The definition of A233099 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A233099.P17381373800932613512

`ogf((3-7x-4x^2+3x^3)/(1-6x-x^2+6x^3))`
-/

namespace A233099.P17381373800932613512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -7, -4, 3] [1, -6, -1, 6] n

end

end A233099.P17381373800932613512

namespace A233099

/-- `ogf((3-7x-4x^2+3x^3)/(1-6x-x^2+6x^3))` -/
def P17381373800932613512.Spec : Prop :=
  ∀ n, P17381373800932613512.a n = A233099 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17381373800932613512.correct : P17381373800932613512.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A233099, Nat.add_sub_cancel, A233099.P17381373800932613512.a, A233099.P1944040489221690890.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A233099

/-! ## A233099.P1944040489221690890

`6*a(n-1)+a(n-2)-6*a(n-3)` with `a(0)=3, a(1)=11, a(2)=65, a(3)=386`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A233099

/-- `6*a(n-1)+a(n-2)-6*a(n-3)` -/
def P1944040489221690890.Spec : Prop :=
  ∀ n, P1944040489221690890.a n = A233099 (n + 1)

theorem P1944040489221690890.correct : P1944040489221690890.Spec := by
  intro n
  simp only [A233099, Nat.add_sub_cancel]

end A233099

/-! ## A233099.P12609665383441354766

`6*a(n-1)-A000032(Δ[A042948(n)])` with `a(0)=3, a(1)=11`
-/

namespace A233099.P12609665383441354766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 11] fun n a =>
  6 * a (n - 1) - A000032 (f1 (n + 1) - f1 n).toNat

end

end A233099.P12609665383441354766

namespace A233099

/-- `6*a(n-1)-A000032(Δ[A042948(n)])` -/
def P12609665383441354766.Spec : Prop :=
  ∀ n, P12609665383441354766.a n = A233099 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12609665383441354766.correct : P12609665383441354766.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A233099] [A233099.P12609665383441354766.f1, A233099.P12609665383441354766.a, A233099.P1944040489221690890.a] [A000032, A000032.P8352177345629330861.a, A042948, A042948.P9013836715611112494.a]

end A233099

/-! ## A233099.P16726814570565613413

`ceil((A232956(n+1)+1)/2)`
-/

namespace A233099.P16726814570565613413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232956 (n + 1) + 1 : ℚ) / 2⌉

end

end A233099.P16726814570565613413

namespace A233099

/-- `ceil((A232956(n+1)+1)/2)` -/
def P16726814570565613413.Spec : Prop :=
  ∀ n, P16726814570565613413.a n = A233099 (n + 1)

end A233099

/-! ## A233099.P14262582122315259989

`(A232956((n+1)%a(n-1))+1)/2` with `a(0)=3`
-/

namespace A233099.P14262582122315259989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  (A232956 (Int.tmod (n + 1 : ℤ) (SequenceMachineLib.roundAway (a (n - 1)))).toNat + 1 : ℚ) / 2

end

end A233099.P14262582122315259989

namespace A233099

/-- `(A232956((n+1)%a(n-1))+1)/2` -/
def P14262582122315259989.Spec : Prop :=
  ∀ n, P14262582122315259989.a n = (A233099 (n + 1) : ℚ)

end A233099

/-! ## A233099.P1378666313781644607

`round((A232956(A004525(2*(n+1)))+1)/2)`
-/

namespace A233099.P1378666313781644607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A232956 (A004525 (2 * (n + 1))).toNat + 1 : ℚ) / 2)

end

end A233099.P1378666313781644607

namespace A233099

/-- `round((A232956(A004525(2*(n+1)))+1)/2)` -/
def P1378666313781644607.Spec : Prop :=
  ∀ n, P1378666313781644607.a n = A233099 (n + 1)

end A233099

/-! ## A233099.P13499270845909942154

`ceil(cosh(log(A232956(n+1))))`
-/

namespace A233099.P13499270845909942154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (A232956 (n + 1) : ℝ))⌉

end

end A233099.P13499270845909942154

namespace A233099

/-- `ceil(cosh(log(A232956(n+1))))` -/
def P13499270845909942154.Spec : Prop :=
  ∀ n, P13499270845909942154.a n = A233099 (n + 1)

end A233099

