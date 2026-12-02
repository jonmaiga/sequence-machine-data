import SequenceMachineLib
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
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C051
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import SequenceMachineLib.Triangle

/-!
# Canonical definitions

Each definition is given by its canonical program and only uses definitions written before it.
-/

/-! ## A075424.P8873536088424695582

`A075423(A075423(n+2))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A075424.P8873536088424695582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075423 (A075423 (n + 2)).toNat

end

end A075424.P8873536088424695582

noncomputable section

/-- A075424: a(n) = A075423(A075423(n)).

Offset 2, canonical program `A075424.P8873536088424695582`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A075423(A075423(n+2))` (program `A075424.P8873536088424695582`, by `A075424.P8873536088424695582.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A075424 (n : ℕ) : ℤ :=
  A075424.P8873536088424695582.a (n - 2)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A075423(A075423(n+2))` (program `A075424.P8873536088424695582`, by `A075424.P8873536088424695582.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A075424.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A082100.P16114683157096946740

`A001157(A002110(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A082100.P16114683157096946740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (A002110 (n + 1)).toNat

end

end A082100.P16114683157096946740

noncomputable section

/-- A082100: a(n) = A001157(A002110(n)), sum of squares of divisors of primorial numbers.

Offset 1, canonical program `A082100.P16114683157096946740`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A001157(A002110(n+1))` (program `A082100.P16114683157096946740`, by `A082100.P16114683157096946740.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A082100 (n : ℕ) : ℤ :=
  A082100.P16114683157096946740.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A001157(A002110(n+1))` (program `A082100.P16114683157096946740`, by `A082100.P16114683157096946740.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A082100.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A088860.P14705598582404096707

`2*A002110(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A088860.P14705598582404096707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002110 (n + 1)

end

end A088860.P14705598582404096707

noncomputable section

/-- A088860: Twice the primorials (first definition), 2*A002110(n).

Offset 1, canonical program `A088860.P14705598582404096707`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A002110(n+1)` (program `A088860.P14705598582404096707`, by `A088860.P14705598582404096707.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A088860 (n : ℕ) : ℤ :=
  A088860.P14705598582404096707.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A002110(n+1)` (program `A088860.P14705598582404096707`, by `A088860.P14705598582404096707.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A088860.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A098219.P11141698969919353704

`floor(A051027(n+1)/(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A098219.P11141698969919353704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051027 (n + 1) : ℚ) / (n + 1 : ℚ)⌋

end

end A098219.P11141698969919353704

noncomputable section

/-- A098219: a(n) = floor(sigma(sigma(n))/n) = floor(A051027(n)/n).

Offset 1, canonical program `A098219.P11141698969919353704`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(A051027(n+1)/(n+1))` (program `A098219.P11141698969919353704`, by `A098219.P11141698969919353704.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A098219 (n : ℕ) : ℤ :=
  A098219.P11141698969919353704.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(A051027(n+1)/(n+1))` (program `A098219.P11141698969919353704`, by `A098219.P11141698969919353704.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A098219.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A104295.P7157540274626542787

`A104294(n+2)-A104293(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104295.P7157540274626542787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104294 (n + 2) - A104293 (n + 2)

end

end A104295.P7157540274626542787

noncomputable section

/-- A104295: a(n) = A104294(n) - A104293(n).

Offset 2, canonical program `A104295.P7157540274626542787`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A104294(n+2)-A104293(n+2)` (program `A104295.P7157540274626542787`, by `A104295.P7157540274626542787.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A104295 (n : ℕ) : ℤ :=
  A104295.P7157540274626542787.a (n - 2)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A104294(n+2)-A104293(n+2)` (program `A104295.P7157540274626542787`, by `A104295.P7157540274626542787.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A104295.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A104793.P3883030209484274016

`A023537(row(n)+1-col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104793.P3883030209484274016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023537 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A104793.P3883030209484274016

noncomputable section

/-- A104793: Triangle T(n,k) = A023537(n-k), n >= 1, 0 <= k < n, read by rows.

Offset 1, canonical program `A104793.P3883030209484274016`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A023537(row(n)+1-col(n))` (program `A104793.P3883030209484274016`, by `A104793.P3883030209484274016.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A104793 (n : ℕ) : ℤ :=
  A104793.P3883030209484274016.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A023537(row(n)+1-col(n))` (program `A104793.P3883030209484274016`, by `A104793.P3883030209484274016.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A104793.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A076259.P17974691457858298678

`A005117(n+2)-A005117(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A076259.P17974691457858298678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 2) - A005117 (n + 1)

end

end A076259.P17974691457858298678

noncomputable section

/-- A076259: Gaps between squarefree numbers: a(n) = A005117(n+1) - A005117(n).

Offset 1, canonical program `A076259.P17974691457858298678`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A005117(n+2)-A005117(n+1)` (program `A076259.P17974691457858298678`, by `A076259.P17974691457858298678.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A076259 (n : ℕ) : ℤ :=
  A076259.P17974691457858298678.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A005117(n+2)-A005117(n+1)` (program `A076259.P17974691457858298678`, by `A076259.P17974691457858298678.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A076259.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A076271.P4265232286092406100

`a(n-1)+A006530(a(n-1))` with `a(0)=1, a(1)=2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A076271.P4265232286092406100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + A006530 (a (n - 1)).toNat

end

end A076271.P4265232286092406100

noncomputable section

/-- A076271: a(1) = 1, a(2) = 2, and for n > 2, a(n) = a(n-1) + gpf(a(n-1)), where gpf = greatest prime factor = A006530.

Offset 1, canonical program `A076271.P4265232286092406100`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+A006530(a(n-1))` (program `A076271.P4265232286092406100`, by `A076271.P4265232286092406100.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A076271 (n : ℕ) : ℤ :=
  A076271.P4265232286092406100.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+A006530(a(n-1))` (program `A076271.P4265232286092406100`, by `A076271.P4265232286092406100.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A076271.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A078650.P371792363212749957

`2-A000002(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A078650.P371792363212749957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000002 (n + 1)

end

end A078650.P371792363212749957

noncomputable section

/-- A078650: 2-A000002(n) where A000002 is the Kolakoski sequence.

Offset 1, canonical program `A078650.P371792363212749957`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2-A000002(n+1)` (program `A078650.P371792363212749957`, by `A078650.P371792363212749957.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A078650 (n : ℕ) : ℤ :=
  A078650.P371792363212749957.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2-A000002(n+1)` (program `A078650.P371792363212749957`, by `A078650.P371792363212749957.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A078650.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A081303.P11212155109171024427

`A006530(n+1)-2*A020639(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081303.P11212155109171024427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - 2 * A020639 (n + 1)

end

end A081303.P11212155109171024427

noncomputable section

/-- A081303: a(n) = gpf(n) - 2*lpf(n), where gpf(n) is the greatest and lpf(n) is the least prime factor of n (A006530, A020639).

Offset 1, canonical program `A081303.P11212155109171024427`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A006530(n+1)-2*A020639(n+1)` (program `A081303.P11212155109171024427`, by `A081303.P11212155109171024427.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A081303 (n : ℕ) : ℤ :=
  A081303.P11212155109171024427.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A006530(n+1)-2*A020639(n+1)` (program `A081303.P11212155109171024427`, by `A081303.P11212155109171024427.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A081303.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A088835.P8797471939380599171

`lcm(A020639(n+1), A006530(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A088835.P8797471939380599171
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020639 (n + 1)) (A006530 (n + 1))

end

end A088835.P8797471939380599171

noncomputable section

/-- A088835: a(n) = lcm(A020639(n), A006530(n)).

Offset 1, canonical program `A088835.P8797471939380599171`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `lcm(A020639(n+1), A006530(n+1))` (program `A088835.P8797471939380599171`, by `A088835.P8797471939380599171.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A088835 (n : ℕ) : ℤ :=
  (A088835.P8797471939380599171.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `lcm(A020639(n+1), A006530(n+1))` (program `A088835.P8797471939380599171`, by `A088835.P8797471939380599171.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A088835.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A097297.P6080107896084905214

`A097298(n+1)-(A097298(n)+A096959(n+1))`
-/

namespace A097297.P6080107896084905214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097298 (n + 1) - (A097298 n + A096959 (n + 1))

end

end A097297.P6080107896084905214

noncomputable section

/-- A097297: Seventh column (m=6) of (1,6)-Pascal triangle A096956.

Offset 0, canonical program `A097297.P6080107896084905214`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097297 (n : ℕ) : ℤ :=
  A097297.P6080107896084905214.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097297.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102376.P15707539213794308439

`4^A000120(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A102376.P15707539213794308439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A000120 n : ℤ)

end

end A102376.P15707539213794308439

noncomputable section

/-- A102376: a(n) = 4^A000120(n).

Offset 0, canonical program `A102376.P15707539213794308439`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A102376.anchor (n : ℕ) : (A102376 n : ℚ) = (4 : ℚ) ^ (A000120 n : ℤ)` in `Proof.A102.A102376`. -/
def A102376 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102376.P15707539213794308439.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A102376.anchor (n : ℕ) : (A102376 n : ℚ) = (4 : ℚ) ^ (A000120 n : ℤ)` in `Proof.A102.A102376`. -/
def A102376.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A102564.P14718973119229357206

`A000120(A078008(n))-A078008(A000120(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A102564.P14718973119229357206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A078008 n).toNat - A078008 (A000120 n).toNat

end

end A102564.P14718973119229357206

noncomputable section

/-- A102564: A000120(A078008(n))-A078008(A000120(n)).

Offset 0, canonical program `A102564.P14718973119229357206`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000120(A078008(n))-A078008(A000120(n))` (program `A102564.P14718973119229357206`, by `A102564.P14718973119229357206.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A102564 (n : ℕ) : ℤ :=
  A102564.P14718973119229357206.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000120(A078008(n))-A078008(A000120(n))` (program `A102564.P14718973119229357206`, by `A102564.P14718973119229357206.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A102564.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A105126.P17832281701404375684

`∪[A142038(n+1), A142045(n+1)]`
-/

namespace A105126.P17832281701404375684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142045 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A105126.P17832281701404375684

noncomputable section

/-- A105126: Primes of the form 16n+9.

Offset 1, canonical program `A105126.P17832281701404375684`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A105126.anchor (n : ℕ) (hn : 1 ≤ n) : A105126 n = (Nat.nth (fun p => p.Prime ∧ p % 16 ∈ ({9} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A105.A105126`. -/
def A105126 (n : ℕ) : ℤ :=
  (A105126.P17832281701404375684.a (n - 1) : ℤ)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A105126.anchor (n : ℕ) (hn : 1 ≤ n) : A105126 n = (Nat.nth (fun p => p.Prime ∧ p % 16 ∈ ({9} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A105.A105126`. -/
def A105126.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A075106.P12256319414279370391

`A000523(n+2)/A075104(n+2)`
-/

namespace A075106.P12256319414279370391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000523 (n + 2) : ℚ) / (A075104 (n + 2) : ℚ)

end

end A075106.P12256319414279370391

noncomputable section

/-- A075106: Denominator of n/floor(log_2(n)); numerator is A075105(n).

Offset 2, canonical program `A075106.P12256319414279370391`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075106 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A075106.P12256319414279370391.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075106.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A075753.P2935621994989898222

`A069901(A042963(n+1))`
-/

namespace A075753.P2935621994989898222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069901 (A042963 (n + 1)).toNat

end

end A075753.P2935621994989898222

noncomputable section

/-- A075753: Smallest prime factor of n-th odd triangular number; a(1) = 1.

Offset 1, canonical program `A075753.P2935621994989898222`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075753 (n : ℕ) : ℤ :=
  A075753.P2935621994989898222.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075753.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A075872.P5560417521258274242

`A060604(n+1)/A000040(n+1)`
-/

namespace A075872.P5560417521258274242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060604 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A075872.P5560417521258274242

noncomputable section

/-- A075872: a(n) = binomial(prime(n),n)/prime(n) where prime(n) = n-th prime.

Offset 1, canonical program `A075872.P5560417521258274242`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075872 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A075872.P5560417521258274242.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075872.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A075888.P13966252635621325754

`A069482(n+3)/24`
-/

namespace A075888.P13966252635621325754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069482 (n + 3) : ℚ) / 24

end

end A075888.P13966252635621325754

noncomputable section

/-- A075888: Difference of successive primes squared divided by 24, (prime(n+1)^2 - prime(n)^2)/24.

Offset 3, canonical program `A075888.P13966252635621325754`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075888 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A075888.P13966252635621325754.a (n - 3))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075888.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076240.P6976988568774898577

`A006450(n+1)%A000040(n+1)`
-/

namespace A076240.P6976988568774898577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006450 (n + 1)) (A000040 (n + 1))

end

end A076240.P6976988568774898577

noncomputable section

/-- A076240: Remainder when 2nd order prime pp(n) = A006450(n) is divided by n-th prime = A000040(n).

Offset 1, canonical program `A076240.P6976988568774898577`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076240 (n : ℕ) : ℤ :=
  A076240.P6976988568774898577.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076240.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076241.P16335535541013075277

`A006450(n+1)%(n+1)`
-/

namespace A076241.P16335535541013075277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006450 (n + 1)) (n + 1 : ℤ)

end

end A076241.P16335535541013075277

noncomputable section

/-- A076241: Remainder when 2nd order prime pp(n)=A006450(n) is divided by n.

Offset 1, canonical program `A076241.P16335535541013075277`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076241 (n : ℕ) : ℤ :=
  A076241.P16335535541013075277.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076241.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076242.P9726685083958255532

`A038580(n+1)%A000040(n+1)`
-/

namespace A076242.P9726685083958255532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038580 (n + 1)) (A000040 (n + 1))

end

end A076242.P9726685083958255532

noncomputable section

/-- A076242: Remainder when 3rd order prime A038580(n) is divided by n-th prime=A000040(n).

Offset 1, canonical program `A076242.P9726685083958255532`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076242 (n : ℕ) : ℤ :=
  A076242.P9726685083958255532.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076242.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076243.P16034999221877447586

`A038580(n+1)%(n+1)`
-/

namespace A076243.P16034999221877447586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038580 (n + 1)) (n + 1 : ℤ)

end

end A076243.P16034999221877447586

noncomputable section

/-- A076243: Remainder when 3rd-order prime ppp(n) = A038580(n) is divided by n.

Offset 1, canonical program `A076243.P16034999221877447586`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076243 (n : ℕ) : ℤ :=
  A076243.P16034999221877447586.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076243.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076332.P10547228136457690679

`A007947(n+1)+A003557(n+1)`
-/

namespace A076332.P10547228136457690679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) + A003557 (n + 1)

end

end A076332.P10547228136457690679

noncomputable section

/-- A076332: a(n) = rad(n) + n/rad(n), where rad(n) is the squarefree kernel of n = A007947(n).

Offset 1, canonical program `A076332.P10547228136457690679`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076332 (n : ℕ) : ℤ :=
  A076332.P10547228136457690679.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076332.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076557.P15080869135659825067

`A006530(A014689(n+3))`
-/

namespace A076557.P15080869135659825067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A014689 (n + 3)).toNat

end

end A076557.P15080869135659825067

noncomputable section

/-- A076557: Greatest prime divisor of (n-th prime - n).

Offset 3, canonical program `A076557.P15080869135659825067`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076557 (n : ℕ) : ℤ :=
  A076557.P15080869135659825067.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076557.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076563.P4071807998228768681

`n+2-A006530(n+2)`
-/

namespace A076563.P4071807998228768681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A006530 (n + 2)

end

end A076563.P4071807998228768681

noncomputable section

/-- A076563: a(n) = n - greatest prime divisor of n, for n>1.

Offset 2, canonical program `A076563.P4071807998228768681`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076563 (n : ℕ) : ℤ :=
  A076563.P4071807998228768681.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076563.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076565.P14706420899526487685

`A006530(2*(n+1)+1)`
-/

namespace A076565.P14706420899526487685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * (n + 1) + 1)

end

end A076565.P14706420899526487685

noncomputable section

/-- A076565: Greatest prime divisor of 2n+1 (sum of two successive integers).

Offset 1, canonical program `A076565.P14706420899526487685`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076565 (n : ℕ) : ℤ :=
  A076565.P14706420899526487685.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076565.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076569.P878931947249207020

`A006530(6*(n+1)+15)`
-/

namespace A076569.P878931947249207020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (6 * (n + 1) + 15)

end

end A076569.P878931947249207020

noncomputable section

/-- A076569: Greatest prime divisor of 6n+15 (sum of six successive integers).

Offset 1, canonical program `A076569.P878931947249207020`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076569 (n : ℕ) : ℤ :=
  A076569.P878931947249207020.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076569.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076621.P15526451203050093730

`A048761(A006094(n+1))`
-/

namespace A076621.P15526451203050093730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048761 (A006094 (n + 1)).toNat

end

end A076621.P15526451203050093730

noncomputable section

/-- A076621: Least square greater than the product of two successive primes.

Offset 1, canonical program `A076621.P15526451203050093730`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076621 (n : ℕ) : ℤ :=
  A076621.P15526451203050093730.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076621.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076663.P9173981958373011071

`A024916(n+1)-A007429(n+1)`
-/

namespace A076663.P9173981958373011071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024916 (n + 1) - A007429 (n + 1)

end

end A076663.P9173981958373011071

noncomputable section

/-- A076663: a(n) = sum of sigma(e) where e ranges over all non-divisors of n that are between 1 and n.

Offset 1, canonical program `A076663.P9173981958373011071`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076663 (n : ℕ) : ℤ :=
  A076663.P9173981958373011071.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076663.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076835.P15410372118314724071

`24*A064987(n+1)`
-/

namespace A076835.P15410372118314724071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  24 * A064987 (n + 1)

end

end A076835.P15410372118314724071

noncomputable section

/-- A076835: Coefficients in expansion of Eisenstein series -q*E'_2.

Offset 1, canonical program `A076835.P15410372118314724071`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076835 (n : ℕ) : ℤ :=
  A076835.P15410372118314724071.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076835.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A076926.P4980543068874911485

`A002110(n+1)*A003557(n+1)`
-/

namespace A076926.P4980543068874911485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) * A003557 (n + 1)

end

end A076926.P4980543068874911485

noncomputable section

/-- A076926: Smallest multiple of n with n distinct prime divisors.

Offset 1, canonical program `A076926.P4980543068874911485`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076926 (n : ℕ) : ℤ :=
  A076926.P4980543068874911485.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A076926.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077011.P6860682218887191644

`A002110(row(n)+1)/A000040(row(n)+2-(col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A077011.P6860682218887191644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (SequenceMachineLib.triRow n + 1) : ℚ) / (A000040 (SequenceMachineLib.triRow n + 2 - (SequenceMachineLib.triCol n + 1)) : ℚ)

end

end A077011.P6860682218887191644

noncomputable section

/-- A077011: Triangle read by rows: T(n,k) = A002110(n)/prime(n+1-k), k = 1..n.

Offset 1, canonical program `A077011.P6860682218887191644`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077011 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A077011.P6860682218887191644.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077011.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077049.P4113379091505047421

`floor(A004736(n+1)/A002260(n+1))-floor((A004736(n+1)-1)/A002260(n+1))`
-/

namespace A077049.P4113379091505047421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004736 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)⌋ - ⌊(A004736 (n + 1) - 1 : ℚ) / (A002260 (n + 1) : ℚ)⌋

end

end A077049.P4113379091505047421

noncomputable section

/-- A077049: Left summatory matrix, T, by antidiagonals upwards.

Offset 1, canonical program `A077049.P4113379091505047421`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077049 (n : ℕ) : ℤ :=
  A077049.P4113379091505047421.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077049.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077051.P13341639841933775986

`floor(A002260(n+1)/A004736(n+1))-floor((A002260(n+1)-1)/A004736(n+1))`
-/

namespace A077051.P13341639841933775986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002260 (n + 1) : ℚ) / (A004736 (n + 1) : ℚ)⌋ - ⌊(A002260 (n + 1) - 1 : ℚ) / (A004736 (n + 1) : ℚ)⌋

end

end A077051.P13341639841933775986

noncomputable section

/-- A077051: Right summatory matrix, T, by antidiagonals.

Offset 1, canonical program `A077051.P13341639841933775986`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077051 (n : ℕ) : ℤ :=
  A077051.P13341639841933775986.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077051.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077063.P14507967671238301962

`A007947(A006093(n+1))`
-/

namespace A077063.P14507967671238301962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A006093 (n + 1)).toNat

end

end A077063.P14507967671238301962

noncomputable section

/-- A077063: Squarefree kernel of prime(n) - 1.

Offset 1, canonical program `A077063.P14507967671238301962`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077063 (n : ℕ) : ℤ :=
  A077063.P14507967671238301962.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077063.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077066.P2629297782265208839

`A007947(A008864(n+1))`
-/

namespace A077066.P2629297782265208839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A008864 (n + 1)).toNat

end

end A077066.P2629297782265208839

noncomputable section

/-- A077066: Squarefree kernel of prime(n) + 1.

Offset 1, canonical program `A077066.P2629297782265208839`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077066 (n : ℕ) : ℤ :=
  A077066.P2629297782265208839.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077066.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077116.P10717273427979693664

`n^3-A065733(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A077116.P10717273427979693664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) - A065733 n

end

end A077116.P10717273427979693664

noncomputable section

/-- A077116: n^3 - A065733(n).

Offset 0, canonical program `A077116.P10717273427979693664`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077116 (n : ℕ) : ℤ :=
  A077116.P10717273427979693664.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077116.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077576.P5375433880911120354

`A006530(A062273(n+1))`
-/

namespace A077576.P5375433880911120354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A062273 (n + 1)).toNat

end

end A077576.P5375433880911120354

noncomputable section

/-- A077576: a(1) = 1; for n > 1, a(n) = largest prime divisor of A062273(n).

Offset 1, canonical program `A077576.P5375433880911120354`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077576 (n : ℕ) : ℤ :=
  A077576.P5375433880911120354.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077576.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078311.P11889142533451334392

`A020639(A078310(n+1))`
-/

namespace A078311.P11889142533451334392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A078310 (n + 1)).toNat

end

end A078311.P11889142533451334392

noncomputable section

/-- A078311: Smallest prime factor of n*rad(n)+1, where rad = A007947 (squarefree kernel).

Offset 1, canonical program `A078311.P11889142533451334392`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078311 (n : ℕ) : ℤ :=
  A078311.P11889142533451334392.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078311.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078312.P13960604439947323661

`A006530(A078310(n+1))`
-/

namespace A078312.P13960604439947323661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A078310 (n + 1)).toNat

end

end A078312.P13960604439947323661

noncomputable section

/-- A078312: Greatest prime factor of n*rad(n)+1, where rad = A007947 (squarefree kernel).

Offset 1, canonical program `A078312.P13960604439947323661`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078312 (n : ℕ) : ℤ :=
  A078312.P13960604439947323661.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078312.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078314.P2877485393770838390

`A001222(A078310(n+1))`
-/

namespace A078314.P2877485393770838390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A078310 (n + 1)).toNat

end

end A078314.P2877485393770838390

noncomputable section

/-- A078314: Total number of prime factors of n*rad(n)+1 counted with multiplicity, where rad = A007947 (squarefree kernel).

Offset 1, canonical program `A078314.P2877485393770838390`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078314 (n : ℕ) : ℤ :=
  A078314.P2877485393770838390.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078314.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078318.P9588675743747203793

`A000203(A078310(n+1))`
-/

namespace A078318.P9588675743747203793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A078310 (n + 1)).toNat

end

end A078318.P9588675743747203793

noncomputable section

/-- A078318: Sum of divisors of n*rad(n)+1, where rad = A007947 (squarefree kernel).

Offset 1, canonical program `A078318.P9588675743747203793`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078318 (n : ℕ) : ℤ :=
  A078318.P9588675743747203793.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078318.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078319.P14888292905057710081

`A008472(A078310(n+1))`
-/

namespace A078319.P14888292905057710081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A078310 (n + 1)).toNat

end

end A078319.P14888292905057710081

noncomputable section

/-- A078319: Sum of distinct prime factors of n*rad(n)+1, where rad = A007947 (squarefree kernel).

Offset 1, canonical program `A078319.P14888292905057710081`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078319 (n : ℕ) : ℤ :=
  A078319.P14888292905057710081.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078319.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078320.P3684429173825938426

`A001414(A078310(n+1))`
-/

namespace A078320.P3684429173825938426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A078310 (n + 1)).toNat

end

end A078320.P3684429173825938426

noncomputable section

/-- A078320: Sum of all prime factors of n*rad(n)+1, where rad = A007947 (squarefree kernel).

Offset 1, canonical program `A078320.P3684429173825938426`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078320 (n : ℕ) : ℤ :=
  A078320.P3684429173825938426.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078320.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078516.P2947223006560478910

`((4*n²+11*n+8)*A002293(n+1)-A078995(n+1))/2`
-/

namespace A078516.P2947223006560478910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n ^ 2 + 11 * n + 8 : ℤ) * A002293 (n + 1) - A078995 (n + 1) : ℚ) / 2

end

end A078516.P2947223006560478910

noncomputable section

/-- A078516: Sum of balls on the lawn for the s=4 tennis ball problem.

Offset 0, canonical program `A078516.P2947223006560478910`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078516 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A078516.P2947223006560478910.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078516.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078551.P4479326662747081933

`A006530(A001157(n+2))`
-/

namespace A078551.P4479326662747081933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A001157 (n + 2)).toNat

end

end A078551.P4479326662747081933

noncomputable section

/-- A078551: Largest prime dividing sigma(2,n).

Offset 2, canonical program `A078551.P4479326662747081933`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078551 (n : ℕ) : ℤ :=
  A078551.P4479326662747081933.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078551.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078552.P17214500758562532020

`A006530(A001158(n+2))`
-/

namespace A078552.P17214500758562532020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A001158 (n + 2)).toNat

end

end A078552.P17214500758562532020

noncomputable section

/-- A078552: Largest prime dividing sigma(3,n).

Offset 2, canonical program `A078552.P17214500758562532020`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078552 (n : ℕ) : ℤ :=
  A078552.P17214500758562532020.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078552.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078604.P15352080251453312958

`A006530(A011545(n))`
-/

namespace A078604.P15352080251453312958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A011545 n).toNat

end

end A078604.P15352080251453312958

noncomputable section

/-- A078604: Largest prime factor of the integer formed by truncating the decimal expansion of Pi to n places.

Offset 0, canonical program `A078604.P15352080251453312958`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078604 (n : ℕ) : ℤ :=
  A078604.P15352080251453312958.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078604.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078627.P3590546256859518006

`1+a(A000120(n+1)-1)` with `a(0)=1`
-/

namespace A078627.P3590546256859518006
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (A000120 (n + 1) - 1).toNat

end

end A078627.P3590546256859518006

noncomputable section

/-- A078627: Write n in binary; repeatedly sum the "digits" until reaching 1; a(n) = 1 + number of steps required.

Offset 1, canonical program `A078627.P3590546256859518006`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078627 (n : ℕ) : ℤ :=
  (A078627.P3590546256859518006.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078627.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078677.P617724076357059573

`n+1+a(A000120(n+1)-1)` with `a(0)=1`
-/

namespace A078677.P617724076357059573
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n + 1 + a (A000120 (n + 1) - 1).toNat

end

end A078677.P617724076357059573

noncomputable section

/-- A078677: Write n in binary; repeatedly sum the "digits" until reaching 1; a(n) = sum of these sums (including '1' and n itself).

Offset 1, canonical program `A078677.P617724076357059573`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078677 (n : ℕ) : ℤ :=
  (A078677.P617724076357059573.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078677.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078820.P17796184437487941697

`(2*n+1)*A078819(n)/7`
-/

namespace A078820.P17796184437487941697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1 : ℤ) * A078819 n : ℚ) / 7

end

end A078820.P17796184437487941697

noncomputable section

/-- A078820: a(n) = 20*C(2n,n)*(2n+1)/(n+4).

Offset 0, canonical program `A078820.P17796184437487941697`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078820 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A078820.P17796184437487941697.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078820.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A078999.P11453563147354574415

`(A078995(n+1)-(5*n+6)*A002293(n+1))/2`
-/

namespace A078999.P11453563147354574415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078995 (n + 1) - (5 * n + 6 : ℤ) * A002293 (n + 1) : ℚ) / 2

end

end A078999.P11453563147354574415

noncomputable section

/-- A078999: Coefficients A_n for the s=4 tennis ball problem.

Offset 0, canonical program `A078999.P11453563147354574415`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078999 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A078999.P11453563147354574415.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A078999.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079054.P3239053489452715767

`min(1, max(-1, A001223(n+1)-A001223(n+2)))`
-/

namespace A079054.P3239053489452715767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (1 : ℤ) (max (-1) (A001223 (n + 1) - A001223 (n + 2)))

end

end A079054.P3239053489452715767

noncomputable section

/-- A079054: a(n) = -1 if the closest prime to prime(n) is prime(n-1); = 1 if the closest prime to prime(n) is prime(n+1); = 0 if prime(n-1) and prime(n+1) are equally close to prime(n).

Offset 2, canonical program `A079054.P3239053489452715767`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079054 (n : ℕ) : ℤ :=
  A079054.P3239053489452715767.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079054.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079055.P15214566322350673308

`∑{d}[n+1, A061358(#)]`
-/

namespace A079055.P15214566322350673308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A061358 d

end

end A079055.P15214566322350673308

noncomputable section

/-- A079055: Numbers of prime pairs (p,q), p<=q, such that (p+q) divides n.

Offset 1, canonical program `A079055.P15214566322350673308`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079055 (n : ℕ) : ℤ :=
  A079055.P15214566322350673308.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079055.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079081.P14946958580795685552

`A079079(n+1)/A079080(n+1)`
-/

namespace A079081.P14946958580795685552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079079 (n + 1) : ℚ) / (A079080 (n + 1) : ℚ)

end

end A079081.P14946958580795685552

noncomputable section

/-- A079081: Numerator of (prime(n)+1)*(prime(n+1)+1)/(4*(prime(n)*prime(n+1)+1)).

Offset 1, canonical program `A079081.P14946958580795685552`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079081 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A079081.P14946958580795685552.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079081.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079083.P11376299657632617662

`A078701(A079079(n+1))`
-/

namespace A079083.P11376299657632617662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078701 (A079079 (n + 1)).toNat

end

end A079083.P11376299657632617662

noncomputable section

/-- A079083: Smallest odd prime factor of (prime(n)+1)*(prime(n+1)+1)/4.

Offset 1, canonical program `A079083.P11376299657632617662`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079083 (n : ℕ) : ℤ :=
  A079083.P11376299657632617662.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079083.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079084.P17451903791275680554

`A006530(A079079(n+1))`
-/

namespace A079084.P17451903791275680554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A079079 (n + 1)).toNat

end

end A079084.P17451903791275680554

noncomputable section

/-- A079084: Greatest prime factor of (prime(n)+1)*(prime(n+1)+1)/4.

Offset 1, canonical program `A079084.P17451903791275680554`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079084 (n : ℕ) : ℤ :=
  A079084.P17451903791275680554.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079084.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079085.P14446471783722856133

`A001221(A079079(n+1))`
-/

namespace A079085.P14446471783722856133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A079079 (n + 1)).toNat

end

end A079085.P14446471783722856133

noncomputable section

/-- A079085: Number of distinct prime factors of (prime(n)+1)*(prime(n+1)+1)/4.

Offset 1, canonical program `A079085.P14446471783722856133`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079085 (n : ℕ) : ℤ :=
  A079085.P14446471783722856133.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079085.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079086.P16614913600754652005

`A001222(A079079(n+1))`
-/

namespace A079086.P16614913600754652005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A079079 (n + 1)).toNat

end

end A079086.P16614913600754652005

noncomputable section

/-- A079086: Total number of prime factors of (prime(n)+1)*(prime(n+1)+1)/4.

Offset 1, canonical program `A079086.P16614913600754652005`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079086 (n : ℕ) : ℤ :=
  A079086.P16614913600754652005.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079086.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079089.P14407906461052975020

`A000203(A079079(n+1))`
-/

namespace A079089.P14407906461052975020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A079079 (n + 1)).toNat

end

end A079089.P14407906461052975020

noncomputable section

/-- A079089: Sum of divisors of (prime(n)+1)*(prime(n+1)+1)/4.

Offset 1, canonical program `A079089.P14407906461052975020`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079089 (n : ℕ) : ℤ :=
  A079089.P14407906461052975020.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079089.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079090.P7688684910206676053

`A008472(A079079(n+1))`
-/

namespace A079090.P7688684910206676053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A079079 (n + 1)).toNat

end

end A079090.P7688684910206676053

noncomputable section

/-- A079090: Sum of distinct prime factors of (prime(n)+1)*(prime(n+1)+1)/4.

Offset 1, canonical program `A079090.P7688684910206676053`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079090 (n : ℕ) : ℤ :=
  A079090.P7688684910206676053.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079090.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079091.P8514234596208376302

`A001414(A079079(n+1))`
-/

namespace A079091.P8514234596208376302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A079079 (n + 1)).toNat

end

end A079091.P8514234596208376302

noncomputable section

/-- A079091: Sum of all prime factors of (prime(n)+1)*(prime(n+1)+1)/4.

Offset 1, canonical program `A079091.P8514234596208376302`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079091 (n : ℕ) : ℤ :=
  A079091.P8514234596208376302.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079091.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079093.P18049403196778155305

`A007947(A079079(n+1))`
-/

namespace A079093.P18049403196778155305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A079079 (n + 1)).toNat

end

end A079093.P18049403196778155305

noncomputable section

/-- A079093: Squarefree kernel of (prime(n)+1)*(prime(n+1)+1)/4.

Offset 1, canonical program `A079093.P18049403196778155305`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079093 (n : ℕ) : ℤ :=
  A079093.P18049403196778155305.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079093.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079451.P9098584017831837256

`A006530(A000032(n))`
-/

namespace A079451.P9098584017831837256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000032 n).toNat

end

end A079451.P9098584017831837256

noncomputable section

/-- A079451: Largest prime dividing the n-th Lucas number (A000032); 1 when no such prime exists.

Offset 0, canonical program `A079451.P9098584017831837256`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079451 (n : ℕ) : ℤ :=
  A079451.P9098584017831837256.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079451.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079559.P6833565121082423031

`A043545(n+1)*a(n+1-A053644(n+1))` with `a(0)=1`
-/

namespace A079559.P6833565121082423031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A043545 (n + 1) * a ((n + 1 : ℤ) - A053644 (n + 1)).toNat

end

end A079559.P6833565121082423031

noncomputable section

/-- A079559: Number of partitions of n into distinct parts of the form 2^j-1, j=1,2,....

Offset 0, canonical program `A079559.P6833565121082423031`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079559 (n : ℕ) : ℤ :=
  A079559.P6833565121082423031.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079559.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079705.P5346247359754052354

`3*A001248(n+1)`
-/

namespace A079705.P5346247359754052354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001248 (n + 1)

end

end A079705.P5346247359754052354

noncomputable section

/-- A079705: 3p^2 where p runs through the primes.

Offset 1, canonical program `A079705.P5346247359754052354`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079705 (n : ℕ) : ℤ :=
  A079705.P5346247359754052354.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079705.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079716.P15519971653525730613

`2*A005968(A000040(n+1))/A000071(A000040(n+1)+2)`
-/

namespace A079716.P15519971653525730613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A005968 (A000040 (n + 1)).toNat : ℚ) / (A000071 (A000040 (n + 1) + 2).toNat : ℚ)

end

end A079716.P15519971653525730613

noncomputable section

/-- A079716: a(n) = 2*(F(1)^3+F(2)^3+F(3)^3+...+F(p)^3)/(F(1)+F(2)+F(3)+...+F(p)) where p is the n-th prime and F(k) denotes the k-th Fibonacci number.

Offset 1, canonical program `A079716.P15519971653525730613`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079716 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A079716.P15519971653525730613.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079716.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079780.P8620431472310395336

`A000040(A057855(n+1))`
-/

namespace A079780.P8620431472310395336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A057855 (n + 1)).toNat

end

end A079780.P8620431472310395336

noncomputable section

/-- A079780: a(n) = largest prime <= n*prime(n).

Offset 1, canonical program `A079780.P8620431472310395336`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079780 (n : ℕ) : ℤ :=
  A079780.P8620431472310395336.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079780.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080143.P15882219857944714637

`(3*A027941(n)+7*A001654(n))/2`
-/

namespace A080143.P15882219857944714637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A027941 n + 7 * A001654 n : ℚ) / 2

end

end A080143.P15882219857944714637

noncomputable section

/-- A080143: a(n) = F(3)*F(n)*F(n+1) + F(4)*F(n+1)^2 - F(4) if n even, F(3)*F(n)*F(n+1) + F(4)*F(n+1)^2 if n odd, where F(n) is the n-th Fibonacci number (A000045).

Offset 0, canonical program `A080143.P15882219857944714637`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080143 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A080143.P15882219857944714637.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080143.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080144.P8666941854186962833

`(5*A027941(n)+11*A001654(n))/2`
-/

namespace A080144.P8666941854186962833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * A027941 n + 11 * A001654 n : ℚ) / 2

end

end A080144.P8666941854186962833

noncomputable section

/-- A080144: a(n) = F(4)*F(n)*F(n+1) + F(5)*F(n+1)^2 if n odd, a(n) = F(4)*F(n)*F(n+1) + F(5)*F(n+1)^2 - F(5) if n even, where F(n) is the n-th Fibonacci number (A000045).

Offset 0, canonical program `A080144.P8666941854186962833`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080144 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A080144.P8666941854186962833.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080144.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080148.P13293786807354433186

`A049084(A002145(n+1))`
-/

namespace A080148.P13293786807354433186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A002145 (n + 1)).toNat

end

end A080148.P13293786807354433186

noncomputable section

/-- A080148: Positions of primes of the form 4*k+3 (A002145) among all primes (A000040).

Offset 1, canonical program `A080148.P13293786807354433186`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080148 (n : ℕ) : ℤ :=
  A080148.P13293786807354433186.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080148.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080175.P5962583558788251147

`A080109(n+1)²`
-/

namespace A080175.P5962583558788251147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080109 (n + 1) ^ 2

end

end A080175.P5962583558788251147

noncomputable section

/-- A080175: Fourth power of primes of the form 4k+1 (A002144).

Offset 1, canonical program `A080175.P5962583558788251147`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080175 (n : ℕ) : ℤ :=
  A080175.P5962583558788251147.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080175.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080213.P4118106251419514332

`C(n+1, A006530(n+1))`
-/

namespace A080213.P4118106251419514332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A006530 (n + 1)).toNat

end

end A080213.P4118106251419514332

noncomputable section

/-- A080213: a(n) = binomial(n, greatest prime factor of n).

Offset 1, canonical program `A080213.P4118106251419514332`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080213 (n : ℕ) : ℤ :=
  (A080213.P4118106251419514332.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080213.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080215.P7644712438693103611

`C(A006530(n+1), A078701(n+1))`
-/

namespace A080215.P7644712438693103611
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006530 (n + 1)).toNat (A078701 (n + 1)).toNat

end

end A080215.P7644712438693103611

noncomputable section

/-- A080215: Binomial(greatest prime factor of n, smallest odd prime factor of n).

Offset 1, canonical program `A080215.P7644712438693103611`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080215 (n : ℕ) : ℤ :=
  (A080215.P7644712438693103611.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080215.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080355.P14023989668331808730

`A076793(n)/2+1`
-/

namespace A080355.P14023989668331808730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076793 n : ℚ) / 2 + 1

end

end A080355.P14023989668331808730

noncomputable section

/-- A080355: a(1)=1; thereafter, a(n+1) = a(n) + 2^(prime(n)-1).

Offset 1, canonical program `A080355.P14023989668331808730`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080355 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A080355.P14023989668331808730.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080355.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080378.P10982395918754436157

`A001223(n+1)%4`
-/

namespace A080378.P10982395918754436157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1)) 4

end

end A080378.P10982395918754436157

noncomputable section

/-- A080378: Residues mod 4 of the n-th difference between consecutive primes.

Offset 1, canonical program `A080378.P10982395918754436157`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080378 (n : ℕ) : ℤ :=
  A080378.P10982395918754436157.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080378.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080655.P12016766578924333568

`a(n-1)+a(A032742(n)-1)` with `a(0)=1, a(1)=1`
-/

namespace A080655.P12016766578924333568
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + a (A032742 n - 1).toNat

end

end A080655.P12016766578924333568

noncomputable section

/-- A080655: a(1) = a(2) = 1; for n >= 2, a(n+1) = a(n) + a(j(n)) where j(m) = largest divisor of m that is < m.

Offset 1, canonical program `A080655.P12016766578924333568`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080655 (n : ℕ) : ℤ :=
  (A080655.P12016766578924333568.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080655.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080692.P2810118921936423499

`2*a(n-1)+A054243(n)` with `a(0)=0`
-/

namespace A080692.P2810118921936423499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * a (n - 1) + A054243 n

end

end A080692.P2810118921936423499

noncomputable section

/-- A080692: a(n)=(-1)^(n+1)*det(M(n)) where M(n) is the n X n matrix M(i,j)=min(abs(i-j),i).

Offset 1, canonical program `A080692.P2810118921936423499`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080692 (n : ℕ) : ℤ :=
  A080692.P2810118921936423499.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080692.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080798.P8062325364738387648

`A006530(A058481(n+2))`
-/

namespace A080798.P8062325364738387648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A058481 (n + 2)).toNat

end

end A080798.P8062325364738387648

noncomputable section

/-- A080798: Largest prime factor of 3^n-2.

Offset 2, canonical program `A080798.P8062325364738387648`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080798 (n : ℕ) : ℤ :=
  A080798.P8062325364738387648.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080798.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081118.P6487108056144640916

`(2^A002260(n+1)-1)*2^A004736(n+1)-1`
-/

namespace A081118.P6487108056144640916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 : ℚ) ^ (A002260 (n + 1) : ℤ) - 1) * (2 : ℚ) ^ (A004736 (n + 1) : ℤ) - 1

end

end A081118.P6487108056144640916

noncomputable section

/-- A081118: Triangle of first n numbers per row having exactly n 1's in binary representation.

Offset 1, canonical program `A081118.P6487108056144640916`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081118 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A081118.P6487108056144640916.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081118.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081239.P10224072463825662570

`(n+1)²-A013928(n+2)²`
-/

namespace A081239.P10224072463825662570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A013928 (n + 2) ^ 2

end

end A081239.P10224072463825662570

noncomputable section

/-- A081239: #{(i,j): mu(i)*mu(j) = 0, 1<=i,j<=n}, where mu=A008683 (Moebius function).

Offset 1, canonical program `A081239.P10224072463825662570`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081239 (n : ℕ) : ℤ :=
  A081239.P10224072463825662570.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081239.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081256.P9897892585436177543

`A006530((n+1)^3+1)`
-/

namespace A081256.P9897892585436177543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((n + 1) ^ 3 + 1)

end

end A081256.P9897892585436177543

noncomputable section

/-- A081256: Greatest prime factor of n^3 + 1.

Offset 1, canonical program `A081256.P9897892585436177543`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081256 (n : ℕ) : ℤ :=
  A081256.P9897892585436177543.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081256.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081257.P5186140164925073176

`A006530((n+2)^3-1)`
-/

namespace A081257.P5186140164925073176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((n + 2) ^ 3 - 1)

end

end A081257.P5186140164925073176

noncomputable section

/-- A081257: a(n) is the greatest prime factor of (n^3 - 1).

Offset 2, canonical program `A081257.P5186140164925073176`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081257 (n : ℕ) : ℤ :=
  A081257.P5186140164925073176.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081257.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081259.P11650664866281144141

`A151799(3*(n+1))`
-/

namespace A081259.P11650664866281144141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (3 * (n + 1))

end

end A081259.P11650664866281144141

noncomputable section

/-- A081259: a(n) is the smallest k such that C(3n,n) divides k!.

Offset 1, canonical program `A081259.P11650664866281144141`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081259 (n : ℕ) : ℤ :=
  A081259.P11650664866281144141.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081259.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081325.P13882741182874275986

`A010873(A065764(n+1))`
-/

namespace A081325.P13882741182874275986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A065764 (n + 1)).toNat

end

end A081325.P13882741182874275986

noncomputable section

/-- A081325: a(n) = sigma(n^2) modulo 4.

Offset 1, canonical program `A081325.P13882741182874275986`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081325 (n : ℕ) : ℤ :=
  A081325.P13882741182874275986.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081325.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081334.P8314980247781492951

`A010873(A065765(n+1))`
-/

namespace A081334.P8314980247781492951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A065765 (n + 1)).toNat

end

end A081334.P8314980247781492951

noncomputable section

/-- A081334: a(n) = sigma(2*n^2) modulo 4.

Offset 1, canonical program `A081334.P8314980247781492951`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081334 (n : ℕ) : ℤ :=
  A081334.P8314980247781492951.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081334.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081412.P7707128000905813888

`A006530(A001223(n+2))`
-/

namespace A081412.P7707128000905813888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A001223 (n + 2)).toNat

end

end A081412.P7707128000905813888

noncomputable section

/-- A081412: Largest prime divisors of differences between consecutive primes.

Offset 2, canonical program `A081412.P7707128000905813888`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081412 (n : ℕ) : ℤ :=
  A081412.P7707128000905813888.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081412.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081530.P13171352182732697047

`A001705(n+1)/A025527(n+1)`
-/

namespace A081530.P13171352182732697047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001705 (n + 1) : ℚ) / (A025527 (n + 1) : ℚ)

end

end A081530.P13171352182732697047

noncomputable section

/-- A081530: a(n) = running sum of the first n harmonic numbers, multiplied by the LCM of 1..n.

Offset 1, canonical program `A081530.P13171352182732697047`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081530 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A081530.P13171352182732697047.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081530.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081603.P9418366050176887204

`(A053735(n)-A062756(n))/2`
-/

namespace A081603.P9418366050176887204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053735 n - A062756 n : ℚ) / 2

end

end A081603.P9418366050176887204

noncomputable section

/-- A081603: Number of 2's in ternary representation of n.

Offset 0, canonical program `A081603.P9418366050176887204`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081603 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A081603.P9418366050176887204.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081603.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081611.P15437231046551581943

`a(n-1)+A039966(n)` with `a(0)=1`
-/

namespace A081611.P15437231046551581943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A039966 n

end

end A081611.P15437231046551581943

noncomputable section

/-- A081611: Number of numbers <= n having no 2 in their ternary representation.

Offset 0, canonical program `A081611.P15437231046551581943`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081611 (n : ℕ) : ℤ :=
  A081611.P15437231046551581943.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081611.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081652.P14238066097852759484

`gcd(n+1, A007605(n+1))`
-/

namespace A081652.P14238066097852759484
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A007605 (n + 1))

end

end A081652.P14238066097852759484

noncomputable section

/-- A081652: Greatest common divisor of n and sum of decimal digits of n-th prime.

Offset 1, canonical program `A081652.P14238066097852759484`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081652 (n : ℕ) : ℤ :=
  (A081652.P14238066097852759484.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081652.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081653.P15064107216708762607

`gcd(A007953(n+1), A007605(n+1))`
-/

namespace A081653.P15064107216708762607
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007953 (n + 1)) (A007605 (n + 1))

end

end A081653.P15064107216708762607

noncomputable section

/-- A081653: Greatest common divisor of sums of decimal digits of n and of n-th prime.

Offset 1, canonical program `A081653.P15064107216708762607`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081653 (n : ℕ) : ℤ :=
  (A081653.P15064107216708762607.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081653.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081743.P5518210580700423937

`A000120(n+1)+A059841(n+1)`
-/

namespace A081743.P5518210580700423937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) + A059841 (n + 1)

end

end A081743.P5518210580700423937

noncomputable section

/-- A081743: a(1)=1 then a(n)=a(n/2^k)+1 if n is even and 2^k is the largest power of 2 dividing n, a(n)=a(n-1) otherwise.

Offset 1, canonical program `A081743.P5518210580700423937`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081743 (n : ℕ) : ℤ :=
  A081743.P5518210580700423937.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081743.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A081861.P1152851936983337581

`(A045823(n)-A008438(n))/24`
-/

namespace A081861.P1152851936983337581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045823 n - A008438 n : ℚ) / 24

end

end A081861.P1152851936983337581

noncomputable section

/-- A081861: a(n) = (1/24)*(sigma_3(2*n-1) - sigma_1(2*n-1)).

Offset 1, canonical program `A081861.P1152851936983337581`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081861 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A081861.P1152851936983337581.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A081861.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082062.P16609852978023058169

`A006530(gcd(A000203(n+1), n+1))`
-/

namespace A082062.P16609852978023058169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.gcd (A000203 (n + 1)) (n + 1 : ℤ))

end

end A082062.P16609852978023058169

noncomputable section

/-- A082062: Greatest common prime-divisor of n and sigma(n)=A000203(n); a(n)=1 if no common prime-divisor exists.

Offset 1, canonical program `A082062.P16609852978023058169`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082062 (n : ℕ) : ℤ :=
  A082062.P16609852978023058169.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082062.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082063.P10120746227278277568

`A006530(A179930(n+1))`
-/

namespace A082063.P10120746227278277568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A179930 (n + 1)).toNat

end

end A082063.P10120746227278277568

noncomputable section

/-- A082063: Greatest common prime divisor of n and sigma_2(n) = A001157(n), or 1 if the two are relatively prime.

Offset 1, canonical program `A082063.P10120746227278277568`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082063 (n : ℕ) : ℤ :=
  A082063.P10120746227278277568.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082063.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082066.P17745168815098447101

`A006530(A179931(n+1))`
-/

namespace A082066.P17745168815098447101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A179931 (n + 1)).toNat

end

end A082066.P17745168815098447101

noncomputable section

/-- A082066: Greatest common prime-divisor of sigma_1(n)=A000203(n) and sigma_2(n)=A001157(n); a(n)=1 if no common prime-divisor exists.

Offset 1, canonical program `A082066.P17745168815098447101`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082066 (n : ℕ) : ℤ :=
  A082066.P17745168815098447101.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082066.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082068.P2092205859796172219

`A020639(A009194(n+1))`
-/

namespace A082068.P2092205859796172219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A009194 (n + 1)).toNat

end

end A082068.P2092205859796172219

noncomputable section

/-- A082068: Smallest common prime-divisor of n and sigma(n) = A000203(n); a(n)=1 if no common prime-divisor exists.

Offset 1, canonical program `A082068.P2092205859796172219`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082068 (n : ℕ) : ℤ :=
  A082068.P2092205859796172219.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082068.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082069.P6042209589393972508

`A020639(A179930(n+1))`
-/

namespace A082069.P6042209589393972508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A179930 (n + 1)).toNat

end

end A082069.P6042209589393972508

noncomputable section

/-- A082069: Smallest common prime-divisor of n and Sigma_2(n) = A001157(n); a(n) = 1 if no common prime-divisor exists.

Offset 1, canonical program `A082069.P6042209589393972508`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082069 (n : ℕ) : ℤ :=
  A082069.P6042209589393972508.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082069.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082072.P15161086241456968703

`A020639(A179931(n+1))`
-/

namespace A082072.P15161086241456968703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A179931 (n + 1)).toNat

end

end A082072.P15161086241456968703

noncomputable section

/-- A082072: Smallest prime that divides sigma(n) = A000203(n) and sigma_2(n) = A001157(n), or 1 if sigma(n) and sigma_2(n) are relatively prime.

Offset 1, canonical program `A082072.P15161086241456968703`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082072 (n : ℕ) : ℤ :=
  A082072.P15161086241456968703.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082072.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082343.P11638302062825757021

`A001414(n+1)/A082299(n+1)`
-/

namespace A082343.P11638302062825757021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001414 (n + 1) : ℚ) / (A082299 (n + 1) : ℚ)

end

end A082343.P11638302062825757021

noncomputable section

/-- A082343: Numerator of sopfr(n)/n, where sopfr=A001414 is the sum of prime factors (with repetition).

Offset 1, canonical program `A082343.P11638302062825757021`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082343 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A082343.P11638302062825757021.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082343.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082344.P3644648653846769299

`(n+1)/A082299(n+1)`
-/

namespace A082344.P3644648653846769299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A082299 (n + 1) : ℚ)

end

end A082344.P3644648653846769299

noncomputable section

/-- A082344: Denominator of sopfr(n)/n, where sopfr=A001414 is the sum of prime factors (with repetition).

Offset 1, canonical program `A082344.P3644648653846769299`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082344 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A082344.P3644648653846769299.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082344.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082879.P17201633837400417669

`A003604(A000040(n+1))`
-/

namespace A082879.P17201633837400417669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003604 (A000040 (n + 1)).toNat

end

end A082879.P17201633837400417669

noncomputable section

/-- A082879: Number of primes not exceeding the factorial of the n-th prime.

Offset 1, canonical program `A082879.P17201633837400417669`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082879 (n : ℕ) : ℤ :=
  A082879.P17201633837400417669.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082879.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082886.P17747584522747470578

`floor(A001223(n+1)/log(A000040(n+1)))`
-/

namespace A082886.P17747584522747470578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001223 (n + 1) : ℝ) / Real.log (A000040 (n + 1) : ℝ)⌋

end

end A082886.P17747584522747470578

noncomputable section

/-- A082886: a(n) = floor((prime(n+1)-prime(n))/log(prime(n))).

Offset 1, canonical program `A082886.P17747584522747470578`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((A000040(n+2)-A000040(n+1))/log(A000040(n+1)))` (program `A082886.P12301748162615932336`, by `A082886.P12301748162615932336.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A082886 (n : ℕ) : ℤ :=
  A082886.P17747584522747470578.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((A000040(n+2)-A000040(n+1))/log(A000040(n+1)))` (program `A082886.P12301748162615932336`, by `A082886.P12301748162615932336.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A082886.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A082898.P8644397962785130186

`A082895(n+1)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A082898.P8644397962785130186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082895 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A082898.P8644397962785130186

noncomputable section

/-- A082898: a(n) = A082895(n)/n, where A082895(n) is the closest number to sigma(n) which is divisible by n.

Offset 1, canonical program `A082898.P8644397962785130186`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082898 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A082898.P8644397962785130186.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082898.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082899.P5647589413368550065

`A082893(n+1)-A000040(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A082899.P5647589413368550065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082893 (n + 1) - A000040 (n + 1)

end

end A082899.P5647589413368550065

noncomputable section

/-- A082899: a(n) = A082893(n)-A000040(n), that is difference of n-th prime and number closest to it and divisible by n.

Offset 1, canonical program `A082899.P5647589413368550065`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082899 (n : ℕ) : ℤ :=
  A082899.P5647589413368550065.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082899.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A082901.P13729791713076633821

`A082895(n+1)-A000203(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A082901.P13729791713076633821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082895 (n + 1) - A000203 (n + 1)

end

end A082901.P13729791713076633821

noncomputable section

/-- A082901: a(n) = A082895(n)-A000203(n); the distance from sigma(n) to that multiple of n which is closest to sigma(n), positive terms for cases where the closest multiple is after sigma(n), and negative terms where it is before sigma(n). In case of ties, a positive term is selected.

Offset 1, canonical program `A082901.P13729791713076633821`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082901 (n : ℕ) : ℤ :=
  A082901.P13729791713076633821.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A082901.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083481.P2036924859276303019

`A007913((n+1)*(n+2))`
-/

namespace A083481.P2036924859276303019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 ((n + 1) * (n + 2))

end

end A083481.P2036924859276303019

noncomputable section

/-- A083481: Squarefree part of the n-th oblong number.

Offset 1, canonical program `A083481.P2036924859276303019`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083481 (n : ℕ) : ℤ :=
  A083481.P2036924859276303019.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083481.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083550.P10022725985667639331

`A001223(n+1)*A001223(n+2)`
-/

namespace A083550.P10022725985667639331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) * A001223 (n + 2)

end

end A083550.P10022725985667639331

noncomputable section

/-- A083550: Product of 2 consecutive prime differences of two successive terms of A001223.

Offset 1, canonical program `A083550.P10022725985667639331`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083550 (n : ℕ) : ℤ :=
  A083550.P10022725985667639331.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083550.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083551.P5233934583423530355

`lcm(A001223(n+1), A001223(n+2))`
-/

namespace A083551.P5233934583423530355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001223 (n + 1)) (A001223 (n + 2))

end

end A083551.P5233934583423530355

noncomputable section

/-- A083551: Least common multiple of 2 consecutive prime differences, of two successive terms of A001223.

Offset 1, canonical program `A083551.P5233934583423530355`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083551 (n : ℕ) : ℤ :=
  (A083551.P5233934583423530355.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083551.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083553.P14618886648007354780

`A037165(n+1)+1`
-/

namespace A083553.P14618886648007354780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037165 (n + 1) + 1

end

end A083553.P14618886648007354780

noncomputable section

/-- A083553: Product of prime(n+1)-1 and prime(n)-1.

Offset 1, canonical program `A083553.P14618886648007354780`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083553 (n : ℕ) : ℤ :=
  A083553.P14618886648007354780.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083553.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083554.P17846494229853685562

`lcm(A006093(n+2), A006093(n+1))`
-/

namespace A083554.P17846494229853685562
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006093 (n + 2)) (A006093 (n + 1))

end

end A083554.P17846494229853685562

noncomputable section

/-- A083554: Least common multiple of prime(n+1)-1 and prime(n)-1.

Offset 1, canonical program `A083554.P17846494229853685562`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083554 (n : ℕ) : ℤ :=
  (A083554.P17846494229853685562.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083554.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083558.P13428316401202771703

`A000040(n+1)*A119959(n+1)`
-/

namespace A083558.P13428316401202771703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A119959 (n + 1)

end

end A083558.P13428316401202771703

noncomputable section

/-- A083558: p(p^2-p+1) as p runs through the primes.

Offset 1, canonical program `A083558.P13428316401202771703`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083558 (n : ℕ) : ℤ :=
  A083558.P13428316401202771703.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083558.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083696.P18431486069192656597

`a(n-1)²+5*A083697(n-1)²` with `a(0)=1`
-/

namespace A083696.P18431486069192656597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) ^ 2 + 5 * A083697 (n - 1) ^ 2

end

end A083696.P18431486069192656597

noncomputable section

/-- A083696: a(n) = Sum_{r=0..2^(n-1)} (5^r/(2r)!)*Product_{k=0..2r-1} (2^n - k).

Offset 0, canonical program `A083696.P18431486069192656597`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083696 (n : ℕ) : ℤ :=
  A083696.P18431486069192656597.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083696.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083720.P17365420574771134737

`A002110(A049084(A006530(n+1)))/A007947(n+1)`
-/

namespace A083720.P17365420574771134737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A049084 (A006530 (n + 1)).toNat).toNat : ℚ) / (A007947 (n + 1) : ℚ)

end

end A083720.P17365420574771134737

noncomputable section

/-- A083720: Product of the primes less than the greatest prime factor of n but not dividing n.

Offset 1, canonical program `A083720.P17365420574771134737`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083720 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A083720.P17365420574771134737.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083720.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A084296.P9456878335841744486

`A001221(A002110(row(n)+1)+col(n))`
-/

namespace A084296.P9456878335841744486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A002110 (SequenceMachineLib.triRow n + 1) + (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A084296.P9456878335841744486

noncomputable section

/-- A084296: Triangle read by rows: T(n,k) = omega(prime(n)#+k) where prime(n)# is the n-th primorial (A002110) and omega is the number of distinct prime factors (A001221), 0 <= k < n.

Offset 1, canonical program `A084296.P9456878335841744486`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084296 (n : ℕ) : ℤ :=
  A084296.P9456878335841744486.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084296.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A084370.P3300640444402969402

`∑{#}[n, A065091(#+1)*A065091(n+1-#)]`
-/

namespace A084370.P3300640444402969402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A065091 (k + 1) * A065091 (n + 1 - k)

end

end A084370.P3300640444402969402

noncomputable section

/-- A084370: Convolution of odd primes with themselves.

Offset 1, canonical program `A084370.P3300640444402969402`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084370 (n : ℕ) : ℤ :=
  A084370.P3300640444402969402.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084370.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A084468.P3280344016003290935

`2*A018900(n+1)+1`
-/

namespace A084468.P3280344016003290935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018900 (n + 1) + 1

end

end A084468.P3280344016003290935

noncomputable section

/-- A084468: Odd numbers with exactly 3 ones in binary expansion.

Offset 1, canonical program `A084468.P3280344016003290935`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084468 (n : ℕ) : ℤ :=
  A084468.P3280344016003290935.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084468.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A084888.P9794820322775673437

`A025426(A000578(n))`
-/

namespace A084888.P9794820322775673437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 (A000578 n).toNat

end

end A084888.P9794820322775673437

noncomputable section

/-- A084888: Number of partitions of n^3 into two squares>0.

Offset 0, canonical program `A084888.P9794820322775673437`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084888 (n : ℕ) : ℤ :=
  A084888.P9794820322775673437.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084888.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A084922.P12180075061364049737

`A084920(n+3)/6`
-/

namespace A084922.P12180075061364049737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084920 (n + 3) : ℚ) / 6

end

end A084922.P12180075061364049737

noncomputable section

/-- A084922: a(n) = (prime(n)-1)*(prime(n)+1)/6.

Offset 3, canonical program `A084922.P12180075061364049737`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084922 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A084922.P12180075061364049737.a (n - 3))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084922.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A085392.P14567818293266283432

`A006530(A032742(n+1))`
-/

namespace A085392.P14567818293266283432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A032742 (n + 1)).toNat

end

end A085392.P14567818293266283432

noncomputable section

/-- A085392: a(n) = largest prime divisor of n, or 1 if n is 1 or a prime.

Offset 1, canonical program `A085392.P14567818293266283432`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A085392 (n : ℕ) : ℤ :=
  A085392.P14567818293266283432.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A085392.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A086343.P8284013822573750690

`4*(n+1)-2-A000120(n)`
-/

namespace A086343.P8284013822573750690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) - 2 - A000120 n

end

end A086343.P8284013822573750690

noncomputable section

/-- A086343: a(n) starts new run of consecutive values in A055938.

Offset 1, canonical program `A086343.P8284013822573750690`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086343 (n : ℕ) : ℤ :=
  A086343.P8284013822573750690.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086343.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A086568.P2444942067190828085

`A002110(A001222(n+1))`
-/

namespace A086568.P2444942067190828085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A001222 (n + 1)).toNat

end

end A086568.P2444942067190828085

noncomputable section

/-- A086568: Smallest number having as many distinct prime factors as n has prime factors, when counted with multiplicity.

Offset 1, canonical program `A086568.P2444942067190828085`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086568 (n : ℕ) : ℤ :=
  A086568.P2444942067190828085.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086568.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A086682.P120960568963059901

`A055729(2*n)`
-/

namespace A086682.P120960568963059901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055729 (2 * n)

end

end A086682.P120960568963059901

noncomputable section

/-- A086682: Number of primes < 9^n.

Offset 0, canonical program `A086682.P120960568963059901`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086682 (n : ℕ) : ℤ :=
  A086682.P120960568963059901.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086682.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A086688.P14871445314589732103

`A000720(A030078(n+1))`
-/

namespace A086688.P14871445314589732103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A030078 (n + 1)).toNat

end

end A086688.P14871445314589732103

noncomputable section

/-- A086688: Number of primes < prime(n)^3.

Offset 1, canonical program `A086688.P14871445314589732103`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086688 (n : ℕ) : ℤ :=
  A086688.P14871445314589732103.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086688.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A086692.P3138494623852388611

`A055729(A000040(n+1))`
-/

namespace A086692.P3138494623852388611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055729 (A000040 (n + 1)).toNat

end

end A086692.P3138494623852388611

noncomputable section

/-- A086692: Number of primes < 3^prime(n).

Offset 1, canonical program `A086692.P3138494623852388611`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086692 (n : ℕ) : ℤ :=
  A086692.P3138494623852388611.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086692.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A086693.P13695587413947883348

`A064151(A000040(n+1))`
-/

namespace A086693.P13695587413947883348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064151 (A000040 (n + 1)).toNat

end

end A086693.P13695587413947883348

noncomputable section

/-- A086693: Number of primes less than prime(n)^prime(n).

Offset 1, canonical program `A086693.P13695587413947883348`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086693 (n : ℕ) : ℤ :=
  A086693.P13695587413947883348.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086693.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A087003.P9157037938585938204

`-A099991(n+1)`
-/

namespace A087003.P9157037938585938204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A099991 (n + 1)

end

end A087003.P9157037938585938204

noncomputable section

/-- A087003: a(2n) = 0 and a(2n+1) = mu(2n+1); also the sum of Mobius function values computed for terms of 3x+1 trajectory started at n, provided that Collatz conjecture is true.

Offset 1, canonical program `A087003.P9157037938585938204`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087003 (n : ℕ) : ℤ :=
  A087003.P9157037938585938204.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087003.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A087273.P12180184023922161888

`A006530(1+3*A000040(n+1))`
-/

namespace A087273.P12180184023922161888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (1 + 3 * A000040 (n + 1)).toNat

end

end A087273.P12180184023922161888

noncomputable section

/-- A087273: Largest prime factor of 3*prime(n) + 1.

Offset 1, canonical program `A087273.P12180184023922161888`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087273 (n : ℕ) : ℤ :=
  A087273.P12180184023922161888.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087273.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A087349.P15107742474444681163

`A061228(n+2)-1`
-/

namespace A087349.P15107742474444681163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061228 (n + 2) - 1

end

end A087349.P15107742474444681163

noncomputable section

/-- A087349: a(n) = n + (smallest prime-factor of n+1).

Offset 1, canonical program `A087349.P15107742474444681163`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087349 (n : ℕ) : ℤ :=
  A087349.P15107742474444681163.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087349.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A087370.P13081478273326354661

`A024893(n+1)+1`
-/

namespace A087370.P13081478273326354661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024893 (n + 1) + 1

end

end A087370.P13081478273326354661

noncomputable section

/-- A087370: Numbers n such that 3n - 1 is a prime.

Offset 1, canonical program `A087370.P13081478273326354661`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087370 (n : ℕ) : ℤ :=
  A087370.P13081478273326354661.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087370.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A087624.P6510087448774720234

`A001221(n+1)*A005171(n+1)`
-/

namespace A087624.P6510087448774720234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) * A005171 (n + 1)

end

end A087624.P6510087448774720234

noncomputable section

/-- A087624: a(n)=0 if n is prime, A001221(n) otherwise.

Offset 1, canonical program `A087624.P6510087448774720234`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087624 (n : ℕ) : ℤ :=
  A087624.P6510087448774720234.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087624.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A087713.P7912838068299207614

`A006530(A084920(n+1))`
-/

namespace A087713.P7912838068299207614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A084920 (n + 1)).toNat

end

end A087713.P7912838068299207614

noncomputable section

/-- A087713: Greatest prime factor of the product of the neighbors of the n-th prime.

Offset 1, canonical program `A087713.P7912838068299207614`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087713 (n : ℕ) : ℤ :=
  A087713.P7912838068299207614.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087713.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A087724.P15258222457833944806

`A085581(n+2)-A000720(n+2)-2`
-/

namespace A087724.P15258222457833944806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085581 (n + 2) - A000720 (n + 2) - 2

end

end A087724.P15258222457833944806

noncomputable section

/-- A087724: a(n) = -PrimePi(n) +floor( prime(n)/log(n))-2.

Offset 2, canonical program `A087724.P15258222457833944806`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-A000720(n+2)+floor(A000040(n+2)/log(n+2))-2` (program `A087724.P10571230137167687608`, by `A087724.P10571230137167687608.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A087724 (n : ℕ) : ℤ :=
  A087724.P15258222457833944806.a (n - 2)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-A000720(n+2)+floor(A000040(n+2)/log(n+2))-2` (program `A087724.P10571230137167687608`, by `A087724.P10571230137167687608.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A087724.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A088379.P3381790134298471644

`A088377(n+1)²`
-/

namespace A088379.P3381790134298471644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088377 (n + 1) ^ 2

end

end A088379.P3381790134298471644

noncomputable section

/-- A088379: a(n) = (smallest prime factor of n)^4; a(1) = 1.

Offset 1, canonical program `A088379.P3381790134298471644`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088379 (n : ℕ) : ℤ :=
  A088379.P3381790134298471644.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088379.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088569.P6705758619599044298

`3-A000002(n+2)`
-/

namespace A088569.P6705758619599044298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A000002 (n + 2)

end

end A088569.P6705758619599044298

noncomputable section

/-- A088569: Anti-Kolakoski sequence (sequence of run lengths never coincides with the sequence itself).

Offset 1, canonical program `A088569.P6705758619599044298`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088569 (n : ℕ) : ℤ :=
  A088569.P6705758619599044298.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088569.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088570.P7695628510631317990

`(3+(-1)^(n+1))/2*A000002(n+1)`
-/

namespace A088570.P7695628510631317990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 + (-1) ^ (n + 1) : ℚ) / 2 * (A000002 (n + 1) : ℚ)

end

end A088570.P7695628510631317990

noncomputable section

/-- A088570: Sum of terms in n-th block of Kolakoski sequence.

Offset 1, canonical program `A088570.P7695628510631317990`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088570 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A088570.P7695628510631317990.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088570.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088730.P2735196930794356321

`A051674(n+1)-1`
-/

namespace A088730.P2735196930794356321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051674 (n + 1) - 1

end

end A088730.P2735196930794356321

noncomputable section

/-- A088730: Numbers of the form p^p - 1, where p is a prime.

Offset 1, canonical program `A088730.P2735196930794356321`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088730 (n : ℕ) : ℤ :=
  A088730.P2735196930794356321.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088730.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088836.P14421863941832527341

`(A020639(2*(n+1)+1)+A006530(2*(n+1)+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A088836.P14421863941832527341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020639 (2 * (n + 1) + 1) + A006530 (2 * (n + 1) + 1) : ℚ) / 2

end

end A088836.P14421863941832527341

noncomputable section

/-- A088836: a(n) = (A020639(2n+1) + A006530(2n+1))/2, arithmetic mean of max and min prime factor applied to odd numbers (i.e., when this mean is an integer).

Offset 1, canonical program `A088836.P14421863941832527341`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088836 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A088836.P14421863941832527341.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088836.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088879.P17861856931991418043

`A024893(n+1)-1`
-/

namespace A088879.P17861856931991418043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024893 (n + 1) - 1

end

end A088879.P17861856931991418043

noncomputable section

/-- A088879: Numbers n such that 3n + 5 is a prime.

Offset 1, canonical program `A088879.P17861856931991418043`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088879 (n : ℕ) : ℤ :=
  A088879.P17861856931991418043.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088879.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088981.P15143407969733008252

`A089061(n)+A000071(n+4)`
-/

namespace A088981.P15143407969733008252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089061 n + A000071 (n + 4)

end

end A088981.P15143407969733008252

noncomputable section

/-- A088981: a(n+2) = a(n+1) + a(n) - (2*n + 1) where a(0)=7, a(1)=11.

Offset 0, canonical program `A088981.P15143407969733008252`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088981 (n : ℕ) : ℤ :=
  A088981.P15143407969733008252.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088981.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089124.P12332690081814959682

`A006530(A117950(n+1))`
-/

namespace A089124.P12332690081814959682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A117950 (n + 1)).toNat

end

end A089124.P12332690081814959682

noncomputable section

/-- A089124: Largest prime factor of n^2 + 3.

Offset 1, canonical program `A089124.P12332690081814959682`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089124 (n : ℕ) : ℤ :=
  A089124.P12332690081814959682.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089124.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089196.P3123109094841670840

`A032742(n+2)-1`
-/

namespace A089196.P3123109094841670840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 2) - 1

end

end A089196.P3123109094841670840

noncomputable section

/-- A089196: Floor(n / (smallest prime factor of n+1)).

Offset 1, canonical program `A089196.P3123109094841670840`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089196 (n : ℕ) : ℤ :=
  A089196.P3123109094841670840.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089196.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089384.P16412072102768671704

`A008966(n+1)*A032742(n+1)+(1-A008966(n+1))*A007947(n+1)`
-/

namespace A089384.P16412072102768671704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) * A032742 (n + 1) + (1 - A008966 (n + 1)) * A007947 (n + 1)

end

end A089384.P16412072102768671704

noncomputable section

/-- A089384: Greatest squarefree proper divisor of n, a(1) = 1.

Offset 1, canonical program `A089384.P16412072102768671704`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089384 (n : ℕ) : ℤ :=
  A089384.P16412072102768671704.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089384.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089508.P12331894221832702613

`A081018(n+1)-1`
-/

namespace A089508.P12331894221832702613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081018 (n + 1) - 1

end

end A089508.P12331894221832702613

noncomputable section

/-- A089508: Solution to a binomial problem together with companion sequence A081016(n-1).

Offset 1, canonical program `A089508.P12331894221832702613`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089508 (n : ℕ) : ℤ :=
  A089508.P12331894221832702613.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089508.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089619.P11278826099276717813

`A006530(A001844(n+1))`
-/

namespace A089619.P11278826099276717813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A001844 (n + 1)).toNat

end

end A089619.P11278826099276717813

noncomputable section

/-- A089619: a(n) = greatest prime factor of n^2 + (n+1)^2 for n >= 1.

Offset 1, canonical program `A089619.P11278826099276717813`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089619 (n : ℕ) : ℤ :=
  A089619.P11278826099276717813.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089619.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089735.P2514923300977859866

`A004148(n+2)-A004148(n+1)+A004148(n)`
-/

namespace A089735.P2514923300977859866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004148 (n + 2) - A004148 (n + 1) + A004148 n

end

end A089735.P2514923300977859866

noncomputable section

/-- A089735: Self-convolution of A004148 (the RNA secondary structure numbers) with itself.

Offset 0, canonical program `A089735.P2514923300977859866`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089735 (n : ℕ) : ℤ :=
  A089735.P2514923300977859866.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089735.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089737.P44302920842506865

`A004148(n+5)-2*A004148(n+4)+A004148(n+3)-A004148(n+2)`
-/

namespace A089737.P44302920842506865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004148 (n + 5) - 2 * A004148 (n + 4) + A004148 (n + 3) - A004148 (n + 2)

end

end A089737.P44302920842506865

noncomputable section

/-- A089737: Number of (1,1) steps starting at level zero in all peakless Motzkin paths of length n+3.

Offset 0, canonical program `A089737.P44302920842506865`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089737 (n : ℕ) : ℤ :=
  A089737.P44302920842506865.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089737.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089801.P7513188891248060037

`A033684(3*n+1)`
-/

namespace A089801.P7513188891248060037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033684 (3 * n + 1)

end

end A089801.P7513188891248060037

noncomputable section

/-- A089801: a(n) = 0 unless n = 3j^2 + 2j or 3j^2 + 4j + 1 for some j >= 0, in which case a(n) = 1.

Offset 0, canonical program `A089801.P7513188891248060037`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089801 (n : ℕ) : ℤ :=
  A089801.P7513188891248060037.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089801.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089821.P1761871828032168591

`A000720(n+1)*A089819(n+1)`
-/

namespace A089821.P1761871828032168591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) * A089819 (n + 1)

end

end A089821.P1761871828032168591

noncomputable section

/-- A089821: Number of subsets of {1,.., n} containing exactly one prime.

Offset 1, canonical program `A089821.P1761871828032168591`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089821 (n : ℕ) : ℤ :=
  A089821.P1761871828032168591.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089821.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089880.P5542344257203775530

`(A000108(n)+A089849(n))/2`
-/

namespace A089880.P5542344257203775530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 n + A089849 n : ℚ) / 2

end

end A089880.P5542344257203775530

noncomputable section

/-- A089880: Number of cycles in range [A014137(n-1)..A014138(n-1)] of permutation A069772.

Offset 0, canonical program `A089880.P5542344257203775530`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089880 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A089880.P5542344257203775530.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089880.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089893.P9272645442044993464

`(A001317(2*n)-1)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A089893.P9272645442044993464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001317 (2 * n) - 1 : ℚ) / 4

end

end A089893.P9272645442044993464

noncomputable section

/-- A089893: a(n) = (A001317(2n)-1)/4.

Offset 0, canonical program `A089893.P9272645442044993464`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089893 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A089893.P9272645442044993464.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089893.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A089986.P3429274986940726883

`A005099(n+1)-2`
-/

namespace A089986.P3429274986940726883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005099 (n + 1) - 2

end

end A089986.P3429274986940726883

noncomputable section

/-- A089986: Numbers n such that 4n + 7 is prime.

Offset 1, canonical program `A089986.P3429274986940726883`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089986 (n : ℕ) : ℤ :=
  A089986.P3429274986940726883.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A089986.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A090226.P1073034422440432756

`A006880(n)+1`
-/

namespace A090226.P1073034422440432756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 n + 1

end

end A090226.P1073034422440432756

noncomputable section

/-- A090226: Least k such that prime(k) has n digits. Index of least n-digit prime.

Offset 1, canonical program `A090226.P1073034422440432756`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090226 (n : ℕ) : ℤ :=
  A090226.P1073034422440432756.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090226.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A090975.P16485482799197460969

`n!+1-A151799(n!+2)`
-/

namespace A090975.P16485482799197460969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n + 1 : ℤ) - A151799 (Nat.factorial n + 2)

end

end A090975.P16485482799197460969

noncomputable section

/-- A090975: Least integer k such that n!+1-k is prime.

Offset 0, canonical program `A090975.P16485482799197460969`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090975 (n : ℕ) : ℤ :=
  A090975.P16485482799197460969.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090975.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A090988.P5141419551860329845

`2^A004736(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A090988.P5141419551860329845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A004736 (n + 1) : ℤ)

end

end A090988.P5141419551860329845

noncomputable section

/-- A090988: a(n) = 2^A004736(n).

Offset 1, canonical program `A090988.P5141419551860329845`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090988 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A090988.P5141419551860329845.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090988.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A091090.P18330635638829780680

`A000120(n)+A070939(n)-A000120(n+1)-A070939(n+1)+2`
-/

namespace A091090.P18330635638829780680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + A070939 n - A000120 (n + 1) - A070939 (n + 1) + 2

end

end A091090.P18330635638829780680

noncomputable section

/-- A091090: In binary representation: number of editing steps (delete, insert, or substitute) to transform n into n + 1.

Offset 0, canonical program `A091090.P18330635638829780680`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A091090 (n : ℕ) : ℤ :=
  A091090.P18330635638829780680.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A091090.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A091804.P12556309897702176768

`2^(n*(n+1)/2)*A055209(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A091804.P12556309897702176768
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ ((n * (n + 1) : ℚ) / 2 : ℝ) * (A055209 n : ℝ)

end

end A091804.P12556309897702176768

noncomputable section

/-- A091804: a(n) = 2^(n*(n+1)/2)*A055209(n).

Offset 0, canonical program `A091804.P12556309897702176768`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A091804 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A091804.P12556309897702176768.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A091804.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A091810.P8790943426307010129

`(n+1)!*A055209(n)²`
-/

namespace A091810.P8790943426307010129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A055209 n ^ 2

end

end A091810.P8790943426307010129

noncomputable section

/-- A091810: Hankel transform of the sequence A001469 (unsigned), Genocchi numbers of first kind.

Offset 0, canonical program `A091810.P8790943426307010129`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A091810 (n : ℕ) : ℤ :=
  A091810.P8790943426307010129.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A091810.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A091818.P1536144604709334989

`2*A001065(n+1)`
-/

namespace A091818.P1536144604709334989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001065 (n + 1)

end

end A091818.P1536144604709334989

noncomputable section

/-- A091818: Sum of the even proper divisors of 2n. Sum of the even divisors of 2n that are less than 2n.

Offset 1, canonical program `A091818.P1536144604709334989`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A091818 (n : ℕ) : ℤ :=
  A091818.P1536144604709334989.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A091818.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A092252.P17826796624829402363

`A006450(10^n)`
-/

namespace A092252.P17826796624829402363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (10 ^ n)

end

end A092252.P17826796624829402363

noncomputable section

/-- A092252: a(n) = prime(prime(10^n)).

Offset 0, canonical program `A092252.P17826796624829402363`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092252 (n : ℕ) : ℤ :=
  A092252.P17826796624829402363.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092252.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A092391.P1831081500129819331

`n+A000120(n)`
-/

namespace A092391.P1831081500129819331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A000120 n

end

end A092391.P1831081500129819331

noncomputable section

/-- A092391: a(n) = n + wt(n), where wt(n) = A000120(n) = binary weight of n.

Offset 0, canonical program `A092391.P1831081500129819331`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092391 (n : ℕ) : ℤ :=
  A092391.P1831081500129819331.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092391.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A092431.P10060195551394861038

`A056326(2*(n+1)+1)`
-/

namespace A092431.P10060195551394861038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056326 (2 * (n + 1) + 1)

end

end A092431.P10060195551394861038

noncomputable section

/-- A092431: Numbers having in binary representation a leading 1 followed by n zeros and n-1 ones.

Offset 1, canonical program `A092431.P10060195551394861038`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092431 (n : ℕ) : ℤ :=
  A092431.P10060195551394861038.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092431.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A092443.P10839671212827273342

`A002457(n)+A000984(n+1)`
-/

namespace A092443.P10839671212827273342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002457 n + A000984 (n + 1)

end

end A092443.P10839671212827273342

noncomputable section

/-- A092443: Sequence arising from enumeration of domino tilings of Aztec Pillow-like regions.

Offset 1, canonical program `A092443.P10839671212827273342`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092443 (n : ℕ) : ℤ :=
  A092443.P10839671212827273342.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092443.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A092949.P1382492647621219255

`A001043(n+1)+1`
-/

namespace A092949.P1382492647621219255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) + 1

end

end A092949.P1382492647621219255

noncomputable section

/-- A092949: Numbers of the form prime(n+1) + prime(n) + 1.

Offset 1, canonical program `A092949.P1382492647621219255`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092949 (n : ℕ) : ℤ :=
  A092949.P1382492647621219255.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092949.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A093502.P7956115543108727931

`A000040(A074271(n+1))`
-/

namespace A093502.P7956115543108727931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A074271 (n + 1)).toNat

end

end A093502.P7956115543108727931

noncomputable section

/-- A093502: a(1) = 2; for n > 0, a(n+1) is the a(n)-th prime after a(n).

Offset 1, canonical program `A093502.P7956115543108727931`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093502 (n : ℕ) : ℤ :=
  A093502.P7956115543108727931.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093502.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A093581.P8575942353686549720

`4*A061549(n)`
-/

namespace A093581.P8575942353686549720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A061549 n

end

end A093581.P8575942353686549720

noncomputable section

/-- A093581: Numerators of odd moments in the distribution of chord lengths for picked at random on the circumference of a unit circle.

Offset 1, canonical program `A093581.P8575942353686549720`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093581 (n : ℕ) : ℤ :=
  A093581.P8575942353686549720.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093581.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A093659.P5890510302390266350

`A000120(n)!`
-/

namespace A093659.P5890510302390266350
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A000120 n).toNat

end

end A093659.P5890510302390266350

noncomputable section

/-- A093659: First column of lower triangular matrix A093658; factorial of the number of 1's in binary expansion of n.

Offset 0, canonical program `A093659.P5890510302390266350`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093659 (n : ℕ) : ℤ :=
  (A093659.P5890510302390266350.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093659.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A093803.P6708475165521758842

`A000265(A032742(n+1))`
-/

namespace A093803.P6708475165521758842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A032742 (n + 1)).toNat

end

end A093803.P6708475165521758842

noncomputable section

/-- A093803: Greatest odd proper divisor of n; a(1)=1.

Offset 1, canonical program `A093803.P6708475165521758842`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093803 (n : ℕ) : ℤ :=
  A093803.P6708475165521758842.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093803.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A093817.P10961853332067796385

`A006530(A036563(n+2))`
-/

namespace A093817.P10961853332067796385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A036563 (n + 2)).toNat

end

end A093817.P10961853332067796385

noncomputable section

/-- A093817: Largest prime factor of 2^n-3.

Offset 2, canonical program `A093817.P10961853332067796385`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093817 (n : ℕ) : ℤ :=
  A093817.P10961853332067796385.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A093817.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A094474.P5728663512082856571

`A006530(A007689(n+1))`
-/

namespace A094474.P5728663512082856571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A007689 (n + 1)).toNat

end

end A094474.P5728663512082856571

noncomputable section

/-- A094474: a(n) is the largest prime factor of 2^n + 3^n.

Offset 1, canonical program `A094474.P5728663512082856571`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A094474 (n : ℕ) : ℤ :=
  A094474.P5728663512082856571.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A094474.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A095124.P2733019777204179774

`A033844(2^n)`
-/

namespace A095124.P2733019777204179774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033844 (2 ^ n)

end

end A095124.P2733019777204179774

noncomputable section

/-- A095124: a(n) = prime(2^(2^n)).

Offset 0, canonical program `A095124.P2733019777204179774`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A095124 (n : ℕ) : ℤ :=
  A095124.P2733019777204179774.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A095124.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A095233.P12555546131037091696

`a(n-1)+A013939(n+1)` with `a(0)=1`
-/

namespace A095233.P12555546131037091696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A013939 (n + 1)

end

end A095233.P12555546131037091696

noncomputable section

/-- A095233: a(n) = a(n-1) + Sum(floor(n/p): p prime), a(1) = 1.

Offset 1, canonical program `A095233.P12555546131037091696`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A095233 (n : ℕ) : ℤ :=
  A095233.P12555546131037091696.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A095233.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096015.P7351804068797384151

`A096014(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A096015.P7351804068797384151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096014 (n + 1) : ℚ) / 2

end

end A096015.P7351804068797384151

noncomputable section

/-- A096015: a(n) = A096014(n) / 2.

Offset 1, canonical program `A096015.P7351804068797384151`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096015 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A096015.P7351804068797384151.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096015.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096058.P15095193995148871617

`A006530(A002627(n+1))`
-/

namespace A096058.P15095193995148871617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A002627 (n + 1)).toNat

end

end A096058.P15095193995148871617

noncomputable section

/-- A096058: a(1) = 1, a(n) = largest prime divisor of b(n), where b(1) = 1, b(n) = n*b(n-1) + 1 = A002627(n).

Offset 1, canonical program `A096058.P15095193995148871617`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096058 (n : ℕ) : ℤ :=
  A096058.P15095193995148871617.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096058.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096060.P1960581539626183162

`A007663(n+3)/3`
-/

namespace A096060.P1960581539626183162
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007663 (n + 3) : ℚ) / 3

end

end A096060.P1960581539626183162

noncomputable section

/-- A096060: (2^(p-1)-1)/(3*p) where p = prime(n).

Offset 3, canonical program `A096060.P1960581539626183162`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096060 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A096060.P1960581539626183162.a (n - 3))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096060.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096143.P14316011638880613569

`ceil(A001008(n+1)/A002805(n+1))`
-/

namespace A096143.P14316011638880613569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001008 (n + 1) : ℚ) / (A002805 (n + 1) : ℚ)⌉

end

end A096143.P14316011638880613569

noncomputable section

/-- A096143: a(n) = ceiling(Sum_{i=1..n} 1/i).

Offset 1, canonical program `A096143.P14316011638880613569`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096143 (n : ℕ) : ℤ :=
  A096143.P14316011638880613569.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096143.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096277.P17564688573804244660

`A001043(n+1)+A001043(n+2)`
-/

namespace A096277.P17564688573804244660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) + A001043 (n + 2)

end

end A096277.P17564688573804244660

noncomputable section

/-- A096277: Sum of successive sums of successive primes: a(n) = s(n) + s(n+1) where s(n) = prime(n) + prime(n+1) (A001043).

Offset 1, canonical program `A096277.P17564688573804244660`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096277 (n : ℕ) : ℤ :=
  A096277.P17564688573804244660.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096277.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096288.P13797560073647368963

`A000120(n)+A053735(n)`
-/

namespace A096288.P13797560073647368963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + A053735 n

end

end A096288.P13797560073647368963

noncomputable section

/-- A096288: Sum of digits of n in bases 2 and 3.

Offset 0, canonical program `A096288.P13797560073647368963`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096288 (n : ℕ) : ℤ :=
  A096288.P13797560073647368963.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096288.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096289.P10983530805932168913

`A000120(n)+A053824(n)`
-/

namespace A096289.P10983530805932168913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + A053824 n

end

end A096289.P10983530805932168913

noncomputable section

/-- A096289: Sum of digits of n in bases 2 and 5.

Offset 0, canonical program `A096289.P10983530805932168913`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096289 (n : ℕ) : ℤ :=
  A096289.P10983530805932168913.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096289.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096321.P9380306192113796125

`A033844(A000040(n+1))`
-/

namespace A096321.P9380306192113796125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033844 (A000040 (n + 1)).toNat

end

end A096321.P9380306192113796125

noncomputable section

/-- A096321: a(n) = prime(2^prime(n)).

Offset 1, canonical program `A096321.P9380306192113796125`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096321 (n : ℕ) : ℤ :=
  A096321.P9380306192113796125.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096321.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096324.P10427354593466631171

`A038833(A000040(n+1))`
-/

namespace A096324.P10427354593466631171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038833 (A000040 (n + 1)).toNat

end

end A096324.P10427354593466631171

noncomputable section

/-- A096324: a(n) = prime(3^prime(n)).

Offset 1, canonical program `A096324.P10427354593466631171`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096324 (n : ℕ) : ℤ :=
  A096324.P10427354593466631171.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096324.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096325.P12168185849377177578

`A119772(A000040(n+1))`
-/

namespace A096325.P12168185849377177578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119772 (A000040 (n + 1)).toNat

end

end A096325.P12168185849377177578

noncomputable section

/-- A096325: a(n) = prime(4^prime(n)).

Offset 1, canonical program `A096325.P12168185849377177578`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096325 (n : ℕ) : ℤ :=
  A096325.P12168185849377177578.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096325.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096326.P10563604204036775217

`A055680(A000040(n+1))`
-/

namespace A096326.P10563604204036775217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055680 (A000040 (n + 1)).toNat

end

end A096326.P10563604204036775217

noncomputable section

/-- A096326: a(n) = prime(5^prime(n)).

Offset 1, canonical program `A096326.P10563604204036775217`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096326 (n : ℕ) : ℤ :=
  A096326.P10563604204036775217.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096326.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096334.P1883000159483682659

`A002110(row(n))/A002110(col(n))`
-/

namespace A096334.P1883000159483682659
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (SequenceMachineLib.triRow n) : ℚ) / (A002110 (SequenceMachineLib.triCol n) : ℚ)

end

end A096334.P1883000159483682659

noncomputable section

/-- A096334: Triangle read by rows: T(n,k) = prime(n)#/prime(k)#, 0<=k<=n.

Offset 0, canonical program `A096334.P1883000159483682659`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096334 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A096334.P1883000159483682659.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096334.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096494.P552534159965664402

`2*A000006(n+1)`
-/

namespace A096494.P552534159965664402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000006 (n + 1)

end

end A096494.P552534159965664402

noncomputable section

/-- A096494: Largest value in the periodic part of the continued fraction of sqrt(prime(n)).

Offset 1, canonical program `A096494.P552534159965664402`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096494 (n : ℕ) : ℤ :=
  A096494.P552534159965664402.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096494.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A096662.P12573431005364411900

`A007501(n+1)`
-/

namespace A096662.P12573431005364411900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007501 (n + 1)

end

end A096662.P12573431005364411900

noncomputable section

/-- A096662: Least nontrivial n-tuply triangular number.

Offset 1, canonical program `A096662.P12573431005364411900`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096662 (n : ℕ) : ℤ :=
  A096662.P12573431005364411900.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A096662.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097017.P15742144128177953416

`A084301(5*(n+1))`
-/

namespace A097017.P15742144128177953416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084301 (5 * (n + 1))

end

end A097017.P15742144128177953416

noncomputable section

/-- A097017: a(n) = sigma(5*n) modulo 6.

Offset 1, canonical program `A097017.P15742144128177953416`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097017 (n : ℕ) : ℤ :=
  A097017.P15742144128177953416.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097017.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097022.P6513166181426899163

`(A065765(n+1)-3)/6`
-/

namespace A097022.P6513166181426899163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065765 (n + 1) - 3 : ℚ) / 6

end

end A097022.P6513166181426899163

noncomputable section

/-- A097022: a(n) = (sigma(2n^2)-3)/6.

Offset 1, canonical program `A097022.P6513166181426899163`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097022 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A097022.P6513166181426899163.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097022.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097246.P2470047970217943753

`A003961(A000188(n+1))*A007913(n+1)`
-/

namespace A097246.P2470047970217943753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A000188 (n + 1)).toNat * A007913 (n + 1)

end

end A097246.P2470047970217943753

noncomputable section

/-- A097246: Replace factors of n that are squares of a prime with the prime succeeding this prime.

Offset 1, canonical program `A097246.P2470047970217943753`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097246 (n : ℕ) : ℤ :=
  A097246.P2470047970217943753.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097246.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097431.P15092973135870859049

`floor(sqrt(A069484(n+1)))`
-/

namespace A097431.P15092973135870859049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A069484 (n + 1))

end

end A097431.P15092973135870859049

noncomputable section

/-- A097431: Integer part of the hypotenuse of right triangles with consecutive prime legs.

Offset 1, canonical program `A097431.P15092973135870859049`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097431 (n : ℕ) : ℤ :=
  A097431.P15092973135870859049.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097431.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097499.P17050933069722058923

`A053089(n+1)+A078422(n+1)`
-/

namespace A097499.P17050933069722058923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053089 (n + 1) + A078422 (n + 1)

end

end A097499.P17050933069722058923

noncomputable section

/-- A097499: Numbers of the form p^q + q^p where p and q are consecutive primes.

Offset 1, canonical program `A097499.P17050933069722058923`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097499 (n : ℕ) : ℤ :=
  A097499.P17050933069722058923.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097499.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097508.P15482133836038292803

`A001951(n)-n`
-/

namespace A097508.P15482133836038292803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n - (n : ℤ)

end

end A097508.P15482133836038292803

noncomputable section

/-- A097508: a(n) = floor(n*(sqrt(2)-1)).

Offset 0, canonical program `A097508.P15482133836038292803`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097508 (n : ℕ) : ℤ :=
  A097508.P15482133836038292803.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097508.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097662.P16094723525980984548

`A002720(n)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A097662.P16094723525980984548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002720 n - 1

end

end A097662.P16094723525980984548

noncomputable section

/-- A097662: a(n) = A002720(n) - 1.

Offset 0, canonical program `A097662.P16094723525980984548`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097662 (n : ℕ) : ℤ :=
  A097662.P16094723525980984548.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097662.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A098037.P1041668013125865311

`A001222(A001043(n+1))`
-/

namespace A098037.P1041668013125865311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001043 (n + 1)).toNat

end

end A098037.P1041668013125865311

noncomputable section

/-- A098037: Number of prime divisors, counted with multiplicity, of the sum of two consecutive primes.

Offset 1, canonical program `A098037.P1041668013125865311`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098037 (n : ℕ) : ℤ :=
  A098037.P1041668013125865311.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098037.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A098090.P13715726592348268082

`A113935(n+2)/2`
-/

namespace A098090.P13715726592348268082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113935 (n + 2) : ℚ) / 2

end

end A098090.P13715726592348268082

noncomputable section

/-- A098090: Numbers k such that 2k-3 is prime.

Offset 1, canonical program `A098090.P13715726592348268082`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098090 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A098090.P13715726592348268082.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098090.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A098631.P1525538453779806370

`2^n*A020556(n)`
-/

namespace A098631.P1525538453779806370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A020556 n

end

end A098631.P1525538453779806370

noncomputable section

/-- A098631: Consider the family of directed multigraphs enriched by the species of parts. Sequence gives number of those multigraphs with n labeled arcs.

Offset 0, canonical program `A098631.P1525538453779806370`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098631 (n : ℕ) : ℤ :=
  A098631.P1525538453779806370.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098631.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A098764.P1450263935949736531

`A062234(n+1)+A000040(n+1)`
-/

namespace A098764.P1450263935949736531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062234 (n + 1) + A000040 (n + 1)

end

end A098764.P1450263935949736531

noncomputable section

/-- A098764: a(n) = 3p - q where p and q are consecutive primes.

Offset 1, canonical program `A098764.P1450263935949736531`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098764 (n : ℕ) : ℤ :=
  A098764.P1450263935949736531.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098764.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A098802.P17735371602114723446

`A006530(A007318(n))`
-/

namespace A098802.P17735371602114723446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A007318 n).toNat

end

end A098802.P17735371602114723446

noncomputable section

/-- A098802: Greatest prime factors in Pascal's triangle (read by rows).

Offset 0, canonical program `A098802.P17735371602114723446`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098802 (n : ℕ) : ℤ :=
  A098802.P17735371602114723446.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098802.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A098890.P17272869798312743783

`A098602(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A098890.P17272869798312743783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098602 n + 1

end

end A098890.P17272869798312743783

noncomputable section

/-- A098890: a(n) = A001652(n)*A046090(n)+1 = A098602(n)+1.

Offset 0, canonical program `A098890.P17272869798312743783`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098890 (n : ℕ) : ℤ :=
  A098890.P17272869798312743783.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A098890.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099244.P823863561371780859

`gcd(A070939(n+1), A000120(n+1))`
-/

namespace A099244.P823863561371780859
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A070939 (n + 1)) (A000120 (n + 1))

end

end A099244.P823863561371780859

noncomputable section

/-- A099244: Greatest common divisor of length of n in binary representation and its number of ones.

Offset 1, canonical program `A099244.P823863561371780859`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099244 (n : ℕ) : ℤ :=
  (A099244.P823863561371780859.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099244.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099246.P5806609912808460663

`A070939(n)/gcd(A070939(n), A000120(n))`
-/

namespace A099246.P5806609912808460663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070939 n : ℚ) / (Int.gcd (A070939 n) (A000120 n) : ℚ)

end

end A099246.P5806609912808460663

noncomputable section

/-- A099246: Denominator of relative frequency of number of ones in the binary representation of n.

Offset 0, canonical program `A099246.P5806609912808460663`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099246 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A099246.P5806609912808460663.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099246.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099375.P13700148065993022910

`2*A004736(n+1)-1`
-/

namespace A099375.P13700148065993022910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004736 (n + 1) - 1

end

end A099375.P13700148065993022910

noncomputable section

/-- A099375: Sequence matrix for odd numbers.

Offset 0, canonical program `A099375.P13700148065993022910`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099375 (n : ℕ) : ℤ :=
  A099375.P13700148065993022910.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099375.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099584.P17919373969718200762

`A007949(A006093(n+1))`
-/

namespace A099584.P17919373969718200762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A006093 (n + 1)).toNat

end

end A099584.P17919373969718200762

noncomputable section

/-- A099584: Exponent of 3 in factorization of prime(n) - 1.

Offset 1, canonical program `A099584.P17919373969718200762`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099584 (n : ℕ) : ℤ :=
  A099584.P17919373969718200762.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099584.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099638.P15899235441177012148

`A098210(n+1)/15`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A099638.P15899235441177012148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098210 (n + 1) : ℚ) / 15

end

end A099638.P15899235441177012148

noncomputable section

/-- A099638: a(n) = A098210(n)/15.

Offset 1, canonical program `A099638.P15899235441177012148`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099638 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A099638.P15899235441177012148.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099638.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099822.P4941690864949644625

`A005117(2*n+1)`
-/

namespace A099822.P4941690864949644625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (2 * n + 1)

end

end A099822.P4941690864949644625

noncomputable section

/-- A099822: Bisection of A005117.

Offset 1, canonical program `A099822.P4941690864949644625`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099822 (n : ℕ) : ℤ :=
  A099822.P4941690864949644625.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099822.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099835.P17347924561769071639

`A005117(2*(n+1))`
-/

namespace A099835.P17347924561769071639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (2 * (n + 1))

end

end A099835.P17347924561769071639

noncomputable section

/-- A099835: Bisection of A005117.

Offset 1, canonical program `A099835.P17347924561769071639`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099835 (n : ℕ) : ℤ :=
  A099835.P17347924561769071639.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099835.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099884.P15567766785827251283

`2^(row(n)-col(n))*A001317(col(n))`
-/

namespace A099884.P15567766785827251283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (A001317 (SequenceMachineLib.triCol n) : ℚ)

end

end A099884.P15567766785827251283

noncomputable section

/-- A099884: XOR difference triangle of the powers of 2, read by rows; Square array A(row,col): A(0,col) = 2^col, A(row,col) = A048724(A(row-1, col)) for row > 0, read by descending antidiagonals.

Offset 0, canonical program `A099884.P15567766785827251283`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099884 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A099884.P15567766785827251283.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099884.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A099885.P5795883260777038836

`2^floor((n+1)/2)*A001317(floor(n/2))`
-/

namespace A099885.P5795883260777038836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n + 1 : ℚ) / 2⌋ : ℤ) * (A001317 ⌊(n : ℚ) / 2⌋.toNat : ℚ)

end

end A099885.P5795883260777038836

noncomputable section

/-- A099885: Central terms of the rows of the XOR difference triangle of the powers of 2 (A099884) so that a(n) = A099884(n, floor(n/2)).

Offset 0, canonical program `A099885.P5795883260777038836`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099885 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A099885.P5795883260777038836.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A099885.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100112.P5701663947279075001

`(A013928(n+1)+1)*A008966(n+1)`
-/

namespace A100112.P5701663947279075001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A013928 (n + 1) + 1) * A008966 (n + 1)

end

end A100112.P5701663947279075001

noncomputable section

/-- A100112: If n is the k-th squarefree number then a(n) = k, otherwise a(n) = 0.

Offset 1, canonical program `A100112.P5701663947279075001`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100112 (n : ℕ) : ℤ :=
  A100112.P5701663947279075001.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100112.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100279.P5782566387007979265

`A100107(A000032(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A100279.P5782566387007979265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100107 (A000032 n).toNat

end

end A100279.P5782566387007979265

noncomputable section

/-- A100279: a(n) = A100107(A000032(n)).

Offset 0, canonical program `A100279.P5782566387007979265`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100279 (n : ℕ) : ℤ :=
  A100279.P5782566387007979265.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100279.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100448.P17514214927403473574

`(A071778(n+1)-1)/6`
-/

namespace A100448.P17514214927403473574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071778 (n + 1) - 1 : ℚ) / 6

end

end A100448.P17514214927403473574

noncomputable section

/-- A100448: Number of triples (i,j,k) with 1 <= i <= j < k <= n and gcd{i,j,k} = 1.

Offset 1, canonical program `A100448.P17514214927403473574`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100448 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A100448.P17514214927403473574.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100448.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100481.P9342611058166189309

`A006530(n+1+A000720(n+1))`
-/

namespace A100481.P9342611058166189309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((n + 1 : ℤ) + A000720 (n + 1)).toNat

end

end A100481.P9342611058166189309

noncomputable section

/-- A100481: Greatest prime factor in A095117(n).

Offset 1, canonical program `A100481.P9342611058166189309`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100481 (n : ℕ) : ℤ :=
  A100481.P9342611058166189309.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100481.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100524.P10413848405040349971

`A000262(n+1)*A000296(n+1)`
-/

namespace A100524.P10413848405040349971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000262 (n + 1) * A000296 (n + 1)

end

end A100524.P10413848405040349971

noncomputable section

/-- A100524: a(n) = ( Sum_{k=0..n} (-1)^(n-k)*binomial(n, k)*Bell(k) )*( Sum_{k=1..n} (k-1)!*binomial(n-1, k-1)*binomial(n, k-1) ).

Offset 1, canonical program `A100524.P10413848405040349971`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100524 (n : ℕ) : ℤ :=
  A100524.P10413848405040349971.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100524.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100566.P9068379759931913626

`(A006450(n+2)+A006450(2*(n+2)))/2`
-/

namespace A100566.P9068379759931913626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006450 (n + 2) + A006450 (2 * (n + 2)) : ℚ) / 2

end

end A100566.P9068379759931913626

noncomputable section

/-- A100566: 2*a(n) = prime(prime(n)) + prime(prime(2n)).

Offset 2, canonical program `A100566.P9068379759931913626`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100566 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A100566.P9068379759931913626.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100566.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100567.P7524990123290842635

`A006450(A032766(n+1))`
-/

namespace A100567.P7524990123290842635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A032766 (n + 1)).toNat

end

end A100567.P7524990123290842635

noncomputable section

/-- A100567: Prime-indexed primes as n runs through the integers congruent to 0 or 1 mod 3.

Offset 1, canonical program `A100567.P7524990123290842635`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100567 (n : ℕ) : ℤ :=
  A100567.P7524990123290842635.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100567.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100803.P18284078702291543981

`2*A001223(n+1)-1`
-/

namespace A100803.P18284078702291543981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001223 (n + 1) - 1

end

end A100803.P18284078702291543981

noncomputable section

/-- A100803: A100802(m) where A100802(m) > A100802(m-1).

Offset 1, canonical program `A100803.P18284078702291543981`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100803 (n : ℕ) : ℤ :=
  A100803.P18284078702291543981.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100803.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A100892.P5668575000177681908

`A088837(n+1)-1`
-/

namespace A100892.P5668575000177681908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088837 (n + 1) - 1

end

end A100892.P5668575000177681908

noncomputable section

/-- A100892: a(n) = (2*n-1) XOR (2*n+1), bitwise.

Offset 1, canonical program `A100892.P5668575000177681908`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100892 (n : ℕ) : ℤ :=
  A100892.P5668575000177681908.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A100892.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A101226.P14289836999690369146

`A000720(A101225(n+1))`
-/

namespace A101226.P14289836999690369146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A101225 (n + 1)).toNat

end

end A101226.P14289836999690369146

noncomputable section

/-- A101226: Numbers formed by the fourth nesting of pi(10^n).

Offset 1, canonical program `A101226.P14289836999690369146`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101226 (n : ℕ) : ℤ :=
  A101226.P14289836999690369146.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101226.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A101340.P17215631478577904943

`A051674(n+1)+A000040(n+1)`
-/

namespace A101340.P17215631478577904943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051674 (n + 1) + A000040 (n + 1)

end

end A101340.P17215631478577904943

noncomputable section

/-- A101340: a(n) = p^p + p, with p = prime(n).

Offset 1, canonical program `A101340.P17215631478577904943`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101340 (n : ℕ) : ℤ :=
  A101340.P17215631478577904943.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101340.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A101799.P18286270317429535391

`A055209(n)*A002720(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101799.P18286270317429535391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055209 n * A002720 (n + 1)

end

end A101799.P18286270317429535391

noncomputable section

/-- A101799: a(n)= det[A000522(i+j+1)], i,j=0...n, is the Hankel determinant of order n+1 of the arrangements numbers, s. A000522; a(n) = product( (p!)^2,p=0..n )*(n+1)!*LaguerreL(n+1,0,-1), n=0,1..., where LaguerreL(n,lambda,x) are generalized Laguerre polynomials; a(n)=A055209(n)*A002720(n+1);.

Offset 0, canonical program `A101799.P18286270317429535391`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101799 (n : ℕ) : ℤ :=
  A101799.P18286270317429535391.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101799.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A101800.P11975487397842622249

`abs(A055209(n)*A009940(n+1))`
-/

namespace A101800.P11975487397842622249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A055209 n * A009940 (n + 1)|

end

end A101800.P11975487397842622249

noncomputable section

/-- A101800: a(n)= abs(det[A000166(i+j+1)]), i,j=0...n, is the absolute value of the Hankel determinant of order n+1 of the derangements numbers, cf. A000166.

Offset 0, canonical program `A101800.P11975487397842622249`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101800 (n : ℕ) : ℤ :=
  A101800.P11975487397842622249.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101800.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A101926.P10081112457634097054

`2^A101925(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101926.P10081112457634097054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A101925 n : ℤ)

end

end A101926.P10081112457634097054

noncomputable section

/-- A101926: a(n) = 2^A101925(n).

Offset 0, canonical program `A101926.P10081112457634097054`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101926 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A101926.P10081112457634097054.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101926.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102068.P17693975610551222381

`A000142(A006530(n+1))`
-/

namespace A102068.P17693975610551222381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (A006530 (n + 1)).toNat

end

end A102068.P17693975610551222381

noncomputable section

/-- A102068: a(n) = P(n)!, where P(n) is the largest prime factor of n (with a(1) = 1).

Offset 1, canonical program `A102068.P17693975610551222381`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102068 (n : ℕ) : ℤ :=
  A102068.P17693975610551222381.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102068.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102377.P13436876123217032879

`10^A000120(n)`
-/

namespace A102377.P13436876123217032879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (A000120 n : ℤ)

end

end A102377.P13436876123217032879

noncomputable section

/-- A102377: Gould's sequence A001316 in binary.

Offset 0, canonical program `A102377.P13436876123217032879`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102377 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102377.P13436876123217032879.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102377.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102389.P14110874914439114042

`(1+floor(n/2))*(1+(-1)^A000120(n))/2`
-/

namespace A102389.P14110874914439114042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + ⌊(n : ℚ) / 2⌋ : ℚ) * (1 + (-1 : ℚ) ^ (A000120 n : ℤ)) / 2

end

end A102389.P14110874914439114042

noncomputable section

/-- A102389: An evil count.

Offset 0, canonical program `A102389.P14110874914439114042`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102389 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102389.P14110874914439114042.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102389.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102390.P3960873466461559496

`(1+floor(n/2))*(1-(-1)^A000120(n))/2`
-/

namespace A102390.P3960873466461559496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + ⌊(n : ℚ) / 2⌋ : ℚ) * (1 - (-1 : ℚ) ^ (A000120 n : ℤ)) / 2

end

end A102390.P3960873466461559496

noncomputable section

/-- A102390: An odious count.

Offset 0, canonical program `A102390.P3960873466461559496`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102390 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102390.P3960873466461559496.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102390.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102393.P8577092184968738453

`(n+1)*(1+(-1)^A000120(n))/2`
-/

namespace A102393.P8577092184968738453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (1 + (-1 : ℚ) ^ (A000120 n : ℤ)) / 2

end

end A102393.P8577092184968738453

noncomputable section

/-- A102393: A wicked evil sequence.

Offset 0, canonical program `A102393.P8577092184968738453`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102393 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102393.P8577092184968738453.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102393.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102394.P12165741716525845284

`(n+1)*(1-(-1)^A000120(n))/2`
-/

namespace A102394.P12165741716525845284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (1 - (-1 : ℚ) ^ (A000120 n : ℤ)) / 2

end

end A102394.P12165741716525845284

noncomputable section

/-- A102394: A wicked odious sequence.

Offset 0, canonical program `A102394.P12165741716525845284`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102394 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102394.P12165741716525845284.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102394.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102693.P8278738889318132967

`1/2*A065866(n+1)`
-/

namespace A102693.P8278738889318132967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A065866 (n + 1) : ℚ)

end

end A102693.P8278738889318132967

noncomputable section

/-- A102693: a(n) is the number of digraphs (not allowing loops) with vertices 1,2,...,n that have a unique Eulerian tour (up to cyclic shift).

Offset 2, canonical program `A102693.P8278738889318132967`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102693 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102693.P8278738889318132967.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102693.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A103273.P17726968227500803508

`A061358(A000040(n+1)-1)`
-/

namespace A103273.P17726968227500803508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (A000040 (n + 1) - 1).toNat

end

end A103273.P17726968227500803508

noncomputable section

/-- A103273: Number of ways of writing prime(n)-1 in the form prime(i)+prime(j).

Offset 1, canonical program `A103273.P17726968227500803508`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A103273 (n : ℕ) : ℤ :=
  A103273.P17726968227500803508.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A103273.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A103326.P15150555984287749825

`5*A088545(n+1)`
-/

namespace A103326.P15150555984287749825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A088545 (n + 1)

end

end A103326.P15150555984287749825

noncomputable section

/-- A103326: a(n) = Fibonacci(5n)/Fibonacci(n).

Offset 1, canonical program `A103326.P15150555984287749825`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A103326 (n : ℕ) : ℤ :=
  A103326.P15150555984287749825.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A103326.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A103855.P16581451660380685307

`A039716(n+1)-A002110(n+1)+1`
-/

namespace A103855.P16581451660380685307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039716 (n + 1) - A002110 (n + 1) + 1

end

end A103855.P16581451660380685307

noncomputable section

/-- A103855: a(n) = prime(n)! - prime(n)# + 1.

Offset 1, canonical program `A103855.P16581451660380685307`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A103855 (n : ℕ) : ℤ :=
  A103855.P16581451660380685307.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A103855.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A104002.P1106834138281463142

`A004736(n+1)*A002260(n+1)^(A004736(n+1)-1)`
-/

namespace A104002.P1106834138281463142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) * (A002260 (n + 1) : ℚ) ^ (A004736 (n + 1) - 1 : ℤ)

end

end A104002.P1106834138281463142

noncomputable section

/-- A104002: Triangle T(n,k) read by rows: number of permutations in S_n avoiding all k-length patterns that start with 1 except one fixed pattern and containing it exactly once.

Offset 2, canonical program `A104002.P1106834138281463142`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104002 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A104002.P1106834138281463142.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104002.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A104128.P7921980219623975117

`A000040(n+1)+A104126(n+1)`
-/

namespace A104128.P7921980219623975117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A104126 (n + 1)

end

end A104128.P7921980219623975117

noncomputable section

/-- A104128: a(n) = p + p^(p+1), where p = prime(n).

Offset 1, canonical program `A104128.P7921980219623975117`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104128 (n : ℕ) : ℤ :=
  A104128.P7921980219623975117.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104128.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A104357.P12046058181516214273

`(a(n-1)+1)*A006530(n+1)-1` with `a(0)=0`
-/

namespace A104357.P12046058181516214273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) + 1) * A006530 (n + 1) - 1

end

end A104357.P12046058181516214273

noncomputable section

/-- A104357: a(n) = A104350(n) - 1.

Offset 1, canonical program `A104357.P12046058181516214273`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104357 (n : ℕ) : ℤ :=
  A104357.P12046058181516214273.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104357.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A104365.P16239871047684487656

`(a(n-1)-1)*A006530(n+1)+1` with `a(0)=2`
-/

namespace A104365.P16239871047684487656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (a (n - 1) - 1) * A006530 (n + 1) + 1

end

end A104365.P16239871047684487656

noncomputable section

/-- A104365: a(n) = A104350(n) + 1.

Offset 1, canonical program `A104365.P16239871047684487656`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104365 (n : ℕ) : ℤ :=
  A104365.P16239871047684487656.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104365.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A104588.P1591008191025370823

`A034386(A000196(n+1))`
-/

namespace A104588.P1591008191025370823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (A000196 (n + 1)).toNat

end

end A104588.P1591008191025370823

noncomputable section

/-- A104588: Product of primes less than or equal to sqrt(n).

Offset 1, canonical program `A104588.P1591008191025370823`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104588 (n : ℕ) : ℤ :=
  A104588.P1591008191025370823.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104588.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A104887.P16520352266867439420

`A000040(A004736(n+1))`
-/

namespace A104887.P16520352266867439420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A004736 (n + 1)).toNat

end

end A104887.P16520352266867439420

noncomputable section

/-- A104887: Triangle T(n,k) = (n-k+1)-th prime, read by rows.

Offset 1, canonical program `A104887.P16520352266867439420`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104887 (n : ℕ) : ℤ :=
  A104887.P16520352266867439420.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104887.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A105220.P13322071171121659733

`2-A088917(n)`
-/

namespace A105220.P13322071171121659733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A088917 n

end

end A105220.P13322071171121659733

noncomputable section

/-- A105220: Trajectory of 1 under the morphism 1->{1,2,1}, 2->{2,2,2}.

Offset 0, canonical program `A105220.P13322071171121659733`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105220 (n : ℕ) : ℤ :=
  A105220.P13322071171121659733.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105220.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A105562.P6610698790544844903

`A000040(A006530(n+1))`
-/

namespace A105562.P6610698790544844903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A006530 (n + 1)).toNat

end

end A105562.P6610698790544844903

noncomputable section

/-- A105562: a(n) is the prime whose index is the greatest prime factor of n, for n >1; a(1)=2.

Offset 1, canonical program `A105562.P6610698790544844903`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105562 (n : ℕ) : ℤ :=
  A105562.P6610698790544844903.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105562.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A105800.P16311660683541653825

`A000045(A032742(n+1))`
-/

namespace A105800.P16311660683541653825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A032742 (n + 1)).toNat

end

end A105800.P16311660683541653825

noncomputable section

/-- A105800: Greatest Fibonacci number that is a proper divisor of the n-th Fibonacci number; a(1) = a(2) = 1.

Offset 1, canonical program `A105800.P16311660683541653825`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105800 (n : ℕ) : ℤ :=
  A105800.P16311660683541653825.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105800.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A106033.P11683275331328434839

`A080883(A033286(n+1))`
-/

namespace A106033.P11683275331328434839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080883 (A033286 (n + 1)).toNat

end

end A106033.P11683275331328434839

noncomputable section

/-- A106033: a(n) is the least number k such that n*prime(n)+k is a perfect square.

Offset 1, canonical program `A106033.P11683275331328434839`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A106033 (n : ℕ) : ℤ :=
  A106033.P11683275331328434839.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A106033.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A106271.P8734074727395476678

`1-A014138(n)`
-/

namespace A106271.P8734074727395476678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A014138 n

end

end A106271.P8734074727395476678

noncomputable section

/-- A106271: Row sums of number triangle A106270.

Offset 0, canonical program `A106271.P8734074727395476678`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A106271 (n : ℕ) : ℤ :=
  A106271.P8734074727395476678.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A106271.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A106640.P13671692357537978349

`A000108(n+1)-A005043(n+1)`
-/

namespace A106640.P13671692357537978349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 1) - A005043 (n + 1)

end

end A106640.P13671692357537978349

noncomputable section

/-- A106640: Row sums of A059346.

Offset 0, canonical program `A106640.P13671692357537978349`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A106640 (n : ℕ) : ℤ :=
  A106640.P13671692357537978349.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A106640.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A107079.P8145768499534566836

`1+A013928(n+1)`
-/

namespace A107079.P8145768499534566836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A013928 (n + 1)

end

end A107079.P8145768499534566836

noncomputable section

/-- A107079: Minimal number of squared primes in a squarefree gap of length n.

Offset 1, canonical program `A107079.P8145768499534566836`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107079 (n : ℕ) : ℤ :=
  A107079.P8145768499534566836.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107079.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A107251.P18036125735927967973

`A079478(n)/A000142(n+1)`
-/

namespace A107251.P18036125735927967973
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079478 n : ℚ) / (A000142 (n + 1) : ℚ)

end

end A107251.P18036125735927967973

noncomputable section

/-- A107251: Supercatalan numbers SF(2n)/(SF(n)*SF(n+1)) where SF is the superfactorial function A000178.

Offset 0, canonical program `A107251.P18036125735927967973`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107251 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A107251.P18036125735927967973.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107251.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A107681.P6693878412057773898

`A005836(A062050(n+2))`
-/

namespace A107681.P6693878412057773898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (A062050 (n + 2)).toNat

end

end A107681.P6693878412057773898

noncomputable section

/-- A107681: Repeat(first 2^k numbers with no 2 in ternary representation) for k>0.

Offset 1, canonical program `A107681.P6693878412057773898`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107681 (n : ℕ) : ℤ :=
  A107681.P6693878412057773898.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107681.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A107891.P7884879305984148283

`(A000330(n+2)*A000538(n+2)-A000537(n+2)²)/4`
-/

namespace A107891.P7884879305984148283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000330 (n + 2) * A000538 (n + 2) - A000537 (n + 2) ^ 2 : ℚ) / 4

end

end A107891.P7884879305984148283

noncomputable section

/-- A107891: a(n) = (n+1)*(n+2)^2*(n+3)^2*(n+4)*(3n^2 + 15n + 20)/2880.

Offset 0, canonical program `A107891.P7884879305984148283`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107891 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A107891.P7884879305984148283.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107891.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A107994.P14297671034442261939

`(A141856(n+1)+2)/11`
-/

namespace A107994.P14297671034442261939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141856 (n + 1) + 2 : ℚ) / 11

end

end A107994.P14297671034442261939

noncomputable section

/-- A107994: Numbers n such that 11*n - 2 is prime.

Offset 1, canonical program `A107994.P14297671034442261939`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107994 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A107994.P14297671034442261939.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107994.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A108228.P1519769312143049482

`(A003961(n+1)-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A108228.P1519769312143049482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003961 (n + 1) - 1 : ℚ) / 2

end

end A108228.P1519769312143049482

noncomputable section

/-- A108228: a(n) = (A003961(n) - 1)/2, a permutation of the nonnegative integers.

Offset 1, canonical program `A108228.P1519769312143049482`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A108228 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A108228.P1519769312143049482.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A108228.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A108439.P3831023087060067767

`A108424(col(n)+1)*A027307(row(n)-col(n))`
-/

namespace A108439.P3831023087060067767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108424 (SequenceMachineLib.triCol n + 1) * A027307 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A108439.P3831023087060067767

noncomputable section

/-- A108439: Triangle read by rows: T(n,k) is number of paths from (0,0) to (3n,0) that stay in the first quadrant (but may touch the horizontal axis), consisting of steps u=(2,1), U=(1,2), or d=(1,-1) and having abscissa of first return equal to 3k.

Offset 1, canonical program `A108439.P3831023087060067767`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A108439 (n : ℕ) : ℤ :=
  A108439.P3831023087060067767.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A108439.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A108738.P6258387516833188478

`(n+1)/A078701(n+1)`
-/

namespace A108738.P6258387516833188478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A078701 (n + 1) : ℚ)

end

end A108738.P6258387516833188478

noncomputable section

/-- A108738: a(n) = n/(smallest odd prime divisor of n), if any.

Offset 1, canonical program `A108738.P6258387516833188478`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A108738 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A108738.P6258387516833188478.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A108738.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A109511.P175732434807543170

`A000225(n+1)-A085945(n+1)`
-/

namespace A109511.P175732434807543170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - A085945 (n + 1)

end

end A109511.P175732434807543170

noncomputable section

/-- A109511: Number of subsets of the first n numbers having a common divisor greater than 1.

Offset 1, canonical program `A109511.P175732434807543170`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A109511 (n : ℕ) : ℤ :=
  A109511.P175732434807543170.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A109511.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A109849.P1288347001958710852

`lcm(n+1, a(A080079(n-1)-1))` with `a(0)=1, a(1)=2`
-/

namespace A109849.P1288347001958710852
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm (n + 1) (a (A080079 (n - 1) - 1).toNat)

end

end A109849.P1288347001958710852

noncomputable section

/-- A109849: a(1) = 1, a(2) = 2; a(n) = lcm(n, a(n-2)), a(n+1) = lcm((n+1), a(n-3)) and so on until a(2n-1) = lcm(2n-1, a(1)). Then a(2n) = lcm(2n, a(2n-2)) and so on.

Offset 1, canonical program `A109849.P1288347001958710852`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A109849 (n : ℕ) : ℤ :=
  (A109849.P1288347001958710852.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A109849.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A110257.P16520114715403784889

`(4*n+1)*A002894(n)/4^A000120(n)`
-/

namespace A110257.P16520114715403784889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n + 1 : ℤ) * A002894 n : ℚ) / (4 : ℚ) ^ (A000120 n : ℤ)

end

end A110257.P16520114715403784889

noncomputable section

/-- A110257: Numerators in the coefficients that form the odd-indexed partial quotients of the continued fraction representation of the inverse tangent of 1/x.

Offset 1, canonical program `A110257.P16520114715403784889`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110257 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A110257.P16520114715403784889.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110257.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A110276.P10016067446142762585

`∑{#}[n, A000984(#)*A006318(n-#)]`
-/

namespace A110276.P10016067446142762585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000984 k * A006318 (n - k)

end

end A110276.P10016067446142762585

noncomputable section

/-- A110276: Convolution of large Schroeder numbers and central binomial coefficients.

Offset 0, canonical program `A110276.P10016067446142762585`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110276 (n : ℕ) : ℤ :=
  A110276.P10016067446142762585.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110276.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A110390.P9353818697883513779

`A000045(n+7)%A004090(n+7)`
-/

namespace A110390.P9353818697883513779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 (n + 7)) (A004090 (n + 7))

end

end A110390.P9353818697883513779

noncomputable section

/-- A110390: a(n) = F(n) mod s(n) where s(n) is the sum of the digits of the n-th Fibonacci number F(n).

Offset 7, canonical program `A110390.P9353818697883513779`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110390 (n : ℕ) : ℤ :=
  A110390.P9353818697883513779.a (n - 7)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110390.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A110423.P9281006074811587055

`(n+2+A151799(n+3))!/(n+2)!`
-/

namespace A110423.P9281006074811587055
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ((n + 2 : ℤ) + A151799 (n + 3)).toNat : ℚ) / (Nat.factorial (n + 2) : ℚ)

end

end A110423.P9281006074811587055

noncomputable section

/-- A110423: a(n) = (n+1)(n+2)...(n+prime(k)) where prime(k) <= n < prime(k+1).

Offset 2, canonical program `A110423.P9281006074811587055`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110423 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A110423.P9281006074811587055.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110423.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A110566.P14389672270171223314

`A003418(n+1)/A002805(n+1)`
-/

namespace A110566.P14389672270171223314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 (n + 1) : ℚ) / (A002805 (n + 1) : ℚ)

end

end A110566.P14389672270171223314

noncomputable section

/-- A110566: a(n) = lcm{1,2,...,n}/denominator of harmonic number H(n).

Offset 1, canonical program `A110566.P14389672270171223314`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110566 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A110566.P14389672270171223314.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110566.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A110711.P4221447329798574826

`A110706(n+1)-A110707(n+1)`
-/

namespace A110711.P4221447329798574826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110706 (n + 1) - A110707 (n + 1)

end

end A110711.P4221447329798574826

noncomputable section

/-- A110711: Number of linear arrangements of n blue, n red and n green items such that first and last elements have the same color but there are no adjacent items of the same color.

Offset 1, canonical program `A110711.P4221447329798574826`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110711 (n : ℕ) : ℤ :=
  A110711.P4221447329798574826.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A110711.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A075677.P6882598793627865394

`A139391(2*n+1)`
-/

namespace A075677.P6882598793627865394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139391 (2 * n + 1)

end

end A075677.P6882598793627865394

noncomputable section

/-- A075677: Reduced Collatz function R applied to the odd integers: a(n) = R(2n-1), where R(k) = (3k+1)/2^r, with r as large as possible.

Offset 1, canonical program `A075677.P6882598793627865394`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075677 (n : ℕ) : ℤ :=
  A075677.P6882598793627865394.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075677.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A075762.P17672210202542594789

`A001003(A000040(n+2)-1)/A000040(n+2)`
-/

namespace A075762.P17672210202542594789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001003 (A000040 (n + 2) - 1).toNat : ℚ) / (A000040 (n + 2) : ℚ)

end

end A075762.P17672210202542594789

noncomputable section

/-- A075762: A001003(p-1)/p where p runs through the odd primes.

Offset 1, canonical program `A075762.P17672210202542594789`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075762 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A075762.P17672210202542594789.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075762.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A075997.P4978135503421497941

`n-A059851(n)`
-/

namespace A075997.P4978135503421497941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A059851 n

end

end A075997.P4978135503421497941

noncomputable section

/-- A075997: a(n) = [n/2] - [n/3] + [n/4] - [n/5] + [n/6] - ..., where [n/k] = floor(n/k).

Offset 0, canonical program `A075997.P4978135503421497941`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075997 (n : ℕ) : ℤ :=
  A075997.P4978135503421497941.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075997.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077106.P1018111266842401741

`A100196(n)^3`
-/

namespace A077106.P1018111266842401741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 n ^ 3

end

end A077106.P1018111266842401741

noncomputable section

/-- A077106: Largest integer cube <= n^2.

Offset 0, canonical program `A077106.P1018111266842401741`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077106 (n : ℕ) : ℤ :=
  A077106.P1018111266842401741.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077106.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077353.P7669968731459567172

`1+10^A055642(5^n)/5*a(n-1)` with `a(0)=1`
-/

namespace A077353.P7669968731459567172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  1 + (10 : ℚ) ^ (A055642 (5 ^ n) : ℤ) / 5 * a (n - 1)

end

end A077353.P7669968731459567172

noncomputable section

/-- A077353: a(n) = (concatenation in ascending order of divisors of 5^n)/5^n.

Offset 0, canonical program `A077353.P7669968731459567172`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077353 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A077353.P7669968731459567172.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077353.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A077512.P4999606685360311724

`(ceil(sqrt((n+2)*10^(n+1-A055642(n+1))))-1)²`
-/

namespace A077512.P4999606685360311724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌈Real.sqrt ((n + 2 : ℚ) * (10 : ℚ) ^ ((n + 1 : ℤ) - A055642 (n + 1) : ℤ) : ℝ)⌉ - 1) ^ 2

end

end A077512.P4999606685360311724

noncomputable section

/-- A077512: Largest n-digit square beginning with n.

Offset 1, canonical program `A077512.P4999606685360311724`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077512 (n : ℕ) : ℤ :=
  A077512.P4999606685360311724.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A077512.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079295.P17127191197915102483

`A101264(A000040(n+1))`
-/

namespace A079295.P17127191197915102483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (A000040 (n + 1)).toNat

end

end A079295.P17127191197915102483

noncomputable section

/-- A079295: (D(p)-6)/(12p) where D(p) denotes the denominator of the 2p-th Bernoulli number and p runs through the primes.

Offset 1, canonical program `A079295.P17127191197915102483`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079295 (n : ℕ) : ℤ :=
  A079295.P17127191197915102483.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079295.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A079399.P11744366608838967402

`A000120(A121018(n))`
-/

namespace A079399.P11744366608838967402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A121018 n).toNat

end

end A079399.P11744366608838967402

noncomputable section

/-- A079399: Number of dots in Braille representation of n.

Offset 0, canonical program `A079399.P11744366608838967402`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079399 (n : ℕ) : ℤ :=
  A079399.P11744366608838967402.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A079399.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080652.P332993070091390049

`A086377(n+1)+1`
-/

namespace A080652.P332993070091390049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086377 (n + 1) + 1

end

end A080652.P332993070091390049

noncomputable section

/-- A080652: a(1)=2; for n>1, a(n)=a(n-1)+3 if n is already in the sequence, a(n)=a(n-1)+2 otherwise.

Offset 1, canonical program `A080652.P332993070091390049`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080652 (n : ℕ) : ℤ :=
  A080652.P332993070091390049.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080652.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A080995.P4731425660394005863

`A089806(2*n)`
-/

namespace A080995.P4731425660394005863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089806 (2 * n)

end

end A080995.P4731425660394005863

noncomputable section

/-- A080995: Characteristic function of generalized pentagonal numbers A001318.

Offset 0, canonical program `A080995.P4731425660394005863`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080995 (n : ℕ) : ℤ :=
  A080995.P4731425660394005863.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A080995.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A083402.P6360401774885795274

`A002884(n+1)/2^n`
-/

namespace A083402.P6360401774885795274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002884 (n + 1) : ℚ) / (2 ^ n : ℚ)

end

end A083402.P6360401774885795274

noncomputable section

/-- A083402: Let A_n be the upper triangular matrix in the group GL(n,2) that has zero entries below the main diagonal and 1 elsewhere; a(n) is the size of the conjugacy class of this matrix in GL(n,2).

Offset 1, canonical program `A083402.P6360401774885795274`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083402 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A083402.P6360401774885795274.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A083402.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A084854.P13726695903674628097

`(row(n)+1)*10^A055642(col(n)+1)+col(n)+1`
-/

namespace A084854.P13726695903674628097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1 : ℚ) * (10 : ℚ) ^ (A055642 (SequenceMachineLib.triCol n + 1) : ℤ) + (SequenceMachineLib.triCol n + 1 : ℚ)

end

end A084854.P13726695903674628097

noncomputable section

/-- A084854: Triangular array, read by rows: T(n,k) = concatenated decimal representations of n and k, 1<=k<=n.

Offset 1, canonical program `A084854.P13726695903674628097`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084854 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A084854.P13726695903674628097.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084854.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A084855.P17956969381726171491

`(col(n)+1)*10^A055642(row(n)+1)+row(n)+1`
-/

namespace A084855.P17956969381726171491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℚ) * (10 : ℚ) ^ (A055642 (SequenceMachineLib.triRow n + 1) : ℤ) + (SequenceMachineLib.triRow n + 1 : ℚ)

end

end A084855.P17956969381726171491

noncomputable section

/-- A084855: Triangular array, read by rows: T(n,k) = concatenated decimal representations of k and n, 1<=k<=n.

Offset 1, canonical program `A084855.P17956969381726171491`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084855 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A084855.P17956969381726171491.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A084855.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A085090.P1638787628522915575

`(2*(n+1)-1)*A101264(n)`
-/

namespace A085090.P1638787628522915575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) - 1) * A101264 n

end

end A085090.P1638787628522915575

noncomputable section

/-- A085090: If 2n-1 is prime then a(n) = 2n-1, otherwise a(n) = 0.

Offset 1, canonical program `A085090.P1638787628522915575`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A085090 (n : ℕ) : ℤ :=
  A085090.P1638787628522915575.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A085090.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A085410.P7404677664450456928

`∑{d}[n+1, A008683((n+1)/#)*A006128(#)]`
-/

namespace A085410.P7404677664450456928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A006128 d

end

end A085410.P7404677664450456928

noncomputable section

/-- A085410: Total number of parts in all partitions of n into relatively prime parts.

Offset 1, canonical program `A085410.P7404677664450456928`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A085410 (n : ℕ) : ℤ :=
  A085410.P7404677664450456928.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A085410.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A086668.P4494545918892902591

`∑{d}[n+1, A101264(#)]`
-/

namespace A086668.P4494545918892902591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A101264 d

end

end A086668.P4494545918892902591

noncomputable section

/-- A086668: Number of divisors d of n such that 2d+1 is a prime.

Offset 1, canonical program `A086668.P4494545918892902591`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086668 (n : ℕ) : ℤ :=
  A086668.P4494545918892902591.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A086668.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A087737.P13429062211275017798

`(n+1)*(A206332(n+2)-n)+1`
-/

namespace A087737.P13429062211275017798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A206332 (n + 2) - (n : ℤ)) + 1

end

end A087737.P13429062211275017798

noncomputable section

/-- A087737: Value of (n,n+1) concatenated in binary representation.

Offset 1, canonical program `A087737.P13429062211275017798`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087737 (n : ℕ) : ℤ :=
  A087737.P13429062211275017798.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A087737.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088161.P8986286637870394846

`A038572(n)-A006257(n)`
-/

namespace A088161.P8986286637870394846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 n - A006257 n

end

end A088161.P8986286637870394846

noncomputable section

/-- A088161: n rotated one binary place to the right less n rotated one binary place to the left.

Offset 0, canonical program `A088161.P8986286637870394846`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088161 (n : ℕ) : ℤ :=
  A088161.P8986286637870394846.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088161.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088505.P17082275561501425216

`2^n*A007696(n+2)/(n+1)!`
-/

namespace A088505.P17082275561501425216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) * A007696 (n + 2) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A088505.P17082275561501425216

noncomputable section

/-- A088505: a(n) = (2^(3*n-1))/(Integral_{x=0..1} (1-x^4)^n dx).

Offset 1, canonical program `A088505.P17082275561501425216`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088505 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A088505.P17082275561501425216.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088505.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088722.P11633874598815869364

`A129308(n+1)-A059841(n+1)`
-/

namespace A088722.P11633874598815869364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129308 (n + 1) - A059841 (n + 1)

end

end A088722.P11633874598815869364

noncomputable section

/-- A088722: Number of divisors d>1 of n such that d+1 also divides n.

Offset 1, canonical program `A088722.P11633874598815869364`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088722 (n : ℕ) : ℤ :=
  A088722.P11633874598815869364.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088722.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088841.P2753975684504278088

`(49*A268354(n+1)-1)/6`
-/

namespace A088841.P2753975684504278088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (49 * A268354 (n + 1) - 1 : ℚ) / 6

end

end A088841.P2753975684504278088

noncomputable section

/-- A088841: Numerator of the quotient sigma(7*n)/sigma(n).

Offset 1, canonical program `A088841.P2753975684504278088`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088841 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A088841.P2753975684504278088.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088841.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A090442.P10441181462503134609

`2^n*A001003(n+1)`
-/

namespace A090442.P10441181462503134609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001003 (n + 1)

end

end A090442.P10441181462503134609

noncomputable section

/-- A090442: Row sums of array A090452 (s2_{3,2}, scaled (3,2)-Stirling2).

Offset 1, canonical program `A090442.P10441181462503134609`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090442 (n : ℕ) : ℤ :=
  A090442.P10441181462503134609.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090442.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A090864.P15522354428474077468

`n+2+A085141(n)+A111651(n+1)`
-/

namespace A090864.P15522354428474077468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) + A085141 n + A111651 (n + 1)

end

end A090864.P15522354428474077468

noncomputable section

/-- A090864: Complement of generalized pentagonal numbers (A001318).

Offset 1, canonical program `A090864.P15522354428474077468`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090864 (n : ℕ) : ℤ :=
  A090864.P15522354428474077468.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A090864.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A092778.P16093359121593778950

`A000045(n)*10^A055642(A000045(n+1))+A000045(n+1)`
-/

namespace A092778.P16093359121593778950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 n : ℚ) * (10 : ℚ) ^ (A055642 (A000045 (n + 1)).toNat : ℤ) + (A000045 (n + 1) : ℚ)

end

end A092778.P16093359121593778950

noncomputable section

/-- A092778: Concatenate pairs of successive Fibonacci numbers.

Offset 0, canonical program `A092778.P16093359121593778950`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092778 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A092778.P16093359121593778950.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A092778.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A094417.P14890540924971004672

`∑{#}[n, A131689(C(n+1, 2)+#)*4^#]`
-/

namespace A094417.P14890540924971004672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A131689 (Nat.choose (n + 1) 2 + k) * (4 ^ k : ℤ)

end

end A094417.P14890540924971004672

noncomputable section

/-- A094417: Generalized ordered Bell numbers Bo(4,n).

Offset 0, canonical program `A094417.P14890540924971004672`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A094417 (n : ℕ) : ℤ :=
  A094417.P14890540924971004672.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A094417.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A094418.P1811746857204215141

`∑{#}[n, A131689(C(n+1, 2)+#)*5^#]`
-/

namespace A094418.P1811746857204215141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A131689 (Nat.choose (n + 1) 2 + k) * (5 ^ k : ℤ)

end

end A094418.P1811746857204215141

noncomputable section

/-- A094418: Generalized ordered Bell numbers Bo(5,n).

Offset 0, canonical program `A094418.P1811746857204215141`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A094418 (n : ℕ) : ℤ :=
  A094418.P1811746857204215141.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A094418.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A094419.P15130308446203843258

`∑{#}[n, A131689(C(n+1, 2)+#)*6^#]`
-/

namespace A094419.P15130308446203843258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A131689 (Nat.choose (n + 1) 2 + k) * (6 ^ k : ℤ)

end

end A094419.P15130308446203843258

noncomputable section

/-- A094419: Generalized ordered Bell numbers Bo(6,n).

Offset 0, canonical program `A094419.P15130308446203843258`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A094419 (n : ℕ) : ℤ :=
  A094419.P15130308446203843258.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A094419.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A095277.P7816075496942955068

`eq[0, A101264(2*n+1)]`
-/

namespace A095277.P7816075496942955068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A095277.P7816075496942955068

noncomputable section

/-- A095277: Numbers k such that 4*k + 3 is composite.

Offset 1, canonical program `A095277.P7816075496942955068`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091236, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A095277 (n : ℕ) : ℤ :=
  (A095277.P7816075496942955068.a (n - 1) : ℤ)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091236, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A095277.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A097326.P10021405022841991495

`floor((10^A055642(n+1)-1)/(n+1))`
-/

namespace A097326.P10021405022841991495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((10 : ℚ) ^ (A055642 (n + 1) : ℤ) - 1) / (n + 1 : ℚ)⌋

end

end A097326.P10021405022841991495

noncomputable section

/-- A097326: Largest integer m such that m*n has the same decimal digit length as n.

Offset 1, canonical program `A097326.P10021405022841991495`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097326 (n : ℕ) : ℤ :=
  A097326.P10021405022841991495.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097326.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097383.P11124350842977917727

`A123753(n+1)-floor(3*(n+2)/2)`
-/

namespace A097383.P11124350842977917727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123753 (n + 1) - ⌊(3 * (n + 2) : ℚ) / 2⌋

end

end A097383.P11124350842977917727

noncomputable section

/-- A097383: Minimum total number of comparisons to find each of the values 1 through n using a binary search with 3-way comparisons (less than, equal and greater than).

Offset 1, canonical program `A097383.P11124350842977917727`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097383 (n : ℕ) : ℤ :=
  A097383.P11124350842977917727.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097383.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A097944.P13040113314910335954

`A055642(A000040(n+1))`
-/

namespace A097944.P13040113314910335954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A000040 (n + 1)).toNat

end

end A097944.P13040113314910335954

noncomputable section

/-- A097944: Number of digits in n-th prime.

Offset 1, canonical program `A097944.P13040113314910335954`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097944 (n : ℕ) : ℤ :=
  A097944.P13040113314910335954.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A097944.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A101266.P11296860737574456655

`A101402(n+1)-A101402(n)`
-/

namespace A101266.P11296860737574456655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101402 (n + 1) - A101402 n

end

end A101266.P11296860737574456655

noncomputable section

/-- A101266: First differences of A101402.

Offset 0, canonical program `A101266.P11296860737574456655`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101266 (n : ℕ) : ℤ :=
  A101266.P11296860737574456655.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A101266.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A102484.P8514199961919784412

`9*(1+10^(2*A055642(n)+1))+n*(10+10^(1+A055642(n)))`
-/

namespace A102484.P8514199961919784412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  9 * (1 + (10 : ℚ) ^ (2 * A055642 n + 1 : ℤ)) + (n : ℚ) * (10 + (10 : ℚ) ^ (1 + A055642 n : ℤ))

end

end A102484.P8514199961919784412

noncomputable section

/-- A102484: Numbers of the concatenated form 9nn9.

Offset 1, canonical program `A102484.P8514199961919784412`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102484 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102484.P8514199961919784412.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A102484.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A105672.P2069037563154767662

`A064235(n+1)-a(n-A064235(n+1)/3)` with `a(0)=1`
-/

namespace A105672.P2069037563154767662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A064235 (n + 1) - a (SequenceMachineLib.roundAway ((n : ℚ) - (A064235 (n + 1) : ℚ) / 3)).toNat

end

end A105672.P2069037563154767662

noncomputable section

/-- A105672: a(1)=1, then bracketing n with powers of 3 as f(t)=3^t for f(t) < n <= f(t+1), a(n) = f(t+1) - a(n-f(t)).

Offset 1, canonical program `A105672.P2069037563154767662`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105672 (n : ℕ) : ℤ :=
  A105672.P2069037563154767662.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105672.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A105796.P11005121953742152024

`∑{#}[n, (-1)^(n-#)*A131689(C(n+1, 2)+#)*A001045(#)]`
-/

namespace A105796.P11005121953742152024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A131689 (Nat.choose (n + 1) 2 + k) : ℚ) * (A001045 k : ℚ)

end

end A105796.P11005121953742152024

noncomputable section

/-- A105796: "Stirling-Bernoulli transform" of Jacobsthal numbers.

Offset 0, canonical program `A105796.P11005121953742152024`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105796 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A105796.P11005121953742152024.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105796.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A105797.P7963105172024355907

`∑{#}[n, (-1)^(n-#)*A131689(C(n+1, 2)+#)*A000129(#)]`
-/

namespace A105797.P7963105172024355907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A131689 (Nat.choose (n + 1) 2 + k) : ℚ) * (A000129 k : ℚ)

end

end A105797.P7963105172024355907

noncomputable section

/-- A105797: "Stirling-Bernoulli transform" of Pell numbers.

Offset 0, canonical program `A105797.P7963105172024355907`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105797 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A105797.P7963105172024355907.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A105797.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A107323.P12283925054271668122

`A000040(n+3)+2*A173950(n+3)`
-/

namespace A107323.P12283925054271668122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 3) + 2 * A173950 (n + 3)

end

end A107323.P12283925054271668122

noncomputable section

/-- A107323: If n-th prime is 6m-1, then a(n) = 6m+1. If n-th prime is 6m+1, then a(n) = 6m-1.

Offset 3, canonical program `A107323.P12283925054271668122`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107323 (n : ℕ) : ℤ :=
  A107323.P12283925054271668122.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A107323.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A109958.P3386630383906684454

`10^A055642(A001414(n+1))*(n+1)+A001414(n+1)`
-/

namespace A109958.P3386630383906684454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (A055642 (A001414 (n + 1)).toNat : ℤ) * (n + 1 : ℚ) + (A001414 (n + 1) : ℚ)

end

end A109958.P3386630383906684454

noncomputable section

/-- A109958: Concatenate n and the sum of primes dividing n (counting multiplicity).

Offset 1, canonical program `A109958.P3386630383906684454`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A109958 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A109958.P3386630383906684454.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A109958.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A075149.P18175513624776809686

`floor(A051656(n)/A000032(n))`
-/

namespace A075149.P18175513624776809686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051656 n : ℚ) / (A000032 n : ℚ)⌋

end

end A075149.P18175513624776809686

noncomputable section

/-- A075149: Sum_{i=0..2*A053645(n)} (C(2*A053645(n),i) mod 2)*A000045(n-i) [where C(r,c) is the binomial coefficient (A007318) and A000045(n) is the n-th Fibonacci number].

Offset 0, canonical program `A075149.P18175513624776809686`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. -/
def A075149 (n : ℕ) : ℤ :=
  A075149.P18175513624776809686.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. -/
def A075149.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075263.P14631657431971097359

`A033999(A002262(n))*A130850(n)`
-/

namespace A075263.P14631657431971097359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002262 n).toNat * A130850 n

end

end A075263.P14631657431971097359

noncomputable section

/-- A075263: Triangle of coefficients of polynomials H(n,x) formed from the first (n+1) terms of the power series expansion of ( -x/log(1-x) )^(n+1), multiplied by n!.

Offset 0, canonical program `A075263.P14631657431971097359`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2157 terms. -/
def A075263 (n : ℕ) : ℤ :=
  A075263.P14631657431971097359.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2157 terms. -/
def A075263.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075465.P1079195501132241979

`round((∑[A014686(n+1)]-1)/(n+1))`
-/

namespace A075465.P1079195501132241979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j - 1 : ℤ) : ℚ) / (n + 1 : ℚ))

end

end A075465.P1079195501132241979

noncomputable section

/-- A075465: Rounded average of first n primes.

Offset 1, canonical program `A075465.P1079195501132241979`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075465 (n : ℕ) : ℤ :=
  A075465.P1079195501132241979.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075465.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075471.P15021078902774570681

`round(sqrt(A024450(n+1)/(n+1)))`
-/

namespace A075471.P15021078902774570681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((A024450 (n + 1) : ℚ) / (n + 1 : ℚ) : ℝ))

end

end A075471.P15021078902774570681

noncomputable section

/-- A075471: Rounded root-mean-square (RMS) value of first n primes.

Offset 1, canonical program `A075471.P15021078902774570681`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075471 (n : ℕ) : ℤ :=
  A075471.P15021078902774570681.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075471.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075521.P14244373856164998827

`floor(p?[A075520(n+1)]/4)`
-/

namespace A075521.P14244373856164998827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 4⌋

end

end A075521.P14244373856164998827

noncomputable section

/-- A075521: Primes p such that 4*p + (p mod 4) is also a prime.

Offset 1, canonical program `A075521.P14244373856164998827`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1667 terms. -/
def A075521 (n : ℕ) : ℤ :=
  A075521.P14244373856164998827.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1667 terms. -/
def A075521.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075524.P6480911855679168877

`record[A074591(A075520(1+n))]`
-/

namespace A075524.P6480911855679168877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074591 (A075520 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A075524.P6480911855679168877

noncomputable section

/-- A075524: Nonprimes of form 4*p + (p mod 4), p prime.

Offset 1, canonical program `A075524.P6480911855679168877`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1518 terms. -/
def A075524 (n : ℕ) : ℤ :=
  A075524.P6480911855679168877.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1518 terms. -/
def A075524.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075544.P11404657353925885647

`p?[∑[A038194(n+1)]]`
-/

namespace A075544.P11404657353925885647
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038194 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A075544.P11404657353925885647

noncomputable section

/-- A075544: Primes which are the sum of the digital root of the first n primes for some n.

Offset 1, canonical program `A075544.P11404657353925885647`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1053 terms. -/
def A075544 (n : ℕ) : ℤ :=
  A075544.P11404657353925885647.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1053 terms. -/
def A075544.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075735.P756204514700086664

`A000045(1+eq[1, A174340(n+1)])`
-/

namespace A075735.P756204514700086664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174340 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (1 + SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A075735.P756204514700086664

noncomputable section

/-- A075735: Squarefree Fibonacci numbers with an even number of prime factors (mu(n)=1).

Offset 1, canonical program `A075735.P756204514700086664`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 176 terms. -/
def A075735 (n : ℕ) : ℤ :=
  A075735.P756204514700086664.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 176 terms. -/
def A075735.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075897.P8597218280166842261

`C(C(3, A000120(n)), 3)`
-/

namespace A075897.P8597218280166842261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 3 (A000120 n).toNat) 3

end

end A075897.P8597218280166842261

noncomputable section

/-- A075897: 1 if binary weight of n is 1 or 2, otherwise 0.

Offset 0, canonical program `A075897.P8597218280166842261`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075897 (n : ℕ) : ℤ :=
  (A075897.P8597218280166842261.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075897.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075989.P4483249775475525588

`∑[Δ[A059851(2*n)]-1]`
-/

namespace A075989.P4483249775475525588
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059851 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A075989.P4483249775475525588

noncomputable section

/-- A075989: Number of k satisfying 1<=k<=n and {n/k} >= 1/2, where {n/k} is the fractional part of n/k, i.e., {n/k} = n/k - floor(n/k).

Offset 1, canonical program `A075989.P4483249775475525588`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A075989 (n : ℕ) : ℤ :=
  A075989.P4483249775475525588.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A075989.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076025.P10278836771716070548

`ceil(A076035(n)/4)`
-/

namespace A076025.P10278836771716070548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A076035 n : ℚ) / 4⌉

end

end A076025.P10278836771716070548

noncomputable section

/-- A076025: Expansion of g.f.: (1-3*x*C)/(1-4*x*C) where C = (1 - sqrt(1-4*x))/(2*x) = g.f. for Catalan numbers A000108.

Offset 0, canonical program `A076025.P10278836771716070548`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 138 terms. -/
def A076025 (n : ℕ) : ℤ :=
  A076025.P10278836771716070548.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 138 terms. -/
def A076025.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076079.P11386046758032469833

`A006005(n+1)-A004648(n+1)`
-/

namespace A076079.P11386046758032469833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1) - A004648 (n + 1)

end

end A076079.P11386046758032469833

noncomputable section

/-- A076079: Largest multiple of n < the n-th prime.

Offset 1, canonical program `A076079.P11386046758032469833`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076079 (n : ℕ) : ℤ :=
  A076079.P11386046758032469833.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076079.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076109.P16207230652435772450

`A005920(n)%A099985(n+1)`
-/

namespace A076109.P16207230652435772450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005920 n) (A099985 (n + 1))

end

end A076109.P16207230652435772450

noncomputable section

/-- A076109: Least positive k such that k^n is the sum of n consecutive integers, or 0 if no such k exists.

Offset 1, canonical program `A076109.P16207230652435772450`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076109 (n : ℕ) : ℤ :=
  A076109.P16207230652435772450.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076109.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076144.P6283573199368845019

`A005117(C(A029358(n), n)+n)`
-/

namespace A076144.P6283573199368845019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (Nat.choose (A029358 n).toNat n + n)

end

end A076144.P6283573199368845019

noncomputable section

/-- A076144: Largest squarefree m <= sfn(n) such that m*sfn(n) is also squarefree, where sfn(n) is the n-th squarefree number.

Offset 1, canonical program `A076144.P6283573199368845019`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. -/
def A076144 (n : ℕ) : ℤ :=
  A076144.P6283573199368845019.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. -/
def A076144.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076203.P5595011529543371954

`lt[A010051(2*(n+1)), A010051(A001370(n))]`
-/

namespace A076203.P5595011529543371954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A001370 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A076203.P5595011529543371954

noncomputable section

/-- A076203: Numbers n such that the sum of the digits of 2^n is prime.

Offset 1, canonical program `A076203.P5595011529543371954`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1788 terms. -/
def A076203 (n : ℕ) : ℤ :=
  (A076203.P5595011529543371954.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1788 terms. -/
def A076203.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076298.P17034386488694455198

`lt[A001222(A040976(n+1)+3*n+5), 2]+1`
-/

namespace A076298.P17034386488694455198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A040976 (n + 1) + (3 * n + 5 : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A076298.P17034386488694455198

noncomputable section

/-- A076298: Numbers k such that prime(k) + s*k is prime, s=3.

Offset 1, canonical program `A076298.P17034386488694455198`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1131 terms. -/
def A076298 (n : ℕ) : ℤ :=
  (A076298.P17034386488694455198.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1131 terms. -/
def A076298.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076367.P954353847303307258

`A000040(A060646(n+1))`
-/

namespace A076367.P954353847303307258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A060646 (n + 1)).toNat

end

end A076367.P954353847303307258

noncomputable section

/-- A076367: Primes with subscripts from the Bonse sequence.

Offset 1, canonical program `A076367.P954353847303307258`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060646, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076367 (n : ℕ) : ℤ :=
  A076367.P954353847303307258.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060646, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076367.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A076471.P5022622174480728675

`fp[A001043(n+1)-1]`
-/

namespace A076471.P5022622174480728675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A076471.P5022622174480728675

noncomputable section

/-- A076471: Number of pairs (p,q) of successive primes with p+q<=n.

Offset 1, canonical program `A076471.P5022622174480728675`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076471 (n : ℕ) : ℤ :=
  (A076471.P5022622174480728675.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076471.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076555.P11036078511274247804

`A006530(A052147(1+n))`
-/

namespace A076555.P11036078511274247804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A052147 (1 + n)).toNat

end

end A076555.P11036078511274247804

noncomputable section

/-- A076555: Greatest prime divisor of n-th prime + 2.

Offset 1, canonical program `A076555.P11036078511274247804`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9592 terms. -/
def A076555 (n : ℕ) : ℤ :=
  A076555.P11036078511274247804.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9592 terms. -/
def A076555.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076558.P8649702641749758506

`A001221(n+1)*A051904(n+1)`
-/

namespace A076558.P8649702641749758506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) * A051904 (n + 1)

end

end A076558.P8649702641749758506

noncomputable section

/-- A076558: a(n) = r * min(e_1, ..., e_r), where n = p_1^e_1 . .... p_r^e_r is the canonical prime factorization of n, a(1) = 0.

Offset 1, canonical program `A076558.P8649702641749758506`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051904, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076558 (n : ℕ) : ℤ :=
  A076558.P8649702641749758506.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051904, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076558.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A076560.P14026703366955993077

`A006530(1+a(n-1)+n)` with `a(0)=1`
-/

namespace A076560.P14026703366955993077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006530 (1 + (a (n - 1) + (n : ℤ))).toNat

end

end A076560.P14026703366955993077

noncomputable section

/-- A076560: a(1)=1; a(n>1)= greatest prime divisor of (a(n-1) + n).

Offset 1, canonical program `A076560.P14026703366955993077`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076560 (n : ℕ) : ℤ :=
  A076560.P14026703366955993077.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076560.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076561.P14916811916990000258

`A006530(1+a(n-1)+n)` with `a(0)=2`
-/

namespace A076561.P14916811916990000258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A006530 (1 + (a (n - 1) + (n : ℤ))).toNat

end

end A076561.P14916811916990000258

noncomputable section

/-- A076561: a(1)=2; a(n>1)= greatest prime divisor of {a(n-1) + n}.

Offset 1, canonical program `A076561.P14916811916990000258`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076561 (n : ℕ) : ℤ :=
  A076561.P14916811916990000258.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076561.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076562.P5543920745790761090

`A006530(1+a(n-1)+n)` with `a(0)=3`
-/

namespace A076562.P5543920745790761090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A006530 (1 + (a (n - 1) + (n : ℤ))).toNat

end

end A076562.P5543920745790761090

noncomputable section

/-- A076562: a(1)=3; a(n>1)= greatest prime divisor of a(n-1) + n.

Offset 1, canonical program `A076562.P5543920745790761090`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076562 (n : ℕ) : ℤ :=
  A076562.P5543920745790761090.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076562.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076645.P4693110428907207431

`A033999(A294317(n))*A210530(n+1)`
-/

namespace A076645.P4693110428907207431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A294317 n).toNat * A210530 (n + 1)

end

end A076645.P4693110428907207431

noncomputable section

/-- A076645: Irregular triangle read by rows of ways to write 0 as 1 +- 2 +- 3 +- 4 +- ... +- k for some k, where signs alternate except that there is one instance of two consecutive positive terms.

Offset 1, canonical program `A076645.P4693110428907207431`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076645 (n : ℕ) : ℤ :=
  A076645.P4693110428907207431.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076645.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076690.P5626342900876540281

`ceil((A020639(n+2)+A006530(n+2))/2)`
-/

namespace A076690.P5626342900876540281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A020639 (n + 2) + A006530 (n + 2) : ℚ) / 2⌉

end

end A076690.P5626342900876540281

noncomputable section

/-- A076690: Nearest integer to average of the smallest and largest prime factors of n (0.5 is rounded to 1).

Offset 2, canonical program `A076690.P5626342900876540281`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076690 (n : ℕ) : ℤ :=
  A076690.P5626342900876540281.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A076690.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076899.P1195449024537625383

`A053602(A087508(n)+1)`
-/

namespace A076899.P1195449024537625383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (A087508 n + 1).toNat

end

end A076899.P1195449024537625383

noncomputable section

/-- A076899: Let u(1)=u(2)=u(3)=1, u(n)=sign(u(n-1)-u(n-2))/(u(n-3)+1); then a(n) is the denominator of u(n).

Offset 1, canonical program `A076899.P1195449024537625383`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2872 terms. -/
def A076899 (n : ℕ) : ℤ :=
  A076899.P1195449024537625383.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2872 terms. -/
def A076899.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076929.P6249340753411549504

`∏[A032742(1+n)]`
-/

namespace A076929.P6249340753411549504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A076929.P6249340753411549504

noncomputable section

/-- A076929: a(1) = 1, a(n+1)= a(n)*(n+1) divided by the smallest prime divisor of n+1.

Offset 1, canonical program `A076929.P6249340753411549504`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. -/
def A076929 (n : ℕ) : ℤ :=
  A076929.P6249340753411549504.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. -/
def A076929.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077021.P7958067391180015262

`2*A076631(1+n)-1`
-/

namespace A077021.P7958067391180015262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076631 (1 + n) - 1

end

end A077021.P7958067391180015262

noncomputable section

/-- A077021: a(n) is the unique odd positive solution y of 2^n = 7x^2 + y^2.

Offset 3, canonical program `A077021.P7958067391180015262`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 664 terms. -/
def A077021 (n : ℕ) : ℤ :=
  A077021.P7958067391180015262.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 664 terms. -/
def A077021.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077126.P2668035787004057885

`∑[A031215(1+n)]`
-/

namespace A077126.P2668035787004057885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077126.P2668035787004057885

noncomputable section

/-- A077126: Sum of even-indexed primes.

Offset 1, canonical program `A077126.P2668035787004057885`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077126 (n : ℕ) : ℤ :=
  A077126.P2668035787004057885.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077126.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077131.P11118684642387599196

`∑[A008347(2*n+1)+A008347(2*n)]`
-/

namespace A077131.P11118684642387599196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008347 (2 * n + 1) + A008347 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077131.P11118684642387599196

noncomputable section

/-- A077131: Sum of odd-indexed primes.

Offset 1, canonical program `A077131.P11118684642387599196`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077131 (n : ℕ) : ℤ :=
  A077131.P11118684642387599196.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077131.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077138.P3610993285021098000

`A047904(1+n)-A037223(n)`
-/

namespace A077138.P3610993285021098000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047904 (1 + n) - A037223 n

end

end A077138.P3610993285021098000

noncomputable section

/-- A077138: a(0) = 0. If n is odd, a(n) = a(n-1) + n, otherwise a(n) = a(n-1) * n.

Offset 0, canonical program `A077138.P3610993285021098000`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A077138 (n : ℕ) : ℤ :=
  A077138.P3610993285021098000.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A077138.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077218.P785408297749336745

`Δ[A022559(A000040(n+1))]-1`
-/

namespace A077218.P785408297749336745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A077218.P785408297749336745

noncomputable section

/-- A077218: Sum of numbers of prime factors (counted with multiplicities) of numbers between n-th and (n+1)-st prime.

Offset 1, canonical program `A077218.P785408297749336745`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9591 terms. -/
def A077218 (n : ℕ) : ℤ :=
  A077218.P785408297749336745.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9591 terms. -/
def A077218.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077385.P9486370911560269090

`ceil(sqrt(n))^(A004737(n+1)-1)`
-/

namespace A077385.P9486370911560269090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈Real.sqrt (n : ℝ)⌉ : ℚ) ^ (A004737 (n + 1) - 1 : ℤ)

end

end A077385.P9486370911560269090

noncomputable section

/-- A077385: Triangle read by rows in which n-th row contains 2n-1 terms starting from n^0 to n^(n-1) in increasing order and then in decreasing order to n^0.

Offset 1, canonical program `A077385.P9486370911560269090`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3306 terms. -/
def A077385 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A077385.P9486370911560269090.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3306 terms. -/
def A077385.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077425.P9222318804555157932

`eq[2*val(n+1, 2), A169695(n)]`
-/

namespace A077425.P9222318804555157932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.valuation (n + 1) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169695 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A077425.P9222318804555157932

noncomputable section

/-- A077425: a(n) == 1 (mod 4) (see A016813), but not a square (i.e., not in A000290).

Offset 1, canonical program `A077425.P9222318804555157932`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077425 (n : ℕ) : ℤ :=
  (A077425.P9222318804555157932.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077425.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077448.P14987210060085299177

`A030229(n+1)²`
-/

namespace A077448.P14987210060085299177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030229 (n + 1) ^ 2

end

end A077448.P14987210060085299177

noncomputable section

/-- A077448: Numbers k such that Sum_{d|k} mu(d)*mu(k/d)^2 = +1.

Offset 1, canonical program `A077448.P14987210060085299177`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030229, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077448 (n : ℕ) : ℤ :=
  A077448.P14987210060085299177.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030229, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077448.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A077459.P11243262185449011416

`eq[A060632(3*n), A060632(n)]`
-/

namespace A077459.P11243262185449011416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A077459.P11243262185449011416

noncomputable section

/-- A077459: Numbers k such that k and 3*k have the same digital binary sum.

Offset 1, canonical program `A077459.P11243262185449011416`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3712 terms. -/
def A077459 (n : ℕ) : ℤ :=
  (A077459.P11243262185449011416.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3712 terms. -/
def A077459.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077463.P3404474754757640182

`A060715(n+1)-A101264(n)`
-/

namespace A077463.P3404474754757640182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060715 (n + 1) - A101264 n

end

end A077463.P3404474754757640182

noncomputable section

/-- A077463: Number of primes p such that n < p < 2n-2.

Offset 1, canonical program `A077463.P3404474754757640182`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077463 (n : ℕ) : ℤ :=
  A077463.P3404474754757640182.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077463.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077617.P9486837638642226480

`eq[A069904(n+1)+1, A001222(A028310(n))]`
-/

namespace A077617.P9486837638642226480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069904 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A077617.P9486837638642226480

noncomputable section

/-- A077617: Numbers k such that Omega(k) = Omega(k+1) + Omega(k+2).

Offset 1, canonical program `A077617.P9486837638642226480`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 708 terms. -/
def A077617 (n : ℕ) : ℤ :=
  (A077617.P9486837638642226480.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 708 terms. -/
def A077617.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077626.P15000164390163738729

`2*A017913(1+n)-A000038(n)`
-/

namespace A077626.P15000164390163738729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A017913 (1 + n) - A000038 n

end

end A077626.P15000164390163738729

noncomputable section

/-- A077626: Largest term in periodic part of continued fraction expansion of square root of 1+3^n or 0 if 1+3^n is square.

Offset 1, canonical program `A077626.P15000164390163738729`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 417 terms. -/
def A077626 (n : ℕ) : ℤ :=
  A077626.P15000164390163738729.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 417 terms. -/
def A077626.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077654.P1810886267983371320

`comp[A006530(2*n+1)%(n+1)]`
-/

namespace A077654.P1810886267983371320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (2 * n + 1)) (n + 1 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A077654.P1810886267983371320

noncomputable section

/-- A077654: Composites k such that 2k+1 is also composite.

Offset 1, canonical program `A077654.P1810886267983371320`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077654 (n : ℕ) : ℤ :=
  (A077654.P1810886267983371320.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A077654.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078182.P257615860530487597

`A046913(n+1)-A078181(n+1)`
-/

namespace A078182.P257615860530487597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046913 (n + 1) - A078181 (n + 1)

end

end A078182.P257615860530487597

noncomputable section

/-- A078182: a(n) = Sum_{d|n, d == 2 (mod 3)} d.

Offset 1, canonical program `A078182.P257615860530487597`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078182 (n : ℕ) : ℤ :=
  A078182.P257615860530487597.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078182.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078306.P7255771743428390491

`∑{d}[n+1, #*A026741(#)]`
-/

namespace A078306.P7255771743428390491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A026741 d

end

end A078306.P7255771743428390491

noncomputable section

/-- A078306: a(n) = Sum_{d divides n} (-1)^(n/d+1)*d^2.

Offset 1, canonical program `A078306.P7255771743428390491`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078306 (n : ℕ) : ℤ :=
  A078306.P7255771743428390491.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078306.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078315.P6296526760985903432

`A051904(A078310(n+1))`
-/

namespace A078315.P6296526760985903432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (A078310 (n + 1)).toNat

end

end A078315.P6296526760985903432

noncomputable section

/-- A078315: Minimum exponent in prime factorization of n*rad(n)+1, where rad = A007947 (the radical or squarefree kernel).

Offset 1, canonical program `A078315.P6296526760985903432`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051904, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A078315 (n : ℕ) : ℤ :=
  A078315.P6296526760985903432.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051904, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A078315.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A078327.P16613963034878203912

`eq[A006530(n+1), A078142(n+1)]+1`
-/

namespace A078327.P16613963034878203912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078142 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A078327.P16613963034878203912

noncomputable section

/-- A078327: Numbers k such that A078142(k) = A006530(k).

Offset 1, canonical program `A078327.P16613963034878203912`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 131 terms. -/
def A078327 (n : ℕ) : ℤ :=
  (A078327.P16613963034878203912.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 131 terms. -/
def A078327.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078553.P15455178871410636653

`A006530(A001159(n+2))`
-/

namespace A078553.P15455178871410636653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A001159 (n + 2)).toNat

end

end A078553.P15455178871410636653

noncomputable section

/-- A078553: Largest prime dividing sigma(4,n).

Offset 2, canonical program `A078553.P15455178871410636653`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001159, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A078553 (n : ℕ) : ℤ :=
  A078553.P15455178871410636653.a (n - 2)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001159, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A078553.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A078554.P10578055555926618645

`A006530(A001160(n+2))`
-/

namespace A078554.P10578055555926618645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A001160 (n + 2)).toNat

end

end A078554.P10578055555926618645

noncomputable section

/-- A078554: Largest prime dividing sigma(5,n).

Offset 2, canonical program `A078554.P10578055555926618645`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001160, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A078554 (n : ℕ) : ℤ :=
  A078554.P10578055555926618645.a (n - 2)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001160, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A078554.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A078613.P3015431349861428628

`eq[0, A005094(n+1)]+1`
-/

namespace A078613.P3015431349861428628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005094 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A078613.P3015431349861428628

noncomputable section

/-- A078613: Same numbers of distinct prime factors of forms 4*k+1 and 4*k+3.

Offset 1, canonical program `A078613.P3015431349861428628`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2623 terms. -/
def A078613 (n : ℕ) : ℤ :=
  (A078613.P3015431349861428628.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2623 terms. -/
def A078613.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078616.P11557008643438510974

`1-A007877(A235963(n))`
-/

namespace A078616.P11557008643438510974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A007877 (A235963 n).toNat

end

end A078616.P11557008643438510974

noncomputable section

/-- A078616: a(n) = Sum_{k=0..n} A010815(k).

Offset 0, canonical program `A078616.P11557008643438510974`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078616 (n : ℕ) : ℤ :=
  A078616.P11557008643438510974.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078616.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078718.P4035967656700466532

`comp[2*(n+1)]*A168491(floor(n-atan(n)))`
-/

namespace A078718.P4035967656700466532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) * A168491 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

end

end A078718.P4035967656700466532

noncomputable section

/-- A078718: a(n) = (-1)^n*(2*n - 1)*CatalanNumber(n - 2) for n >= 2, a(n) = n for n = 0, 1.

Offset 0, canonical program `A078718.P4035967656700466532`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A078718 (n : ℕ) : ℤ :=
  A078718.P4035967656700466532.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A078718.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078779.P13921367763847103605

`eq[0, A078771(n+1)]+1`
-/

namespace A078779.P13921367763847103605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078771 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A078779.P13921367763847103605

noncomputable section

/-- A078779: Union of S, 2S and 4S, where S = odd squarefree numbers (A056911).

Offset 1, canonical program `A078779.P13921367763847103605`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078779 (n : ℕ) : ℤ :=
  (A078779.P13921367763847103605.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078779.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078788.P5413268879878594964

`∑{d}[A078701(1+n), #]-1`
-/

namespace A078788.P5413268879878594964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078701 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ) - 1

end

end A078788.P5413268879878594964

noncomputable section

/-- A078788: a(n) is the smallest m > 2 such that (1 - n) mod m = 0, or 0 if no such number exists.

Offset 2, canonical program `A078788.P5413268879878594964`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078788 (n : ℕ) : ℤ :=
  A078788.P5413268879878594964.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078788.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078838.P11315434492569058142

`2*A005945(A102781(1+n))`
-/

namespace A078838.P11315434492569058142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005945 (A102781 (1 + n)).toNat

end

end A078838.P11315434492569058142

noncomputable section

/-- A078838: a(n) = Sum_{k=1..(p-1)*(p-2)} floor((k*p)^(1/3)) where p is the n-th prime.

Offset 1, canonical program `A078838.P11315434492569058142`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2262 terms. -/
def A078838 (n : ℕ) : ℤ :=
  A078838.P11315434492569058142.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2262 terms. -/
def A078838.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078880.P10962953249147653079

`A000002(2+n)`
-/

namespace A078880.P10962953249147653079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (2 + n)

end

end A078880.P10962953249147653079

noncomputable section

/-- A078880: The sequence starting with 2 that equals its own run length sequence.

Offset 1, canonical program `A078880.P10962953249147653079`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078880 (n : ℕ) : ℤ :=
  A078880.P10962953249147653079.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A078880.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078917.P17733498996506050839

`p?[A078916(n+1)]`
-/

namespace A078917.P17733498996506050839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078916 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A078917.P17733498996506050839

noncomputable section

/-- A078917: Primes of the form prime(k) + 2*k.

Offset 1, canonical program `A078917.P17733498996506050839`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1911 terms. -/
def A078917 (n : ℕ) : ℤ :=
  A078917.P17733498996506050839.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1911 terms. -/
def A078917.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078938.P1717238182682504119

`A007318(n)*A027710(A025581(n))`
-/

namespace A078938.P1717238182682504119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A027710 (A025581 n).toNat

end

end A078938.P1717238182682504119

noncomputable section

/-- A078938: Cube of lower triangular matrix of A056857 (successive equalities in set partitions of n).

Offset 0, canonical program `A078938.P1717238182682504119`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3241 terms. -/
def A078938 (n : ℕ) : ℤ :=
  A078938.P1717238182682504119.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3241 terms. -/
def A078938.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078939.P10557131180219609714

`A007318(n)*A078944(A025581(n))`
-/

namespace A078939.P10557131180219609714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A078944 (A025581 n).toNat

end

end A078939.P10557131180219609714

noncomputable section

/-- A078939: Fourth power of lower triangular matrix of A056857 (successive equalities in set partitions of n).

Offset 0, canonical program `A078939.P10557131180219609714`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3081 terms. -/
def A078939 (n : ℕ) : ℤ :=
  A078939.P10557131180219609714.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3081 terms. -/
def A078939.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079111.P4511102436320981456

`record[(floor(n/2)+1)%(A006530(n+2)+1)]`
-/

namespace A079111.P4511102436320981456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌊(n : ℚ) / 2⌋ + 1) (A006530 (n + 2) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079111.P4511102436320981456

noncomputable section

/-- A079111: Numbers n such that 2*n+1 or n itself is prime.

Offset 1, canonical program `A079111.P4511102436320981456`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079111 (n : ℕ) : ℤ :=
  A079111.P4511102436320981456.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079111.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079364.P7722456850366406518

`lt[1, n+1-A151799(n+3)]+1`
-/

namespace A079364.P7722456850366406518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A151799 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A079364.P7722456850366406518

noncomputable section

/-- A079364: Composite numbers having two composite neighbors.

Offset 1, canonical program `A079364.P7722456850366406518`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079364 (n : ℕ) : ℤ :=
  (A079364.P7722456850366406518.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079364.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079418.P4356909956502180132

`lt[A062357(1+n), 0]+2`
-/

namespace A079418.P4356909956502180132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062357 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A079418.P4356909956502180132

noncomputable section

/-- A079418: Numbers k such that prime(k)/k < prime(k-1)/(k-1).

Offset 1, canonical program `A079418.P4356909956502180132`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5537 terms. -/
def A079418 (n : ℕ) : ℤ :=
  (A079418.P4356909956502180132.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5537 terms. -/
def A079418.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079471.P14388610421718853340

`eq[and(n, -n), A000120(n)]`
-/

namespace A079471.P14388610421718853340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079471.P14388610421718853340

noncomputable section

/-- A079471: Fixed points of reversed binary words in reversed lexicographic order.

Offset 0, canonical program `A079471.P14388610421718853340`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 201 terms. -/
def A079471 (n : ℕ) : ℤ :=
  (A079471.P14388610421718853340.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 201 terms. -/
def A079471.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079474.P5666201055204101890

`A002110(n-C(∑[char[∑[n]]], 2))^(C(comp[∑[n]]-n, 2)-n)`
-/

namespace A079474.P5666201055204101890
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (n - Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2) : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) : ℤ)

end

end A079474.P5666201055204101890

noncomputable section

/-- A079474: Triangular array: for s=0 to r-1, a(r,s) = p(s)^(r-s), where p(s) is the s-th primorial number. (p(0)=1, p(1)=2, p(2)=2*3, p(3)=2*3*5,...).

Offset 1, canonical program `A079474.P5666201055204101890`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 201 terms. -/
def A079474 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A079474.P5666201055204101890.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 201 terms. -/
def A079474.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079536.P18436205178809017812

`A079535(n+1)-A001065(n+1)`
-/

namespace A079536.P18436205178809017812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079535 (n + 1) - A001065 (n + 1)

end

end A079536.P18436205178809017812

noncomputable section

/-- A079536: a(n) = phi(n)*d(n) - sigma(n).

Offset 1, canonical program `A079536.P18436205178809017812`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079536 (n : ℕ) : ℤ :=
  A079536.P18436205178809017812.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079536.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079648.P14728042321486966612

`A038098(A028310(n))-A000720(A028310(n)²)`
-/

namespace A079648.P14728042321486966612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038098 (A028310 n).toNat - A000720 (A028310 n ^ 2).toNat

end

end A079648.P14728042321486966612

noncomputable section

/-- A079648: Number of primes between n^2 and n^3.

Offset 0, canonical program `A079648.P14728042321486966612`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A079648 (n : ℕ) : ℤ :=
  A079648.P14728042321486966612.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A079648.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079652.P17596218607054029471

`p?[A072960(n+1)]`
-/

namespace A079652.P17596218607054029471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072960 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079652.P17596218607054029471

noncomputable section

/-- A079652: Prime numbers using only the curved digits 0, 3, 6, 8 and 9.

Offset 1, canonical program `A079652.P17596218607054029471`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 721 terms. -/
def A079652 (n : ℕ) : ℤ :=
  A079652.P17596218607054029471.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 721 terms. -/
def A079652.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079719.P4698222953987316897

`A005428(2+n)-2`
-/

namespace A079719.P4698222953987316897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005428 (2 + n) - 2

end

end A079719.P4698222953987316897

noncomputable section

/-- A079719: a(n) = n + floor(Sum_{k<n} a(k)/2) with a(0)=0.

Offset 0, canonical program `A079719.P4698222953987316897`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 567 terms. -/
def A079719 (n : ℕ) : ℤ :=
  A079719.P4698222953987316897.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 567 terms. -/
def A079719.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079896.P18351430055476264157

`eq[(xor(2, n)-n)%8, A169695(n)]`
-/

namespace A079896.P18351430055476264157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((Nat.xor 2 n : ℤ) - (n : ℤ)) 8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169695 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079896.P18351430055476264157

noncomputable section

/-- A079896: Discriminants of indefinite binary quadratic forms.

Offset 1, canonical program `A079896.P18351430055476264157`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079896 (n : ℕ) : ℤ :=
  (A079896.P18351430055476264157.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079896.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080064.P2727321595701716016

`eq[1, (n+1)%(A074828(n+1)+1)]+1`
-/

namespace A080064.P2727321595701716016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A074828 (n + 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080064.P2727321595701716016

noncomputable section

/-- A080064: Numbers k such that k == 1 modulo (lpf(k)+1), where lpf(k) is the least prime dividing k (A020639).

Offset 1, canonical program `A080064.P2727321595701716016`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6164 terms. -/
def A080064 (n : ℕ) : ℤ :=
  (A080064.P2727321595701716016.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6164 terms. -/
def A080064.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080099.P15784613007183456214

`A051162(n)-A080098(n)`
-/

namespace A080099.P15784613007183456214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n - A080098 n

end

end A080099.P15784613007183456214

noncomputable section

/-- A080099: Triangle T(n,k) = n AND k, 0<=k<=n, bitwise logical AND, read by rows.

Offset 0, canonical program `A080099.P15784613007183456214`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080099 (n : ℕ) : ℤ :=
  A080099.P15784613007183456214.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080099.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080147.P8933729688229557631

`∪[A160591(n+1), A160594(n+1)]`
-/

namespace A080147.P8933729688229557631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080147.P8933729688229557631

noncomputable section

/-- A080147: Positions of primes of the form 4*k+1 (A002144) among all primes (A000040).

Offset 1, canonical program `A080147.P8933729688229557631`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080147 (n : ℕ) : ℤ :=
  (A080147.P8933729688229557631.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080147.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080151.P7052421058973629634

`A003132(A051885(n+1))`
-/

namespace A080151.P7052421058973629634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A051885 (n + 1)).toNat

end

end A080151.P7052421058973629634

noncomputable section

/-- A080151: Let m = Wonderful Demlo number A002477(n); a(n) = sum of digits of m.

Offset 1, canonical program `A080151.P7052421058973629634`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003132, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A080151 (n : ℕ) : ℤ :=
  A080151.P7052421058973629634.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003132, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A080151.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A080191.P12617979463014477949

`A000040(∑[runs[A059788(1+n)]])`
-/

namespace A080191.P12617979463014477949
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059788 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080191.P12617979463014477949

noncomputable section

/-- A080191: Primes p such that p is the largest of all prime factors of the numbers between the prime preceding 2*p and the next prime.

Offset 1, canonical program `A080191.P12617979463014477949`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7741 terms. -/
def A080191 (n : ℕ) : ℤ :=
  A080191.P12617979463014477949.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7741 terms. -/
def A080191.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080212.P3780950562686722514

`C(n+1, A078701(n+1))`
-/

namespace A080212.P3780950562686722514
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A078701 (n + 1)).toNat

end

end A080212.P3780950562686722514

noncomputable section

/-- A080212: Binomial(n, smallest odd prime factor of n).

Offset 1, canonical program `A080212.P3780950562686722514`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 273 terms. -/
def A080212 (n : ℕ) : ℤ :=
  (A080212.P3780950562686722514.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 273 terms. -/
def A080212.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080214.P10735850595058895113

`C(A006530(1+n), A020639(n+1))`
-/

namespace A080214.P10735850595058895113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006530 (1 + n)).toNat (A020639 (n + 1)).toNat

end

end A080214.P10735850595058895113

noncomputable section

/-- A080214: Binomial(greatest prime factor of n, smallest prime factor of n).

Offset 1, canonical program `A080214.P10735850595058895113`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080214 (n : ℕ) : ℤ :=
  (A080214.P10735850595058895113.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080214.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080234.P10983705409938521708

`A051632(n-1)-a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A080234.P10983705409938521708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A051632 (n - 1) - a (n - 1)

end

end A080234.P10983705409938521708

noncomputable section

/-- A080234: Triangle whose rows are the differences of consecutive pairs of row elements of A080232.

Offset 0, canonical program `A080234.P10983705409938521708`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080234 (n : ℕ) : ℤ :=
  A080234.P10983705409938521708.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080234.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080304.P9910366703239988167

`n%(A055615(n+1)+1)+1`
-/

namespace A080304.P9910366703239988167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A055615 (n + 1) + 1) + 1

end

end A080304.P9910366703239988167

noncomputable section

/-- A080304: Numerator of n^mu(n), where mu is the Moebius function (A008683).

Offset 1, canonical program `A080304.P9910366703239988167`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080304 (n : ℕ) : ℤ :=
  A080304.P9910366703239988167.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080304.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080374.P13216397195241154649

`lcm(A001223(n+1), a(n-1))` with `a(0)=1`
-/

namespace A080374.P13216397195241154649
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (A001223 (n + 1)) (a (n - 1) : ℤ)

end

end A080374.P13216397195241154649

noncomputable section

/-- A080374: a(n)=lcm of first n consecutive prime differences.

Offset 1, canonical program `A080374.P13216397195241154649`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080374 (n : ℕ) : ℤ :=
  (A080374.P13216397195241154649.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080374.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080389.P12053927034418777045

`eq[1, gcd(A037952(n), A131738(n))]`
-/

namespace A080389.P12053927034418777045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037952 n) (A131738 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080389.P12053927034418777045

noncomputable section

/-- A080389: Numbers n such that gcd( n+1, binomial(n, floor(n/2)) ) = 1.

Offset 1, canonical program `A080389.P12053927034418777045`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. -/
def A080389 (n : ℕ) : ℤ :=
  (A080389.P12053927034418777045.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. -/
def A080389.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080401.P8518956413726012276

`lt[n², A080399(n+1)]+1`
-/

namespace A080401.P8518956413726012276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080399 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A080401.P8518956413726012276

noncomputable section

/-- A080401: Numbers k such that the sum of the squares of the divisors of k (A001157(k)) is squarefree.

Offset 1, canonical program `A080401.P8518956413726012276`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2433 terms. -/
def A080401 (n : ℕ) : ℤ :=
  (A080401.P8518956413726012276.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2433 terms. -/
def A080401.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080402.P11898114241380085003

`lt[A080399(1+n), n²]+1`
-/

namespace A080402.P11898114241380085003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080399 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A080402.P11898114241380085003

noncomputable section

/-- A080402: Numbers k such that the sum of the squares of the divisors of k (A001157(k)) is not squarefree.

Offset 1, canonical program `A080402.P11898114241380085003`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7567 terms. -/
def A080402 (n : ℕ) : ℤ :=
  (A080402.P11898114241380085003.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7567 terms. -/
def A080402.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080684.P2899133188120263658

`∑[round(7/A006530(7*(n+1)))]`
-/

namespace A080684.P2899133188120263658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (7 / (A006530 (7 * (n + 1)) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080684.P2899133188120263658

noncomputable section

/-- A080684: Number of 13-smooth numbers <= n.

Offset 1, canonical program `A080684.P2899133188120263658`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080684 (n : ℕ) : ℤ :=
  A080684.P2899133188120263658.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080684.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080736.P3377769303044766093

`lcm((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], A317528(n+1))`
-/

namespace A080736.P3377769303044766093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))) (A317528 (n + 1))

end

end A080736.P3377769303044766093

noncomputable section

/-- A080736: Multiplicative function defined by a(1)=1, a(2)=0, a(2^r) = phi(2^r) (r>1), a(p^r) = phi(p^r) (p odd prime, r>=1), where phi is Euler's function A000010.

Offset 1, canonical program `A080736.P3377769303044766093`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080736 (n : ℕ) : ℤ :=
  (A080736.P3377769303044766093.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080736.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080759.P78527280457839002

`eq[A005171(n+2), A005171(A000720(n+1)+1)]+2`
-/

namespace A080759.P78527280457839002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A000720 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A080759.P78527280457839002

noncomputable section

/-- A080759: Inverse Aronson transform of primes.

Offset 1, canonical program `A080759.P78527280457839002`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080759 (n : ℕ) : ℤ :=
  (A080759.P78527280457839002.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080759.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080765.P11390877915773879858

`lt[0, A074591(n+1)]`
-/

namespace A080765.P11390877915773879858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074591 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A080765.P11390877915773879858

noncomputable section

/-- A080765: Integers m such that m+1 divides lcm(1 through m).

Offset 1, canonical program `A080765.P11390877915773879858`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080765 (n : ℕ) : ℤ :=
  (A080765.P11390877915773879858.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080765.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080773.P16474482558350524650

`∑{p}[n+1, val(n+1, #)*A000120(#)]`
-/

namespace A080773.P16474482558350524650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (SequenceMachineLib.valuation (n + 1) p : ℤ) * A000120 p

end

end A080773.P16474482558350524650

noncomputable section

/-- A080773: In binary representation: sum of number of 1's in prime factors of n (with repetition).

Offset 1, canonical program `A080773.P16474482558350524650`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080773 (n : ℕ) : ℤ :=
  A080773.P16474482558350524650.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080773.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080813.P10164319532213098643

`A000120(A008574(n)%(n+2))%2`
-/

namespace A080813.P10164319532213098643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 (Int.tmod (A008574 n) (n + 2 : ℤ)).toNat) 2

end

end A080813.P10164319532213098643

noncomputable section

/-- A080813: Lexicographically largest overlap-free binary sequence.

Offset 1, canonical program `A080813.P10164319532213098643`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080813 (n : ℕ) : ℤ :=
  A080813.P10164319532213098643.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080813.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080902.P13254032545939326057

`record[A010684(n)+comp[A026364(n+1)]]`
-/

namespace A080902.P13254032545939326057
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026364 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n + (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080902.P13254032545939326057

noncomputable section

/-- A080902: a(1)=1, a(n)=a(n-1)+2 if (n and n+3 are in the sequence), a(n)=a(n-1)+3 otherwise.

Offset 1, canonical program `A080902.P13254032545939326057`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A080902 (n : ℕ) : ℤ :=
  A080902.P13254032545939326057.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A080902.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081354.P13958200353524548950

`lt[1, A065764(n+1)%4]+1`
-/

namespace A081354.P13958200353524548950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065764 (n + 1)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081354.P13958200353524548950

noncomputable section

/-- A081354: Numbers k such that sigma(k^2) modulo 4 = 3.

Offset 1, canonical program `A081354.P13958200353524548950`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5065 terms. -/
def A081354 (n : ℕ) : ℤ :=
  (A081354.P13958200353524548950.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5065 terms. -/
def A081354.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081491.P4466690981492895004

`A002024(n+1)+A006463(n+1)-A057944(n)`
-/

namespace A081491.P4466690981492895004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) + (A006463 (n + 1) - A057944 n)

end

end A081491.P4466690981492895004

noncomputable section

/-- A081491: Triangle read by rows in which the n-th row contains n terms of an arithmetic progression with a common difference of (n-1) and the first term of (n+1)-th row is 1 more than the last term of the n-th row.

Offset 1, canonical program `A081491.P4466690981492895004`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A081491 (n : ℕ) : ℤ :=
  A081491.P4466690981492895004.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A081491.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081534.P18284178302565562629

`eq[A036987(n), A069513(n+1)]`
-/

namespace A081534.P18284178302565562629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069513 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081534.P18284178302565562629

noncomputable section

/-- A081534: Numbers k such that 1 + 2 ... + k divides lcm(1,2,...,k), or, in other words, lcm(1,2,...,k) is a multiple of the k-th triangular number.

Offset 1, canonical program `A081534.P18284178302565562629`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A081534 (n : ℕ) : ℤ :=
  (A081534.P18284178302565562629.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A081534.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081610.P55257795083380857

`∑[1-A039966(n)]`
-/

namespace A081610.P55257795083380857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A039966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081610.P55257795083380857

noncomputable section

/-- A081610: Number of numbers <= n having at least one 2 in their ternary representation.

Offset 0, canonical program `A081610.P55257795083380857`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A081610 (n : ℕ) : ℤ :=
  A081610.P55257795083380857.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A081610.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081614.P1882134279669652421

`record[gcd(A005428(n), A061419(n+1))]`
-/

namespace A081614.P1882134279669652421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005428 n) (A061419 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081614.P1882134279669652421

noncomputable section

/-- A081614: Subsequence of A005428 with state = 1.

Offset 0, canonical program `A081614.P1882134279669652421`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 292 terms. -/
def A081614 (n : ℕ) : ℤ :=
  (A081614.P1882134279669652421.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 292 terms. -/
def A081614.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081615.P1987069733094205732

`record[gcd(A005428(n), A061418(n+1))]`
-/

namespace A081615.P1987069733094205732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005428 n) (A061418 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081615.P1987069733094205732

noncomputable section

/-- A081615: Subsequence of A005428 where state = 2.

Offset 0, canonical program `A081615.P1987069733094205732`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 275 terms. -/
def A081615 (n : ℕ) : ℤ :=
  (A081615.P1987069733094205732.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 275 terms. -/
def A081615.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081673.P11586713415045764858

`2*A027914(n)-1`
-/

namespace A081673.P11586713415045764858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027914 n - 1

end

end A081673.P11586713415045764858

noncomputable section

/-- A081673: Expansion of exp(3*x) - exp(x)*(1-BesselI_0(2*x)).

Offset 0, canonical program `A081673.P11586713415045764858`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A081673 (n : ℕ) : ℤ :=
  A081673.P11586713415045764858.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A081673.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081717.P73423759083911477

`p?[(n+1)*A005171(A000720(n+1)+n+1)]`
-/

namespace A081717.P73423759083911477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A005171 (A000720 (n + 1) + (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A081717.P73423759083911477

noncomputable section

/-- A081717: Primes prime(j) such that prime(j) + j is composite.

Offset 1, canonical program `A081717.P73423759083911477`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5411 terms. -/
def A081717 (n : ℕ) : ℤ :=
  A081717.P73423759083911477.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5411 terms. -/
def A081717.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081723.P16579669309368322344

`∩[A065554(n+1), A065564(n+1)]`
-/

namespace A081723.P16579669309368322344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065564 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081723.P16579669309368322344

noncomputable section

/-- A081723: Let b(n)=floor((3/2)^n), c(n)=floor((4/3)^n); sequence gives values of k such that b(k+1) / b(k) = 3/2 and c(k+1) / c(k) = 4/3.

Offset 1, canonical program `A081723.P16579669309368322344`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1331 terms. -/
def A081723 (n : ℕ) : ℤ :=
  (A081723.P16579669309368322344.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1331 terms. -/
def A081723.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081828.P15683832804009048373

`eq[0, A081827(n+1)]+1`
-/

namespace A081828.P15683832804009048373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081827 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081828.P15683832804009048373

noncomputable section

/-- A081828: Numbers n such that 2 successive terms of Hofstadter Q-sequence are the same.

Offset 1, canonical program `A081828.P15683832804009048373`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 138 terms. -/
def A081828 (n : ℕ) : ℤ :=
  (A081828.P15683832804009048373.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 138 terms. -/
def A081828.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081829.P10623709266864053082

`lt[A081827(1+n), 0]+1`
-/

namespace A081829.P10623709266864053082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081827 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A081829.P10623709266864053082

noncomputable section

/-- A081829: Numbers k such that the k-th term of Hofstadter Q-sequence is > (k+1)-th term.

Offset 1, canonical program `A081829.P10623709266864053082`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4888 terms. -/
def A081829 (n : ℕ) : ℤ :=
  (A081829.P10623709266864053082.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4888 terms. -/
def A081829.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081830.P7232814957770700179

`lt[0, A081827(1+n)]+1`
-/

namespace A081830.P7232814957770700179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081827 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081830.P7232814957770700179

noncomputable section

/-- A081830: Numbers k such that the k-th term of Hofstadter Q-sequence is < (k+1)-th term.

Offset 1, canonical program `A081830.P7232814957770700179`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4974 terms. -/
def A081830 (n : ℕ) : ℤ :=
  (A081830.P7232814957770700179.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4974 terms. -/
def A081830.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081900.P6397442309289254233

`∑{#}[n, C(n, #)*A081899(#)]`
-/

namespace A081900.P6397442309289254233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081899 k

end

end A081900.P6397442309289254233

noncomputable section

/-- A081900: Fourth binomial transform of binomial(n+4, 4).

Offset 0, canonical program `A081900.P6397442309289254233`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 137 terms. -/
def A081900 (n : ℕ) : ℤ :=
  A081900.P6397442309289254233.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 137 terms. -/
def A081900.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082156.P1891690113207071663

`A004736(n+1)+A002620(A128076(n+1))`
-/

namespace A082156.P1891690113207071663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + A002620 (A128076 (n + 1)).toNat

end

end A082156.P1891690113207071663

noncomputable section

/-- A082156: Dispersion of the complement of row 1 of A056536.

Offset 1, canonical program `A082156.P1891690113207071663`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082156 (n : ℕ) : ℤ :=
  A082156.P1891690113207071663.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082156.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082293.P2355252607182587986

`eq[2, A050377(1+n)]+1`
-/

namespace A082293.P2355252607182587986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050377 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A082293.P2355252607182587986

noncomputable section

/-- A082293: Numbers having exactly one square divisor > 1.

Offset 1, canonical program `A082293.P2355252607182587986`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082293 (n : ℕ) : ℤ :=
  (A082293.P2355252607182587986.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082293.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082395.P766554720034617641

`∑[A005043(n)]`
-/

namespace A082395.P766554720034617641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005043 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082395.P766554720034617641

noncomputable section

/-- A082395: Number of shifted Young tableaux with height <= 3.

Offset 1, canonical program `A082395.P766554720034617641`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. -/
def A082395 (n : ℕ) : ℤ :=
  A082395.P766554720034617641.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. -/
def A082395.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082410.P11575661950975738348

`A073089(Δ[n²])`
-/

namespace A082410.P11575661950975738348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073089 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A082410.P11575661950975738348

noncomputable section

/-- A082410: a(1)=0. Thereafter, the sequence is constructed using the rule: for any k >= 0, if a(1), a(2), ..., a(2^k+1) are known, the next 2^k terms are given as follows: a(2^k+1+i) = 1 - a(2^k+1-i) for 1 <= i <= 2^k.

Offset 1, canonical program `A082410.P11575661950975738348`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082410 (n : ℕ) : ℤ :=
  A082410.P11575661950975738348.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082410.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082451.P7121663205053929701

`A035175(A000265(n+1))`
-/

namespace A082451.P7121663205053929701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035175 (A000265 (n + 1)).toNat

end

end A082451.P7121663205053929701

noncomputable section

/-- A082451: Sum over divisors d of n of Kronecker symbol (-60, d).

Offset 1, canonical program `A082451.P7121663205053929701`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082451 (n : ℕ) : ℤ :=
  A082451.P7121663205053929701.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082451.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082462.P1976247485161842933

`A071538(A000040(n+1))`
-/

namespace A082462.P1976247485161842933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071538 (A000040 (n + 1)).toNat

end

end A082462.P1976247485161842933

noncomputable section

/-- A082462: Let chi(k) = 1 if prime(k+1) - prime(k) = 2, = 0 otherwise; sequence gives a(n) = Sum_{k <= n} chi(k).

Offset 1, canonical program `A082462.P1976247485161842933`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071538, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A082462 (n : ℕ) : ℤ :=
  A082462.P1976247485161842933.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071538, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A082462.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A082508.P5152993145593451446

`filter[A001223(n+1), A010055(#)]`
-/

namespace A082508.P5152993145593451446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A082508.P5152993145593451446

noncomputable section

/-- A082508: Differences between consecutive primes that are powers of 2 in order of their appearance. Differences that are not powers of 2 are deleted from A001223.

Offset 1, canonical program `A082508.P5152993145593451446`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082508 (n : ℕ) : ℤ :=
  A082508.P5152993145593451446.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082508.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082594.P13972623356764343095

`∑[(-1)^n*A007442(n+1)]`
-/

namespace A082594.P13972623356764343095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A007442 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082594.P13972623356764343095

noncomputable section

/-- A082594: Constant term when a polynomial of degree n-1 is fitted to the first n primes.

Offset 1, canonical program `A082594.P13972623356764343095`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A082594 (n : ℕ) : ℤ :=
  A082594.P13972623356764343095.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A082594.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082691.P16939966969154618591

`1-A004134(∑[char[A004134(n+1)]])+n`
-/

namespace A082691.P16939966969154618591
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004134 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A004134 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A082691.P16939966969154618591

noncomputable section

/-- A082691: a(1)=1, a(2)=2, then if the first 3*2^k-1 terms are a(1), a(2), ..., a(3*2^k - 1), the first 3*2^(k+1)-1 terms are a(1), a(2), ..., a(3*2^k - 1), a(1), a(2), ..., a(3*2^k - 1), a(3*2^k-1) + 1.

Offset 1, canonical program `A082691.P16939966969154618591`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082691 (n : ℕ) : ℤ :=
  A082691.P16939966969154618591.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082691.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082694.P15112384326944568904

`A082693(n)+a(n-1)` with `a(0)=1`
-/

namespace A082694.P15112384326944568904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A082693 n + a (n - 1)

end

end A082694.P15112384326944568904

noncomputable section

/-- A082694: Partial sums of A082693.

Offset 0, canonical program `A082694.P15112384326944568904`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082694 (n : ℕ) : ℤ :=
  A082694.P15112384326944568904.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082694.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082771.P10430934721500492141

`∑{d}[∑[A010054(n)], #^A002262(n)]`
-/

namespace A082771.P10430934721500492141
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℚ) ^ (A002262 n : ℤ)

end

end A082771.P10430934721500492141

noncomputable section

/-- A082771: Triangular array, read by rows: T(n,k) = Sum_{d|n} d^k, 0 <= k < n.

Offset 1, canonical program `A082771.P10430934721500492141`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1710 terms. -/
def A082771 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A082771.P10430934721500492141.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1710 terms. -/
def A082771.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082928.P14446460345538392928

`gcd(A014683(1+n), A027480(n))`
-/

namespace A082928.P14446460345538392928
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014683 (1 + n)) (A027480 n)

end

end A082928.P14446460345538392928

noncomputable section

/-- A082928: If n is prime, a(n) = n+1; if n is even, a(n) = n/2; otherwise a(n) = n.

Offset 1, canonical program `A082928.P14446460345538392928`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082928 (n : ℕ) : ℤ :=
  (A082928.P14446460345538392928.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082928.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082967.P4328845575700119808

`∩[A063838(n+1)-4, A063838(n+1)]`
-/

namespace A082967.P4328845575700119808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063838 (n + 1) - 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082967.P4328845575700119808

noncomputable section

/-- A082967: Numbers n such that mu(n) + mu(n+1) + mu(n+2) + mu(n+3) + mu(n+4) + mu(n+5) + mu(n+6) = 6.

Offset 1, canonical program `A082967.P4328845575700119808`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 448 terms. -/
def A082967 (n : ℕ) : ℤ :=
  (A082967.P4328845575700119808.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 448 terms. -/
def A082967.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082995.P3788078618634858335

`A055226(n+1)+A055226(n+1)-A066857(n+1)`
-/

namespace A082995.P3788078618634858335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055226 (n + 1) + (A055226 (n + 1) - A066857 (n + 1))

end

end A082995.P3788078618634858335

noncomputable section

/-- A082995: Distance from n!+1 to next larger square.

Offset 1, canonical program `A082995.P3788078618634858335`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A082995 (n : ℕ) : ℤ :=
  A082995.P3788078618634858335.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A082995.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082996.P4943741705967343667

`∑[A185014(A001222(n+1))]`
-/

namespace A082996.P4943741705967343667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185014 (A001222 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082996.P4943741705967343667

noncomputable section

/-- A082996: a(n) = card{ x <= n : bigomega(x) = 4 }.

Offset 1, canonical program `A082996.P4943741705967343667`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082996 (n : ℕ) : ℤ :=
  A082996.P4943741705967343667.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082996.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082998.P15516512680143588984

`∑[A038189(∑{e}[∏{p}[n+1, #], #])]`
-/

namespace A082998.P15516512680143588984
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038189 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082998.P15516512680143588984

noncomputable section

/-- A082998: a(n) = card{ x <= n : omega(x) = 3 }.

Offset 1, canonical program `A082998.P15516512680143588984`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082998 (n : ℕ) : ℤ :=
  A082998.P15516512680143588984.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A082998.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083015.P15425853658807893525

`4^n-2*A058622(n)²`
-/

namespace A083015.P15425853658807893525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - 2 * A058622 n ^ 2

end

end A083015.P15425853658807893525

noncomputable section

/-- A083015: a(n) = the number of ordered pairs of n-bit bit strings, such that both bit strings have at least n/2 one-bits, or both have at most n/2 one-bits.

Offset 0, canonical program `A083015.P15425853658807893525`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A083015 (n : ℕ) : ℤ :=
  A083015.P15425853658807893525.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A083015.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083051.P15776179668375550154

`A001951(n)+Δ[n²]`
-/

namespace A083051.P15776179668375550154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A083051.P15776179668375550154

noncomputable section

/-- A083051: First column of table A083050.

Offset 0, canonical program `A083051.P15776179668375550154`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083051 (n : ℕ) : ℤ :=
  A083051.P15776179668375550154.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083051.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083056.P3013421395682300767

`3*A083055(n+1)-(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A083056.P3013421395682300767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A083055 (n + 1) - (n + 1 : ℤ)

end

end A083056.P3013421395682300767

noncomputable section

/-- A083056: a(n) = 3*A083055(n)-n.

Offset 1, canonical program `A083056.P3013421395682300767`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A083055, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083056 (n : ℕ) : ℤ :=
  A083056.P3013421395682300767.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A083055, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083056.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A083173.P701774359917477188

`A005145(n+1)*A080511(n+1)`
-/

namespace A083173.P701774359917477188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005145 (n + 1) * A080511 (n + 1)

end

end A083173.P701774359917477188

noncomputable section

/-- A083173: Triangle read by rows: the n-th row contains the first n-1 multiples of prime(n) followed by the next multiple that will make the row sum a multiple of n.

Offset 1, canonical program `A083173.P701774359917477188`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083173 (n : ℕ) : ℤ :=
  A083173.P701774359917477188.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083173.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083186.P1770463810962365310

`∑[A006450(1+n)]`
-/

namespace A083186.P1770463810962365310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A083186.P1770463810962365310

noncomputable section

/-- A083186: Sum of the first n primes whose indices are primes.

Offset 1, canonical program `A083186.P1770463810962365310`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083186 (n : ℕ) : ℤ :=
  A083186.P1770463810962365310.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083186.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083242.P7247398102828661569

`A008347(n)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A083242.P7247398102828661569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A008347 n - a (n - 2)

end

end A083242.P7247398102828661569

noncomputable section

/-- A083242: For n >= 3, a(n-3) + a(n-2) + a(n-1) + a(n) = prime(n); a(0) = 0, a(1) = 1, a(2) = 1.

Offset 0, canonical program `A083242.P7247398102828661569`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083242 (n : ℕ) : ℤ :=
  A083242.P7247398102828661569.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083242.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083279.P17762442484661658603

`runs[A356556(1+n)]`
-/

namespace A083279.P17762442484661658603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356556 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A083279.P17762442484661658603

noncomputable section

/-- A083279: Length of odd/even runs in A061419, where a(2n)=length of n-th run of even numbers in A061419 and a(2n-1)=length of n-th run of odd numbers.

Offset 1, canonical program `A083279.P17762442484661658603`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5012 terms. -/
def A083279 (n : ℕ) : ℤ :=
  (A083279.P17762442484661658603.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5012 terms. -/
def A083279.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083390.P13570770619546265520

`(A061346(n+1)-1)/2`
-/

namespace A083390.P13570770619546265520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061346 (n + 1) - 1 : ℚ) / 2

end

end A083390.P13570770619546265520

noncomputable section

/-- A083390: Integers m such that 2m + 1 divides lcm(1,3,5,...,2m - 1).

Offset 1, canonical program `A083390.P13570770619546265520`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A061346, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083390 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A083390.P13570770619546265520.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A061346, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083390.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A083403.P7960835283538737348

`Δ[A013928(1+∑[n])]`
-/

namespace A083403.P7960835283538737348
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (1 + ∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A083403.P7960835283538737348

noncomputable section

/-- A083403: Write the numbers 1, 2, ... in a triangle with n terms in the n-th row; a(n) = number of squarefree integers in n-th row.

Offset 1, canonical program `A083403.P7960835283538737348`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 446 terms. -/
def A083403 (n : ℕ) : ℤ :=
  A083403.P7960835283538737348.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 446 terms. -/
def A083403.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083532.P14524837623737021936

`A007369(n+2)-A007369(n+1)`
-/

namespace A083532.P14524837623737021936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007369 (n + 2) - A007369 (n + 1)

end

end A083532.P14524837623737021936

noncomputable section

/-- A083532: First difference sequence of A007369. Differences between impossible values for sum of divisors of n.

Offset 1, canonical program `A083532.P14524837623737021936`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007369, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083532 (n : ℕ) : ℤ :=
  A083532.P14524837623737021936.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007369, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083532.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A083708.P12213489656389351217

`A083707(n)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A083708.P12213489656389351217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  A083707 n + a (n - 3)

end

end A083708.P12213489656389351217

noncomputable section

/-- A083708: G.f.: (x+4*x^3+x^5)/((1-x)^2*(1-x^2)^2*(1-x^3)^2).

Offset 0, canonical program `A083708.P12213489656389351217`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083708 (n : ℕ) : ℤ :=
  A083708.P12213489656389351217.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083708.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083719.P4756835792184498132

`n*A014284(A028310(n))`
-/

namespace A083719.P4756835792184498132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A014284 (A028310 n).toNat

end

end A083719.P4756835792184498132

noncomputable section

/-- A083719: a(n) = n * [1 + sum(k=1 to n-1) prime(k)].

Offset 0, canonical program `A083719.P4756835792184498132`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083719 (n : ℕ) : ℤ :=
  A083719.P4756835792184498132.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083719.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083722.P9989339320121623736

`A034386(n+1)/A034386(A006530(n+1))`
-/

namespace A083722.P9989339320121623736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034386 (n + 1) : ℚ) / (A034386 (A006530 (n + 1)).toNat : ℚ)

end

end A083722.P9989339320121623736

noncomputable section

/-- A083722: Product of primes greater than the greatest prime factor of n but not greater than n.

Offset 1, canonical program `A083722.P9989339320121623736`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. -/
def A083722 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A083722.P9989339320121623736.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. -/
def A083722.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083725.P6174861882792676472

`n*(A036439(n+1)-1)`
-/

namespace A083725.P6174861882792676472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A036439 (n + 1) - 1)

end

end A083725.P6174861882792676472

noncomputable section

/-- A083725: a(n) = n * [1 + sum(k=1 to n) prime(k)].

Offset 0, canonical program `A083725.P6174861882792676472`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083725 (n : ℕ) : ℤ :=
  A083725.P6174861882792676472.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083725.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083726.P16605921250459075972

`n*A008864(abs(1-n)+1)`
-/

namespace A083726.P16605921250459075972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A008864 (|1 - (n : ℤ)| + 1).toNat

end

end A083726.P16605921250459075972

noncomputable section

/-- A083726: a(n) = (prime(n)+1)*n.

Offset 0, canonical program `A083726.P16605921250459075972`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083726 (n : ℕ) : ℤ :=
  A083726.P16605921250459075972.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083726.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083731.P18363278010153696186

`A010054(n)+Δ[A008284(A028310(n))]`
-/

namespace A083731.P18363278010153696186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008284 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + (f1 (n + 1) - f1 n)

end

end A083731.P18363278010153696186

noncomputable section

/-- A083731: Triangular array such that partial sums define A008284.

Offset 1, canonical program `A083731.P18363278010153696186`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083731 (n : ℕ) : ℤ :=
  A083731.P18363278010153696186.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083731.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084049.P14627945407384210214

`eq[A034690(n+1), A034690(n+2)]+1`
-/

namespace A084049.P14627945407384210214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034690 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A084049.P14627945407384210214

noncomputable section

/-- A084049: Numbers k such that k and k+1 have the same sum of digits of divisors; A034690(k) = A034690(k+1).

Offset 1, canonical program `A084049.P14627945407384210214`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. -/
def A084049 (n : ℕ) : ℤ :=
  (A084049.P14627945407384210214.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. -/
def A084049.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084196.P3162528290479558552

`A072627(A008864(1+n))-1`
-/

namespace A084196.P3162528290479558552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072627 (A008864 (1 + n)).toNat - 1

end

end A084196.P3162528290479558552

noncomputable section

/-- A084196: Number of primes q<prime(n) such that q+1 divides prime(n)+1.

Offset 1, canonical program `A084196.P3162528290479558552`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. -/
def A084196 (n : ℕ) : ℤ :=
  A084196.P3162528290479558552.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. -/
def A084196.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084220.P3476602202439273006

`∑{d}[n+1, A013954(#)*A334659((n+1)/#)]`
-/

namespace A084220.P3476602202439273006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A013954 d * A334659 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A084220.P3476602202439273006

noncomputable section

/-- A084220: a(n) = sigma_6(n^2)/sigma_3(n^2).

Offset 1, canonical program `A084220.P3476602202439273006`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084220 (n : ℕ) : ℤ :=
  A084220.P3476602202439273006.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084220.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084346.P15684392109665983060

`A004277(A082375(n))+1`
-/

namespace A084346.P15684392109665983060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A082375 n).toNat + 1

end

end A084346.P15684392109665983060

noncomputable section

/-- A084346: Triangle read by rows in which row n gives decomposition of Fib(n)*Fib(n+1) into non-adjacent Fibonacci numbers (given by their indices).

Offset 1, canonical program `A084346.P15684392109665983060`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084346 (n : ℕ) : ℤ :=
  A084346.P15684392109665983060.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084346.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084349.P2302578402751710961

`∩[A005117(n+1), A018825(n+1)]`
-/

namespace A084349.P2302578402751710961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A084349.P2302578402751710961

noncomputable section

/-- A084349: Squarefree numbers that are not the sum of two squares.

Offset 1, canonical program `A084349.P2302578402751710961`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6241 terms. -/
def A084349 (n : ℕ) : ℤ :=
  (A084349.P2302578402751710961.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6241 terms. -/
def A084349.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084365.P12351951049728921383

`A007947(A024619(n+1))`
-/

namespace A084365.P12351951049728921383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A024619 (n + 1)).toNat

end

end A084365.P12351951049728921383

noncomputable section

/-- A084365: Squarefree kernel of numbers that are not prime powers.

Offset 1, canonical program `A084365.P12351951049728921383`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A084365 (n : ℕ) : ℤ :=
  A084365.P12351951049728921383.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A084365.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A084534.P1021849949057106995

`abs(A110162(A061579(n)))`
-/

namespace A084534.P1021849949057106995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A110162 (A061579 n).toNat|

end

end A084534.P1021849949057106995

noncomputable section

/-- A084534: Triangle read by rows: T(n,0)=1, T(n,n)=2, T(n,m) = T(n-1,m-1) + Sum_{k=0..m} T(n-1-k,m-k).

Offset 0, canonical program `A084534.P1021849949057106995`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A084534 (n : ℕ) : ℤ :=
  A084534.P1021849949057106995.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A084534.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084694.P9348049789336525681

`A007531(A007675(n+1)+2)`
-/

namespace A084694.P9348049789336525681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (A007675 (n + 1) + 2).toNat

end

end A084694.P9348049789336525681

noncomputable section

/-- A084694: Squarefree numbers which are products of three consecutive numbers. I.e., squarefree numbers of the form k^3 - k.

Offset 1, canonical program `A084694.P9348049789336525681`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007675, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A084694 (n : ℕ) : ℤ :=
  A084694.P9348049789336525681.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007675, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A084694.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A084792.P10858906378560999072

`A077152(1+n)-1`
-/

namespace A084792.P10858906378560999072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077152 (1 + n) - 1

end

end A084792.P10858906378560999072

noncomputable section

/-- A084792: Primes other than those of the form prime(prime(n)+n-1).

Offset 1, canonical program `A084792.P10858906378560999072`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084792 (n : ℕ) : ℤ :=
  A084792.P10858906378560999072.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084792.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084969.P18318459922529985573

`11*A008364(n+1)`
-/

namespace A084969.P18318459922529985573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A008364 (n + 1)

end

end A084969.P18318459922529985573

noncomputable section

/-- A084969: Numbers whose smallest prime factor is 11.

Offset 1, canonical program `A084969.P18318459922529985573`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008364, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A084969 (n : ℕ) : ℤ :=
  A084969.P18318459922529985573.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008364, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A084969.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A085004.P6951409150480316668

`2*A085003(n+1)-(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A085004.P6951409150480316668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A085003 (n + 1) - (n + 1 : ℤ)

end

end A085004.P6951409150480316668

noncomputable section

/-- A085004: a(n)=2*A085003(n)-n.

Offset 1, canonical program `A085004.P6951409150480316668`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A085003, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A085004 (n : ℕ) : ℤ :=
  A085004.P6951409150480316668.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A085003, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A085004.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A085009.P6196488121462183132

`∑[A085008(1+n)+2]+2`
-/

namespace A085009.P6196488121462183132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085008 (1 + n) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A085009.P6196488121462183132

noncomputable section

/-- A085009: "Von Koch" sequence generated by {1,1,2}.

Offset 1, canonical program `A085009.P6196488121462183132`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085009 (n : ℕ) : ℤ :=
  A085009.P6196488121462183132.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085009.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085021.P7535736726841233516

`∑{d}[n+1, A008683(#)*A046051((n+1)/#)]`
-/

namespace A085021.P7535736726841233516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A046051 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A085021.P7535736726841233516

noncomputable section

/-- A085021: Number of prime factors of cyclotomic(n,2), which is A019320(n), the value of the n-th cyclotomic polynomial evaluated at x=2.

Offset 1, canonical program `A085021.P7535736726841233516`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1212 terms. -/
def A085021 (n : ℕ) : ℤ :=
  A085021.P7535736726841233516.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1212 terms. -/
def A085021.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085139.P10097873364966234401

`2*A247172(n*a(and(1, n+1)))` with `a(0)=1, a(1)=1`
-/

namespace A085139.P10097873364966234401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * A247172 ((n : ℤ) * a (Nat.land 1 (n + 1))).toNat

end

end A085139.P10097873364966234401

noncomputable section

/-- A085139: a(n) = Sum_{i=0..n-1} (1 + (-1)^(n-1-i))/2 * Sum_{j=0..i} a(j)*a(i-j) for n > 0, with a(0) = 1.

Offset 0, canonical program `A085139.P10097873364966234401`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A085139 (n : ℕ) : ℤ :=
  A085139.P10097873364966234401.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A085139.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085344.P7239685425615416102

`fo[A085341(n+1)-1]+1`
-/

namespace A085344.P7239685425615416102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085341 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A085344.P7239685425615416102

noncomputable section

/-- A085344: Least number x such that number of primes between sigma(x) and x equals n.

Offset 1, canonical program `A085344.P7239685425615416102`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3227 terms. -/
def A085344 (n : ℕ) : ℤ :=
  (A085344.P7239685425615416102.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3227 terms. -/
def A085344.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085387.P4663447753190101228

`(A066325(∑[n])+A005425(n))/2`
-/

namespace A085387.P4663447753190101228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066325 (∑ j ∈ Finset.range (n + 1), f1 j) + A005425 n : ℚ) / 2

end

end A085387.P4663447753190101228

noncomputable section

/-- A085387: E.g.f exp(x)*cosh(x+x^2/2).

Offset 0, canonical program `A085387.P4663447753190101228`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A085387 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A085387.P4663447753190101228.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A085387.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085388.P3862355329764916117

`A009999(n)-A004248(A038722(n+1))`
-/

namespace A085388.P3862355329764916117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009999 n - A004248 (A038722 (n + 1)).toNat

end

end A085388.P3862355329764916117

noncomputable section

/-- A085388: First differences of n^k.

Offset 1, canonical program `A085388.P3862355329764916117`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4726 terms. -/
def A085388 (n : ℕ) : ℤ :=
  A085388.P3862355329764916117.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4726 terms. -/
def A085388.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085403.P17921680985737888414

`-A006318(n+1-gcd(2, a(n-1)))` with `a(0)=1`
-/

namespace A085403.P17921680985737888414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -A006318 (n + 1 - Int.gcd 2 (a (n - 1)))

end

end A085403.P17921680985737888414

noncomputable section

/-- A085403: Expansion of (1-x+sqrt(1-6x+x^2))/2 in powers of x.

Offset 0, canonical program `A085403.P17921680985737888414`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 136 terms. -/
def A085403 (n : ℕ) : ℤ :=
  A085403.P17921680985737888414.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 136 terms. -/
def A085403.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085425.P14460580140874115341

`A000120(and(n, -(3*(n+1))))`
-/

namespace A085425.P14460580140874115341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.land (n : ℤ) (-(3 * (n + 1) : ℤ))).toNat

end

end A085425.P14460580140874115341

noncomputable section

/-- A085425: Number of minus ones in the symmetric signed digit expansion of n with q=2 (i.e., the representation of n in the (-1,0,1)_2 number system).

Offset 1, canonical program `A085425.P14460580140874115341`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085425 (n : ℕ) : ℤ :=
  A085425.P14460580140874115341.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085425.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085455.P7760136433906378682

`(-1)^n*A025565(n+1)`
-/

namespace A085455.P7760136433906378682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A025565 (n + 1)

end

end A085455.P7760136433906378682

noncomputable section

/-- A085455: Sum_{i=0..n} Sum_{j=0..i} a(j) * a(i-j) = (-3)^n.

Offset 0, canonical program `A085455.P7760136433906378682`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A085455 (n : ℕ) : ℤ :=
  A085455.P7760136433906378682.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A085455.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085604.P4679029593509629092

`A082786(n+1)+T(n-1,k)` with `a(0)=0`
-/

namespace A085604.P4679029593509629092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A082786 (n + 1) + SequenceMachineLib.triUp a n

end

end A085604.P4679029593509629092

noncomputable section

/-- A085604: T(n,k) = highest power of prime(k) dividing n!, read by rows.

Offset 1, canonical program `A085604.P4679029593509629092`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085604 (n : ℕ) : ℤ :=
  A085604.P4679029593509629092.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085604.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085625.P6702584574209148891

`eq[A025426(n), A169695(n)]`
-/

namespace A085625.P6702584574209148891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169695 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A085625.P6702584574209148891

noncomputable section

/-- A085625: Numbers that are the sum of 2 squares in exactly 2 ways.

Offset 1, canonical program `A085625.P6702584574209148891`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1668 terms. -/
def A085625 (n : ℕ) : ℤ :=
  (A085625.P6702584574209148891.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1668 terms. -/
def A085625.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085739.P13051598204807856095

`∑[A034953(1+n)]`
-/

namespace A085739.P13051598204807856095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034953 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A085739.P13051598204807856095

noncomputable section

/-- A085739: Partial sums of A034953(n).

Offset 1, canonical program `A085739.P13051598204807856095`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085739 (n : ℕ) : ℤ :=
  A085739.P13051598204807856095.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085739.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085856.P15661587018022403811

`∑{digits}[A000045(n), A002726(A002726(2*#+1)+1)]`
-/

namespace A085856.P15661587018022403811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A002726 (A002726 (2 * x + 1) + 1).toNat).sum

end

end A085856.P15661587018022403811

noncomputable section

/-- A085856: Number of 2's in decimal expansion of Fibonacci(n).

Offset 0, canonical program `A085856.P15661587018022403811`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 481 terms. -/
def A085856 (n : ℕ) : ℤ :=
  A085856.P15661587018022403811.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 481 terms. -/
def A085856.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085862.P8203223765781139278

`∑{digits}[A000045(n), A055641(#+2)]`
-/

namespace A085862.P8203223765781139278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A055641 (x + 2)).sum

end

end A085862.P8203223765781139278

noncomputable section

/-- A085862: Number of 8's in decimal expansion of Fibonacci(n).

Offset 0, canonical program `A085862.P8203223765781139278`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 481 terms. -/
def A085862 (n : ℕ) : ℤ :=
  A085862.P8203223765781139278.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 481 terms. -/
def A085862.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085880.P13933320555991114901

`A007318(n)*A168256(n)`
-/

namespace A085880.P13933320555991114901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A168256 n

end

end A085880.P13933320555991114901

noncomputable section

/-- A085880: Triangle T(n,k) read by rows: multiply row n of Pascal's triangle (A007318) by the n-th Catalan number (A000108).

Offset 0, canonical program `A085880.P13933320555991114901`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6838 terms. -/
def A085880 (n : ℕ) : ℤ :=
  A085880.P13933320555991114901.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6838 terms. -/
def A085880.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085948.P15940841111812481499

`∑[A085411(1+n)]`
-/

namespace A085948.P15940841111812481499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085411 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A085948.P15940841111812481499

noncomputable section

/-- A085948: Total number of elements in all subsets of {1,2,..,n} with relatively prime elements.

Offset 1, canonical program `A085948.P15940841111812481499`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. -/
def A085948 (n : ℕ) : ℤ :=
  A085948.P15940841111812481499.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. -/
def A085948.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085980.P3057810153162024508

`∑{digits}[A000040(n+1), A185016(#)]`
-/

namespace A085980.P3057810153162024508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A185016 x).sum

end

end A085980.P3057810153162024508

noncomputable section

/-- A085980: Number of 6's in decimal expansion of prime(n).

Offset 1, canonical program `A085980.P3057810153162024508`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085980 (n : ℕ) : ℤ :=
  A085980.P3057810153162024508.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085980.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085989.P6990637171742697713

`lt[A010052(n-A025426(n)), A025426(n)]`
-/

namespace A085989.P6990637171742697713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 ((n : ℤ) - A025426 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A085989.P6990637171742697713

noncomputable section

/-- A085989: Numbers that can be expressed as a sum of two squares, each >=2.

Offset 1, canonical program `A085989.P6990637171742697713`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2652 terms. -/
def A085989 (n : ℕ) : ℤ :=
  (A085989.P6990637171742697713.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2652 terms. -/
def A085989.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086014.P12741057087969494046

`∑{digits}[n², A011675(#)]`
-/

namespace A086014.P12741057087969494046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A011675 x).sum

end

end A086014.P12741057087969494046

noncomputable section

/-- A086014: Number of 6's in decimal expansion of n^2.

Offset 0, canonical program `A086014.P12741057087969494046`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086014 (n : ℕ) : ℤ :=
  A086014.P12741057087969494046.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086014.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086047.P15169021100382927899

`∑[A014614(1+n)]`
-/

namespace A086047.P15169021100382927899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014614 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086047.P15169021100382927899

noncomputable section

/-- A086047: Sum of first n 5-almost primes.

Offset 1, canonical program `A086047.P15169021100382927899`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086047 (n : ℕ) : ℤ :=
  A086047.P15169021100382927899.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086047.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086085.P5689504261399692228

`p?[A001614(A006254(n+1))]`
-/

namespace A086085.P5689504261399692228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001614 (A006254 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A086085.P5689504261399692228

noncomputable section

/-- A086085: Primes p such that p + floor(sqrt(p)) is prime.

Offset 1, canonical program `A086085.P5689504261399692228`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 285 terms. -/
def A086085 (n : ℕ) : ℤ :=
  A086085.P5689504261399692228.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 285 terms. -/
def A086085.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086354.P11978846609188503568

`A051802(2^(n+1))`
-/

namespace A086354.P11978846609188503568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 (2 ^ (n + 1))

end

end A086354.P11978846609188503568

noncomputable section

/-- A086354: Fixed point if (nonzero-digit product)-function at initial value 2^n is iterated.

Offset 1, canonical program `A086354.P11978846609188503568`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051802, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A086354 (n : ℕ) : ℤ :=
  A086354.P11978846609188503568.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051802, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A086354.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A086355.P16316922587585958246

`A051802(A000040(n+1))`
-/

namespace A086355.P16316922587585958246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 (A000040 (n + 1)).toNat

end

end A086355.P16316922587585958246

noncomputable section

/-- A086355: Fixed point if [nonzero-digit product]-function at initial-value=prime(n) is iterated.

Offset 1, canonical program `A086355.P16316922587585958246`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051802, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A086355 (n : ℕ) : ℤ :=
  A086355.P16316922587585958246.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051802, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A086355.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A086360.P14079381084218253739

`dr((A006093(n)+1)*a(n-1))` with `a(0)=1`
-/

namespace A086360.P14079381084218253739
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.digitalRoot ((A006093 n + 1) * (a (n - 1) : ℤ))

end

end A086360.P14079381084218253739

noncomputable section

/-- A086360: The n-th primorial number reduced modulo 9.

Offset 0, canonical program `A086360.P14079381084218253739`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086360 (n : ℕ) : ℤ :=
  (A086360.P14079381084218253739.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086360.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086618.P9473914020153117651

`A002893(n)-(A087457(n+1)-A002893(n))/2`
-/

namespace A086618.P9473914020153117651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002893 n : ℚ) - (A087457 (n + 1) - A002893 n : ℚ) / 2

end

end A086618.P9473914020153117651

noncomputable section

/-- A086618: a(n) = Sum{k=0..n} binomial(n,k)^2*C(k), where C() = A000108() are the Catalan numbers.

Offset 0, canonical program `A086618.P9473914020153117651`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. -/
def A086618 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A086618.P9473914020153117651.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. -/
def A086618.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086749.P9919703632772900435

`∑[A038580(1+n)]`
-/

namespace A086749.P9919703632772900435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038580 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A086749.P9919703632772900435

noncomputable section

/-- A086749: Partial sums of A038580.

Offset 1, canonical program `A086749.P9919703632772900435`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086749 (n : ℕ) : ℤ :=
  A086749.P9919703632772900435.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086749.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087172.P11848992007905839176

`n+1-A066628(n+1)`
-/

namespace A087172.P11848992007905839176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A066628 (n + 1)

end

end A087172.P11848992007905839176

noncomputable section

/-- A087172: Greatest Fibonacci number that does not exceed n.

Offset 1, canonical program `A087172.P11848992007905839176`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A066628, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A087172 (n : ℕ) : ℤ :=
  A087172.P11848992007905839176.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A066628, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A087172.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A087428.P12738415136705271777

`A087427(n+3)%A004139(n+1)`
-/

namespace A087428.P12738415136705271777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087427 (n + 3)) (A004139 (n + 1))

end

end A087428.P12738415136705271777

noncomputable section

/-- A087428: a(n) = ((p-1)/2 * (q-1)/2) mod p where p = (n+1)-th odd prime, q = n-th odd prime.

Offset 1, canonical program `A087428.P12738415136705271777`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087428 (n : ℕ) : ℤ :=
  A087428.P12738415136705271777.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087428.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087429.P13691814880217108665

`floor(Δ[1/A006530(2*n+1-n)])²`
-/

namespace A087429.P13691814880217108665
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A006530 (2 * n + 1 - n) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋ ^ 2

end

end A087429.P13691814880217108665

noncomputable section

/-- A087429: a(n) = 1 if gpf(n) < gpf(n+1), otherwise 0, where gpf = A006530 (greatest prime factor).

Offset 1, canonical program `A087429.P13691814880217108665`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087429 (n : ℕ) : ℤ :=
  A087429.P13691814880217108665.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087429.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087479.P10953408168577437528

`A087475(A025581(n))%∑[A010054(n)]`
-/

namespace A087479.P10953408168577437528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087475 (A025581 n).toNat) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087479.P10953408168577437528

noncomputable section

/-- A087479: Triangle read by rows where the n-th row has n terms: T(n,i)=i^2+4 mod n.

Offset 1, canonical program `A087479.P10953408168577437528`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087479 (n : ℕ) : ℤ :=
  A087479.P10953408168577437528.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087479.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087656.P14326649490418475968

`A059975(2+n)`
-/

namespace A087656.P14326649490418475968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059975 (2 + n)

end

end A087656.P14326649490418475968

noncomputable section

/-- A087656: Let f be defined on the rationals by f(p/q) =(p+1)/(q+1)=p_{1}/q_{1} where (p_{1},q_{1})=1. Let f^k(p/q)=p_{k}/q_{k} where (p_{k},q_{k})=1. Sequence gives least k such that p_{k}-q_{k} = 1 starting at n.

Offset 3, canonical program `A087656.P14326649490418475968`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087656 (n : ℕ) : ℤ :=
  A087656.P14326649490418475968.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087656.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087755.P1652042677498438243

`A087748(C(row(n)+2, 2)+col(n)+1)`
-/

namespace A087755.P1652042677498438243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087748 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + (SequenceMachineLib.triCol n + 1))

end

end A087755.P1652042677498438243

noncomputable section

/-- A087755: Triangle read by rows: Stirling numbers of the first kind (A008275) mod 2.

Offset 1, canonical program `A087755.P1652042677498438243`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A087748, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A087755 (n : ℕ) : ℤ :=
  A087755.P1652042677498438243.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A087748, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A087755.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A087758.P10017905867318136785

`lt[0, A051105(abs(1-n)+1)]+1`
-/

namespace A087758.P10017905867318136785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051105 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A087758.P10017905867318136785

noncomputable section

/-- A087758: Index of first occurrence of n in A005229.

Offset 1, canonical program `A087758.P10017905867318136785`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6866 terms. -/
def A087758 (n : ℕ) : ℤ :=
  (A087758.P10017905867318136785.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6866 terms. -/
def A087758.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087915.P15618837605475670392

`2*(A005099(n+1)-1)`
-/

namespace A087915.P15618837605475670392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A005099 (n + 1) - 1)

end

end A087915.P15618837605475670392

noncomputable section

/-- A087915: Even numbers k such that 2*k+3 is a prime.

Offset 1, canonical program `A087915.P15618837605475670392`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087915 (n : ℕ) : ℤ :=
  A087915.P15618837605475670392.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087915.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087943.P15313803250055201287

`lt[A074941(n+1), 1]+1`
-/

namespace A087943.P15313803250055201287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074941 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A087943.P15313803250055201287

noncomputable section

/-- A087943: Numbers n such that 3 divides sigma(n).

Offset 1, canonical program `A087943.P15313803250055201287`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087943 (n : ℕ) : ℤ :=
  (A087943.P15313803250055201287.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087943.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088007.P4474793135921286268

`lt[A033879(n+1)², n+2]+1`
-/

namespace A088007.P4474793135921286268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A088007.P4474793135921286268

noncomputable section

/-- A088007: Numbers n such that abs(sigma(n) - 2n) <= sqrt(n).

Offset 1, canonical program `A088007.P4474793135921286268`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 886 terms. -/
def A088007 (n : ℕ) : ℤ :=
  (A088007.P4474793135921286268.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 886 terms. -/
def A088007.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088070.P18152770894034870490

`A063464(n+1)+1`
-/

namespace A088070.P18152770894034870490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063464 (n + 1) + 1

end

end A088070.P18152770894034870490

noncomputable section

/-- A088070: Numbers sandwiched between two numbers having the same number of prime divisors.

Offset 1, canonical program `A088070.P18152770894034870490`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A063464, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A088070 (n : ℕ) : ℤ :=
  A088070.P18152770894034870490.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A063464, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A088070.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A088135.P872632457780307146

`A007652(n+1)+A077648(n+1)`
-/

namespace A088135.P872632457780307146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007652 (n + 1) + A077648 (n + 1)

end

end A088135.P872632457780307146

noncomputable section

/-- A088135: Sum of first and last digits of n-th prime.

Offset 1, canonical program `A088135.P872632457780307146`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088135 (n : ℕ) : ℤ :=
  A088135.P872632457780307146.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088135.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088383.P2884301962775713231

`lt[A074828(n+2)^4, n+1]+2`
-/

namespace A088383.P2884301962775713231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 (n + 2) ^ 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A088383.P2884301962775713231

noncomputable section

/-- A088383: Numbers greater than the 4th power of their smallest prime factor.

Offset 1, canonical program `A088383.P2884301962775713231`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088383 (n : ℕ) : ℤ :=
  (A088383.P2884301962775713231.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088383.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088420.P1927350733136831084

`or(A101264(n+2)+1, A101264(2*n+3))`
-/

namespace A088420.P1927350733136831084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A101264 (n + 2) + 1) (A101264 (2 * n + 3))

end

end A088420.P1927350733136831084

noncomputable section

/-- A088420: Number of primes in arithmetic progression starting with 3 and with d = 2n.

Offset 1, canonical program `A088420.P1927350733136831084`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088420 (n : ℕ) : ℤ :=
  A088420.P1927350733136831084.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088420.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088431.P14447499120009447117

`2-Δ[A073089(n+1)]`
-/

namespace A088431.P14447499120009447117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A088431.P14447499120009447117

noncomputable section

/-- A088431: Half of the (n+1)-st component of the continued fraction expansion of Sum_{k>=0} 1/2^(2^k).

Offset 1, canonical program `A088431.P14447499120009447117`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088431 (n : ℕ) : ℤ :=
  A088431.P14447499120009447117.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088431.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088435.P13814468116043885168

`Δ[A073089(n+2)]+2`
-/

namespace A088435.P13814468116043885168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073089 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A088435.P13814468116043885168

noncomputable section

/-- A088435: 1/2 + half of the (n+1)-st component of the continued fraction expansion of sum(k>=1,1/3^(2^k)).

Offset 1, canonical program `A088435.P13814468116043885168`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088435 (n : ℕ) : ℤ :=
  A088435.P13814468116043885168.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088435.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088529.P7080797578101020587

`A001222(n+2)/A066922(n+2)`
-/

namespace A088529.P7080797578101020587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (n + 2) : ℚ) / (A066922 (n + 2) : ℚ)

end

end A088529.P7080797578101020587

noncomputable section

/-- A088529: Numerator of Bigomega(n)/Omega(n).

Offset 2, canonical program `A088529.P7080797578101020587`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A088529 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A088529.P7080797578101020587.a (n - 2))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A088529.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088531.P514021030661575989

`lcm(A000720(n+2), A022559(n+2))/A000720(n+2)`
-/

namespace A088531.P514021030661575989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000720 (n + 2)) (A022559 (n + 2)) : ℚ) / (A000720 (n + 2) : ℚ)

end

end A088531.P514021030661575989

noncomputable section

/-- A088531: Numerator of bigomega(n!)/omega(n!).

Offset 2, canonical program `A088531.P514021030661575989`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A088531 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A088531.P514021030661575989.a (n - 2))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A088531.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088821.P3945839753920840161

`∑[A006530(A074828(n+1))]-1`
-/

namespace A088821.P3945839753920840161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A074828 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A088821.P3945839753920840161

noncomputable section

/-- A088821: a(n) is the sum of smallest prime factors of numbers from 1 to n.

Offset 1, canonical program `A088821.P3945839753920840161`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088821 (n : ℕ) : ℤ :=
  A088821.P3945839753920840161.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088821.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088829.P14350695026302235079

`2*A028983(1+n)`
-/

namespace A088829.P14350695026302235079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028983 (1 + n)

end

end A088829.P14350695026302235079

noncomputable section

/-- A088829: Even numbers with even abundance.

Offset 1, canonical program `A088829.P14350695026302235079`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088829 (n : ℕ) : ℤ :=
  A088829.P14350695026302235079.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088829.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088863.P3148194011983936159

`A046051(p?[xor(1, n)])`
-/

namespace A088863.P3148194011983936159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046051 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A088863.P3148194011983936159

noncomputable section

/-- A088863: Number of prime factors of n-th Mersenne number M(p_n).

Offset 1, canonical program `A088863.P3148194011983936159`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 197 terms. -/
def A088863 (n : ℕ) : ℤ :=
  A088863.P3148194011983936159.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 197 terms. -/
def A088863.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088954.P1995228907627646483

`∑[A088932(floor(n/2))]`
-/

namespace A088954.P1995228907627646483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088932 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088954.P1995228907627646483

noncomputable section

/-- A088954: G.f.: 1/((1-x)^2*(1-x^2)*(1-x^4)*(1-x^8)*(1-x^16)).

Offset 0, canonical program `A088954.P1995228907627646483`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088954 (n : ℕ) : ℤ :=
  A088954.P1995228907627646483.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088954.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088978.P17397238697245219106

`col(A039702(n+1)+4)`
-/

namespace A088978.P17397238697245219106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A039702 (n + 1) + 4).toNat

end

end A088978.P17397238697245219106

noncomputable section

/-- A088978: Number of Pythagorean triangles having the n-th prime prime(n) as one of their sides.

Offset 1, canonical program `A088978.P17397238697245219106`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088978 (n : ℕ) : ℤ :=
  (A088978.P17397238697245219106.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088978.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089038.P15373433715665386257

`A161720(3+n)+1`
-/

namespace A089038.P15373433715665386257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161720 (3 + n) + 1

end

end A089038.P15373433715665386257

noncomputable section

/-- A089038: Nonnegative numbers k such that 2k+5 is prime.

Offset 1, canonical program `A089038.P15373433715665386257`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089038 (n : ℕ) : ℤ :=
  A089038.P15373433715665386257.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089038.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089079.P6778653830387832625

`(A045458(1+n)+23)/7`
-/

namespace A089079.P6778653830387832625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045458 (1 + n) + 23 : ℚ) / 7

end

end A089079.P6778653830387832625

noncomputable section

/-- A089079: Numbers n such that 7*n - 23 is prime.

Offset 1, canonical program `A089079.P6778653830387832625`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089079 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A089079.P6778653830387832625.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089079.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089101.P14565553806755914979

`(A038194(n+1)+A020719(n))%10`
-/

namespace A089101.P14565553806755914979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038194 (n + 1) + A020719 n) 10

end

end A089101.P14565553806755914979

noncomputable section

/-- A089101: a(n) = (n - 4 + prime(n) mod 9) mod 10.

Offset 1, canonical program `A089101.P14565553806755914979`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089101 (n : ℕ) : ℤ :=
  A089101.P14565553806755914979.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089101.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089309.P10120023621371103171

`A000120(and(n, xor(n, -n)-n))`
-/

namespace A089309.P10120023621371103171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.land (n : ℤ) (Int.xor (n : ℤ) (-(n : ℤ)) - (n : ℤ))).toNat

end

end A089309.P10120023621371103171

noncomputable section

/-- A089309: Write n in binary; a(n) = length of the rightmost run of 1's.

Offset 0, canonical program `A089309.P10120023621371103171`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089309 (n : ℕ) : ℤ :=
  A089309.P10120023621371103171.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089309.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089389.P13874275649338445908

`A111234(1+n)%(n+2)`
-/

namespace A089389.P13874275649338445908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A111234 (1 + n)) (n + 2 : ℤ)

end

end A089389.P13874275649338445908

noncomputable section

/-- A089389: Sum of the smallest and the largest nontrivial divisor of n or 0 if n is 1 or a prime.

Offset 1, canonical program `A089389.P13874275649338445908`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089389 (n : ℕ) : ℤ :=
  A089389.P13874275649338445908.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089389.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089442.P1014451239977324603

`p?[10*A008864(n+1)+1]`
-/

namespace A089442.P1014451239977324603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A008864 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A089442.P1014451239977324603

noncomputable section

/-- A089442: Primes p such that (p-11)/10 is also a prime.

Offset 1, canonical program `A089442.P1014451239977324603`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1496 terms. -/
def A089442 (n : ℕ) : ℤ :=
  A089442.P1014451239977324603.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1496 terms. -/
def A089442.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089655.P8706820637679867841

`A003557(2+n)*A003557(A004277(n))`
-/

namespace A089655.P8706820637679867841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (2 + n) * A003557 (A004277 n).toNat

end

end A089655.P8706820637679867841

noncomputable section

/-- A089655: a(1)=1 and for n>=2 a(n) is the denominator of A(n) (see comment for A(n) definition).

Offset 1, canonical program `A089655.P8706820637679867841`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A089655 (n : ℕ) : ℤ :=
  A089655.P8706820637679867841.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A089655.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089809.P658396964107344117

`gcd(2, A001961(n+1))-1`
-/

namespace A089809.P658396964107344117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A001961 (n + 1)) : ℤ) - 1

end

end A089809.P658396964107344117

noncomputable section

/-- A089809: Complement of A078588.

Offset 1, canonical program `A089809.P658396964107344117`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089809 (n : ℕ) : ℤ :=
  A089809.P658396964107344117.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089809.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089824.P15792195912171639633

`A045319(eq[A001223(n+1), A007605(n+1)])`
-/

namespace A089824.P15792195912171639633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007605 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A089824.P15792195912171639633

noncomputable section

/-- A089824: Primes p such that the next prime after p can be obtained from p by adding the sum of the digits of p.

Offset 1, canonical program `A089824.P15792195912171639633`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 258 terms. -/
def A089824 (n : ℕ) : ℤ :=
  A089824.P15792195912171639633.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 258 terms. -/
def A089824.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089889.P34863561432279640

`Δ[A022554(n)]*A089887(n+1)`
-/

namespace A089889.P34863561432279640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022554 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A089887 (n + 1)

end

end A089889.P34863561432279640

noncomputable section

/-- A089889: Number of subsets of {1,.., n} containing exactly one square.

Offset 1, canonical program `A089889.P34863561432279640`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 346 terms. -/
def A089889 (n : ℕ) : ℤ :=
  A089889.P34863561432279640.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 346 terms. -/
def A089889.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089944.P785157555384208964

`A059298(n)/A007318(n)`
-/

namespace A089944.P785157555384208964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059298 n : ℚ) / (A007318 n : ℚ)

end

end A089944.P785157555384208964

noncomputable section

/-- A089944: Square array, read by antidiagonals, where the n-th row is the n-th binomial transform of the natural numbers, with T(0,k) = (k+1) for k>=0.

Offset 0, canonical program `A089944.P785157555384208964`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3342 terms. -/
def A089944 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A089944.P785157555384208964.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3342 terms. -/
def A089944.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089951.P17069640243098434441

`eq[A000030(n), A002993(n)]`
-/

namespace A089951.P17069640243098434441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002993 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A089951.P17069640243098434441

noncomputable section

/-- A089951: Numbers having the same leading decimal digits as their squares.

Offset 1, canonical program `A089951.P17069640243098434441`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1093 terms. -/
def A089951 (n : ℕ) : ℤ :=
  (A089951.P17069640243098434441.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1093 terms. -/
def A089951.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090081.P3944922333172897926

`lt[A006530(n+1)^3, n+2]+1`
-/

namespace A090081.P3944922333172897926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) ^ 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A090081.P3944922333172897926

noncomputable section

/-- A090081: Cube root-smooth numbers: numbers k whose largest prime factor does not exceed the cube root of k.

Offset 1, canonical program `A090081.P3944922333172897926`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2720 terms. -/
def A090081 (n : ℕ) : ℤ :=
  (A090081.P3944922333172897926.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2720 terms. -/
def A090081.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090173.P11459950233959549674

`A090171((n-1)%(n+1))`
-/

namespace A090173.P11459950233959549674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090171 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A090173.P11459950233959549674

noncomputable section

/-- A090173: Triangle read by rows, related to Pascal's triangle read mod 2, starting with 0, 0, 1.

Offset 0, canonical program `A090173.P11459950233959549674`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A090173 (n : ℕ) : ℤ :=
  A090173.P11459950233959549674.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A090173.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090317.P5857673356716832628

`2*A007854(n)-A049027(n+1)`
-/

namespace A090317.P5857673356716832628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007854 n - A049027 (n + 1)

end

end A090317.P5857673356716832628

noncomputable section

/-- A090317: Row sums of triangle in A090285.

Offset 0, canonical program `A090317.P5857673356716832628`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 154 terms. -/
def A090317 (n : ℕ) : ℤ :=
  A090317.P5857673356716832628.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 154 terms. -/
def A090317.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090345.P5328940994270378772

`A060576(n)*A185087(A289207(n))`
-/

namespace A090345.P5328940994270378772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n * A185087 (A289207 n).toNat

end

end A090345.P5328940994270378772

noncomputable section

/-- A090345: Number of Motzkin paths of length n with no level steps at even level.

Offset 0, canonical program `A090345.P5328940994270378772`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 254 terms. -/
def A090345 (n : ℕ) : ℤ :=
  A090345.P5328940994270378772.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 254 terms. -/
def A090345.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090346.P12809804946488414554

`∏{e}[record[A006530(n+2)]+A000040(n+2), #+1]`
-/

namespace A090346.P12809804946488414554
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + A000040 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A090346.P12809804946488414554

noncomputable section

/-- A090346: Number of divisors of prime(n) + prime(n+1).

Offset 1, canonical program `A090346.P12809804946488414554`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9592 terms. -/
def A090346 (n : ℕ) : ℤ :=
  (A090346.P12809804946488414554.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9592 terms. -/
def A090346.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090350.P9527209610901398862

`floor(A062298(n+1)/(2-A010051(n+1)))`
-/

namespace A090350.P9527209610901398862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A062298 (n + 1) : ℚ) / (2 - A010051 (n + 1) : ℚ)⌋

end

end A090350.P9527209610901398862

noncomputable section

/-- A090350: a(n) = Floor[(n-PrimePi[n])/(2-PrimePi[n]+PrimePi[n-1])].

Offset 1, canonical program `A090350.P9527209610901398862`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A090350 (n : ℕ) : ℤ :=
  A090350.P9527209610901398862.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A090350.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090412.P5090535877680576514

`(3*a(n-1)-A105523(n))/2` with `a(0)=1`
-/

namespace A090412.P5090535877680576514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (3 * a (n - 1) - (A105523 n : ℚ)) / 2

end

end A090412.P5090535877680576514

noncomputable section

/-- A090412: A Chebyshev transform of 2^n.

Offset 0, canonical program `A090412.P5090535877680576514`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 345 terms. -/
def A090412 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A090412.P5090535877680576514.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 345 terms. -/
def A090412.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090432.P416990136523759619

`A000040(lt[A007953(n+1), A007605(n+1)]+1)`
-/

namespace A090432.P416990136523759619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007605 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A090432.P416990136523759619

noncomputable section

/-- A090432: Primes prime(k) having a greater sum of digits than does k.

Offset 1, canonical program `A090432.P416990136523759619`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6908 terms. -/
def A090432 (n : ℕ) : ℤ :=
  A090432.P416990136523759619.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6908 terms. -/
def A090432.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090438.P9680101171174943967

`abs(A062139(A007606(1+n)-1))`
-/

namespace A090438.P9680101171174943967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A062139 (A007606 (1 + n) - 1).toNat|

end

end A090438.P9680101171174943967

noncomputable section

/-- A090438: Generalized Stirling2 array (4,2).

Offset 1, canonical program `A090438.P9680101171174943967`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1156 terms. -/
def A090438 (n : ℕ) : ℤ :=
  A090438.P9680101171174943967.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1156 terms. -/
def A090438.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090449.P11442806557997689387

`A090447(C(n+5, 2)+4)`
-/

namespace A090449.P11442806557997689387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090447 (Nat.choose (n + 5) 2 + 4)

end

end A090449.P11442806557997689387

noncomputable section

/-- A090449: Fifth column (m=4) of triangle A090447.

Offset 4, canonical program `A090449.P11442806557997689387`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A090447, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A090449 (n : ℕ) : ℤ :=
  A090449.P11442806557997689387.a (n - 4)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A090447, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A090449.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A090614.P12269328603561590849

`A089033(n+1)/2`
-/

namespace A090614.P12269328603561590849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089033 (n + 1) : ℚ) / 2

end

end A090614.P12269328603561590849

noncomputable section

/-- A090614: Numbers n such that 14n+3 is prime.

Offset 1, canonical program `A090614.P12269328603561590849`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A089033, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A090614 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A090614.P12269328603561590849.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A089033, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A090614.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A090622.P16115848221094637957

`val((col(n)+2)!, A004736(n+1)+1)`
-/

namespace A090622.P16115848221094637957
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.factorial (SequenceMachineLib.triCol n + 2)) (A004736 (n + 1) + 1).toNat

end

end A090622.P16115848221094637957

noncomputable section

/-- A090622: Square array read by antidiagonals of highest power of k dividing n! (with n,k>1).

Offset 2, canonical program `A090622.P16115848221094637957`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2414 terms. -/
def A090622 (n : ℕ) : ℤ :=
  (A090622.P16115848221094637957.a (n - 2) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2414 terms. -/
def A090622.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090722.P2968756562860829785

`round(sqrt(A138401(4+n)%10))`
-/

namespace A090722.P2968756562860829785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Int.tmod (A138401 (4 + n)) 10 : ℝ))

end

end A090722.P2968756562860829785

noncomputable section

/-- A090722: a(n) = if 10 - Mod(Prime(n),10) == {1,3,7,9} respectively then {1,2,3,0}.

Offset 4, canonical program `A090722.P2968756562860829785`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9997 terms. -/
def A090722 (n : ℕ) : ℤ :=
  A090722.P2968756562860829785.a (n - 4)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9997 terms. -/
def A090722.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090892.P11463110273139367639

`lt[A093178(A001951(n)), 2]`
-/

namespace A090892.P11463110273139367639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A001951 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A090892.P11463110273139367639

noncomputable section

/-- A090892: Solutions x to equation floor(x*r*floor(x/r)) = floor(x/r*floor(x*r)) when r = sqrt(2).

Offset 0, canonical program `A090892.P11463110273139367639`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A090892 (n : ℕ) : ℤ :=
  (A090892.P11463110273139367639.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A090892.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090996.P7344162869815842707

`a(floor(n/2))+1-A043545(n)` with `a(0)=0`
-/

namespace A090996.P7344162869815842707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat + 1 - A043545 n

end

end A090996.P7344162869815842707

noncomputable section

/-- A090996: Number of leading 1's in binary expansion of n.

Offset 0, canonical program `A090996.P7344162869815842707`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A090996 (n : ℕ) : ℤ :=
  A090996.P7344162869815842707.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A090996.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091046.P9109015401925746635

`∑{#}[n, A008277(C(n+1, 2)+#+1)*A005493(#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A091046.P9109015401925746635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008277 (Nat.choose (n + 1) 2 + (k + 1)) * A005493 k

end

end A091046.P9109015401925746635

noncomputable section

/-- A091046: Stirling transform of first differences of Bell numbers (A005493), if offset zero: a(n) = Sum_{k=1..n} A008277(n,k)*A005493(k).

Offset 1, canonical program `A091046.P9109015401925746635`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008277, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091046 (n : ℕ) : ℤ :=
  A091046.P9109015401925746635.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008277, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091046.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A091072.P3212609419497778136

`eq[1, A073089(2*n+1)]`
-/

namespace A091072.P3212609419497778136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073089 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091072.P3212609419497778136

noncomputable section

/-- A091072: Positive numbers k such that the Kronecker Symbol (-1 / k) > 0.

Offset 1, canonical program `A091072.P3212609419497778136`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091072 (n : ℕ) : ℤ :=
  (A091072.P3212609419497778136.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091072.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091148.P9253221120876796197

`∑{#}[n, (-1)^(n-#)*C(n, #)*A249925(#)]`
-/

namespace A091148.P9253221120876796197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A249925 k : ℚ)

end

end A091148.P9253221120876796197

noncomputable section

/-- A091148: Expansion of (1-x-sqrt(1-2x-19x^2))/(10x^2).

Offset 0, canonical program `A091148.P9253221120876796197`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A091148 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A091148.P9253221120876796197.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A091148.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091177.P17069457608177262001

`lt[1, A039701(n+1)]+1`
-/

namespace A091177.P17069457608177262001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039701 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091177.P17069457608177262001

noncomputable section

/-- A091177: Numbers m such that the m-th prime is of the form 3*k-1.

Offset 1, canonical program `A091177.P17069457608177262001`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5011 terms. -/
def A091177 (n : ℕ) : ℤ :=
  (A091177.P17069457608177262001.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5011 terms. -/
def A091177.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091178.P17670734462985012813

`∪[A160592(n+1), A160594(n+1)]`
-/

namespace A091178.P17670734462985012813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091178.P17670734462985012813

noncomputable section

/-- A091178: Numbers k such that k-th prime is of the form 6*m+1.

Offset 1, canonical program `A091178.P17670734462985012813`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091178 (n : ℕ) : ℤ :=
  (A091178.P17670734462985012813.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091178.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091194.P8566147046527148789

`∑[round(A001065(n+1)/(2*n+3))]`
-/

namespace A091194.P8566147046527148789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A001065 (n + 1) : ℚ) / (2 * n + 3 : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P8566147046527148789

noncomputable section

/-- A091194: Number of abundant numbers <= n.

Offset 1, canonical program `A091194.P8566147046527148789`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091194 (n : ℕ) : ℤ :=
  A091194.P8566147046527148789.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091194.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091233.P10406429357354494568

`A005518(n+1)-A005517(n+1)+1`
-/

namespace A091233.P10406429357354494568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005518 (n + 1) - A005517 (n + 1) + 1

end

end A091233.P10406429357354494568

noncomputable section

/-- A091233: (Largest Matula-Goebel number encoding a tree with n nodes) - (smallest Matula-Goebel number encoding a tree with n nodes).

Offset 1, canonical program `A091233.P10406429357354494568`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005517, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091233 (n : ℕ) : ℤ :=
  A091233.P10406429357354494568.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005517, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091233.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A091259.P8343096031813082680

`A001158(n+1)/gcd(A001158(n+1), A074400(n+1))`
-/

namespace A091259.P8343096031813082680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001158 (n + 1) : ℚ) / (Int.gcd (A001158 (n + 1)) (A074400 (n + 1)) : ℚ)

end

end A091259.P8343096031813082680

noncomputable section

/-- A091259: Numerator of sigma_3(n)/sigma(n).

Offset 1, canonical program `A091259.P8343096031813082680`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091259 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A091259.P8343096031813082680.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091259.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091290.P4448066283075349517

`lt[A092403(A028310(n)), A088580(2*n+1)]`
-/

namespace A091290.P4448066283075349517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092403 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A091290.P4448066283075349517

noncomputable section

/-- A091290: Numbers k such that sigma(k) + sigma(k+1) <= sigma(2*k+1).

Offset 1, canonical program `A091290.P4448066283075349517`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 908 terms. -/
def A091290 (n : ℕ) : ℤ :=
  (A091290.P4448066283075349517.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 908 terms. -/
def A091290.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091371.P17578851718721117187

`A061228(n+1)-A064800(n+1)`
-/

namespace A091371.P17578851718721117187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061228 (n + 1) - A064800 (n + 1)

end

end A091371.P17578851718721117187

noncomputable section

/-- A091371: Smallest prime factor of n - number of prime factors of n with multiplicity.

Offset 1, canonical program `A091371.P17578851718721117187`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091371 (n : ℕ) : ℤ :=
  A091371.P17578851718721117187.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091371.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091375.P9196329194725387790

`lt[A074828(n+1), A001222(n+1)]+1`
-/

namespace A091375.P9196329194725387790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A091375.P9196329194725387790

noncomputable section

/-- A091375: Numbers k with property that the number of prime factors of k (counted with repetition) exceeds the smallest prime factor of k.

Offset 1, canonical program `A091375.P9196329194725387790`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9923 terms. -/
def A091375 (n : ℕ) : ℤ :=
  (A091375.P9196329194725387790.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9923 terms. -/
def A091375.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091377.P7351627192632326884

`lt[A001222(n+1), A074828(n+1)]+1`
-/

namespace A091377.P7351627192632326884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A091377.P7351627192632326884

noncomputable section

/-- A091377: Numbers having fewer prime factors than the value of their smallest prime factor.

Offset 1, canonical program `A091377.P7351627192632326884`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7505 terms. -/
def A091377 (n : ℕ) : ℤ :=
  (A091377.P7351627192632326884.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7505 terms. -/
def A091377.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091571.P3835739435343640567

`7*(n+1)+2*A087866(n)`
-/

namespace A091571.P3835739435343640567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * (n + 1) : ℤ) + 2 * A087866 n

end

end A091571.P3835739435343640567

noncomputable section

/-- A091571: Poincaré series [or Poincare series] of the preprojective algebra of an extended Dynkin diagram of type E_8.

Offset 0, canonical program `A091571.P3835739435343640567`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A087866, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091571 (n : ℕ) : ℤ :=
  A091571.P3835739435343640567.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A087866, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091571.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A091593.P16925671415357255320

`∏[-ratio[A154825(n)]]`
-/

namespace A091593.P16925671415357255320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154825 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((f2 (n + 1) : ℚ) / (f2 n : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A091593.P16925671415357255320

noncomputable section

/-- A091593: Reversion of Jacobsthal numbers A001045.

Offset 0, canonical program `A091593.P16925671415357255320`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A091593 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A091593.P16925671415357255320.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A091593.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091598.P8490025186975276749

`2*A091597(n)-A055248(n)`
-/

namespace A091598.P8490025186975276749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A091597 n - A055248 n

end

end A091598.P8490025186975276749

noncomputable section

/-- A091598: Triangle read by rows: T(n,0) = A078008(n), T(n,m) = T(n-1,m-1) + T(n-1,m).

Offset 0, canonical program `A091598.P8490025186975276749`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091598 (n : ℕ) : ℤ :=
  A091598.P8490025186975276749.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091598.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091806.P2486439758366413823

`A092886(n)/gcd(A092886(n), A105309(n))`
-/

namespace A091806.P2486439758366413823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092886 n : ℚ) / (Int.gcd (A092886 n) (A105309 n) : ℚ)

end

end A091806.P2486439758366413823

noncomputable section

/-- A091806: Given the infinite continued fraction i+(i/(i+(i/(i+...)))), where i is the square root of (-1), this is the numerator of the real part of the convergents.

Offset 1, canonical program `A091806.P2486439758366413823`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 316 terms. -/
def A091806 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A091806.P2486439758366413823.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 316 terms. -/
def A091806.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091842.P827728373832057480

`A095660(A095660(Δ[A007090(n)]))`
-/

namespace A091842.P827728373832057480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095660 (A095660 (f1 (n + 1) - f1 n).toNat).toNat

end

end A091842.P827728373832057480

noncomputable section

/-- A091842: Lengths of suffix blocks associated with A091799.

Offset 1, canonical program `A091842.P827728373832057480`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 255 terms. -/
def A091842 (n : ℕ) : ℤ :=
  A091842.P827728373832057480.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 255 terms. -/
def A091842.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091867.P15710449933827193925

`A007318(n)*A005043(A025581(n))`
-/

namespace A091867.P15710449933827193925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A005043 (A025581 n).toNat

end

end A091867.P15710449933827193925

noncomputable section

/-- A091867: Triangle read by rows: T(n,k) = number of Dyck paths of semilength n having k peaks at odd height.

Offset 0, canonical program `A091867.P15710449933827193925`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091867 (n : ℕ) : ℤ :=
  A091867.P15710449933827193925.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091867.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091869.P5949036612487565607

`A091187(A038722(n+1))`
-/

namespace A091869.P5949036612487565607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091187 (A038722 (n + 1)).toNat

end

end A091869.P5949036612487565607

noncomputable section

/-- A091869: Triangle read by rows: T(n,k) is the number of Dyck paths of semilength n having k peaks at even height.

Offset 1, canonical program `A091869.P5949036612487565607`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091869 (n : ℕ) : ℤ :=
  A091869.P5949036612487565607.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091869.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091918.P5621193398962617937

`A007318(n)*A038207(n*A010054(n))`
-/

namespace A091918.P5621193398962617937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A038207 ((n : ℤ) * A010054 n).toNat

end

end A091918.P5621193398962617937

noncomputable section

/-- A091918: Inverse of number triangle A091917.

Offset 0, canonical program `A091918.P5621193398962617937`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091918 (n : ℕ) : ℤ :=
  A091918.P5621193398962617937.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091918.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091931.P13188532409164898325

`A000040(n+1)-2^(A035100(n+1)-1)`
-/

namespace A091931.P13188532409164898325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) : ℚ) - (2 : ℚ) ^ (A035100 (n + 1) - 1 : ℤ)

end

end A091931.P13188532409164898325

noncomputable section

/-- A091931: Change the first bit to 0 in binary notation for the n-th prime.

Offset 1, canonical program `A091931.P13188532409164898325`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A035100, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091931 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A091931.P13188532409164898325.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A035100, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091931.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A092080.P6835185993992173900

`A026820(C(col(n)+1, 2)+col(n)+1)`
-/

namespace A092080.P6835185993992173900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026820 (Nat.choose (SequenceMachineLib.triCol n + 1) 2 + (SequenceMachineLib.triCol n + 1))

end

end A092080.P6835185993992173900

noncomputable section

/-- A092080: Triangle read by rows in which row n lists the partition numbers of the first n positive integers.

Offset 1, canonical program `A092080.P6835185993992173900`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092080 (n : ℕ) : ℤ :=
  A092080.P6835185993992173900.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092080.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092176.P14535964819899791975

`A111333(n+1)-A122958(n)`
-/

namespace A092176.P14535964819899791975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 1) - A122958 n

end

end A092176.P14535964819899791975

noncomputable section

/-- A092176: a(n) = A067076(n) + A000079(n)/2 with A067076(0)=0.

Offset 0, canonical program `A092176.P14535964819899791975`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. -/
def A092176 (n : ℕ) : ℤ :=
  A092176.P14535964819899791975.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. -/
def A092176.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092205.P12591814385212264037

`A236213(A007913(1+n))`
-/

namespace A092205.P12591814385212264037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236213 (A007913 (1 + n)).toNat

end

end A092205.P12591814385212264037

noncomputable section

/-- A092205: Number of units in the imaginary quadratic field Q(sqrt(-n)).

Offset 1, canonical program `A092205.P12591814385212264037`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092205 (n : ℕ) : ℤ :=
  A092205.P12591814385212264037.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092205.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092256.P15194699874242636020

`6*A046953(n+1)-1`
-/

namespace A092256.P15194699874242636020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A046953 (n + 1) - 1

end

end A092256.P15194699874242636020

noncomputable section

/-- A092256: Nonprimes of form 6k+5.

Offset 1, canonical program `A092256.P15194699874242636020`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092256 (n : ℕ) : ℤ :=
  A092256.P15194699874242636020.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092256.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092386.P11301378830744795718

`A006530(lcm(2, A056221(1+n))/2)`
-/

namespace A092386.P11301378830744795718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.roundAway ((Int.lcm 2 (A056221 (1 + n)) : ℚ) / 2)).toNat

end

end A092386.P11301378830744795718

noncomputable section

/-- A092386: Let p(n) = n-th prime; a(n) = largest prime factor of (p(n+1)^2 - p(n)*p(n+2)).

Offset 0, canonical program `A092386.P11301378830744795718`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 983 terms. -/
def A092386 (n : ℕ) : ℤ :=
  A092386.P11301378830744795718.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 983 terms. -/
def A092386.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092494.P3388833234883546778

`A048865(n+1)+∑[∑{p}[n+1, gcd(n, #)]]`
-/

namespace A092494.P3388833234883546778
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048865 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A092494.P3388833234883546778

noncomputable section

/-- A092494: a(n) = Sum_{p prime and p<=n} ceiling(n/p).

Offset 1, canonical program `A092494.P3388833234883546778`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092494 (n : ℕ) : ℤ :=
  A092494.P3388833234883546778.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092494.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092543.P4363946767756583020

`A110654(A002024(n+1))+A010751(n)`
-/

namespace A092543.P4363946767756583020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A002024 (n + 1)).toNat + A010751 n

end

end A092543.P4363946767756583020

noncomputable section

/-- A092543: Table below read by antidiagonals alternately upwards and downwards.

Offset 1, canonical program `A092543.P4363946767756583020`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092543 (n : ℕ) : ℤ :=
  A092543.P4363946767756583020.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092543.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092570.P1782335382594658961

`p?[A092569(p?[A092569(n)])]`
-/

namespace A092570.P1782335382594658961
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092569 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092569 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A092570.P1782335382594658961

noncomputable section

/-- A092570: Primes p which become a prime q under transformation of inner bits of binary representation in A092569. In binary representation of p, transformation of inner bits, 1 <-> 0, gives binary representation of q.

Offset 1, canonical program `A092570.P1782335382594658961`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 338 terms. -/
def A092570 (n : ℕ) : ℤ :=
  A092570.P1782335382594658961.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 338 terms. -/
def A092570.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092604.P5442371581778360942

`comp[A013939(1+n)]`
-/

namespace A092604.P5442371581778360942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013939 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A092604.P5442371581778360942

noncomputable section

/-- A092604: Complement of A013939.

Offset 1, canonical program `A092604.P5442371581778360942`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092604 (n : ℕ) : ℤ :=
  (A092604.P5442371581778360942.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092604.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092621.P2624060770776569542

`A000040(eq[1, A109066(1+n)]+1)`
-/

namespace A092621.P2624060770776569542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109066 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A092621.P2624060770776569542

noncomputable section

/-- A092621: Primes with exactly one prime digit.

Offset 1, canonical program `A092621.P2624060770776569542`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2364 terms. -/
def A092621 (n : ℕ) : ℤ :=
  A092621.P2624060770776569542.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2364 terms. -/
def A092621.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092690.P2634630127419684393

`A132894(n)+A002426(n)`
-/

namespace A092690.P2634630127419684393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132894 n + A002426 n

end

end A092690.P2634630127419684393

noncomputable section

/-- A092690: Row sums of triangle A092689, which is related to the central trinomial coefficients (A002426).

Offset 0, canonical program `A092690.P2634630127419684393`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. -/
def A092690 (n : ℕ) : ℤ :=
  A092690.P2634630127419684393.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. -/
def A092690.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092695.P10644607240594613429

`n-∑[char[A080672(n+1)]]`
-/

namespace A092695.P10644607240594613429
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080672 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A092695.P10644607240594613429

noncomputable section

/-- A092695: Number of positive integers less than or equal to n which are not divisible by the primes 2,3,5,7.

Offset 0, canonical program `A092695.P10644607240594613429`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092695 (n : ℕ) : ℤ :=
  A092695.P10644607240594613429.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092695.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092738.P4329942104001365839

`p?[A001043(n+1)+1]`
-/

namespace A092738.P4329942104001365839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A092738.P4329942104001365839

noncomputable section

/-- A092738: Primes of the form prime(x)+prime(x+1)+1.

Offset 1, canonical program `A092738.P4329942104001365839`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2282 terms. -/
def A092738 (n : ℕ) : ℤ :=
  A092738.P4329942104001365839.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2282 terms. -/
def A092738.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092785.P12558785064700393744

`(-1)^n*A072547(n+2)+1`
-/

namespace A092785.P12558785064700393744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A072547 (n + 2) + 1

end

end A092785.P12558785064700393744

noncomputable section

/-- A092785: a(n) = sum(sum(binomial(j-n-1,m),m=0..n),j=0..n).

Offset 0, canonical program `A092785.P12558785064700393744`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A092785 (n : ℕ) : ℤ :=
  A092785.P12558785064700393744.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A092785.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092847.P17042167426500147946

`∑[A002036(1+n)]`
-/

namespace A092847.P17042167426500147946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002036 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A092847.P17042167426500147946

noncomputable section

/-- A092847: a(n) = Sum_{k=1..n} round(prime(k) / log(prime(k))).

Offset 1, canonical program `A092847.P17042167426500147946`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092847 (n : ℕ) : ℤ :=
  A092847.P17042167426500147946.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092847.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092984.P11196949858830115087

`char[∑{d}[A071726(n)+1, #]+n]+1`
-/

namespace A092984.P11196949858830115087
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071726 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, d + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + 1

end

end A092984.P11196949858830115087

noncomputable section

/-- A092984: a(n) = the least k >= 1 such that n! + k is squarefree.

Offset 1, canonical program `A092984.P11196949858830115087`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A092984 (n : ℕ) : ℤ :=
  (A092984.P11196949858830115087.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A092984.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093318.P13020184346943754968

`A002265(abs(A007427(n+1))-A007427(n+1))`
-/

namespace A093318.P13020184346943754968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (|A007427 (n + 1)| - A007427 (n + 1)).toNat

end

end A093318.P13020184346943754968

noncomputable section

/-- A093318: a(n) = number of positive divisors k of n where mu(k) = 1 and mu(n/k) = -1.

Offset 1, canonical program `A093318.P13020184346943754968`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093318 (n : ℕ) : ℤ :=
  A093318.P13020184346943754968.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093318.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093338.P12790822210776350752

`p?[A077648(n+1)]`
-/

namespace A093338.P12790822210776350752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077648 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A093338.P12790822210776350752

noncomputable section

/-- A093338: Scan primes, write down initial digit if it is a prime.

Offset 2, canonical program `A093338.P12790822210776350752`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A093338 (n : ℕ) : ℤ :=
  A093338.P12790822210776350752.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A093338.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093348.P9820017468597884023

`a(n-1)+A060904(n)*A062157(n)` with `a(0)=0`
-/

namespace A093348.P9820017468597884023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A060904 n * A062157 n

end

end A093348.P9820017468597884023

noncomputable section

/-- A093348: A 5-fractal "castle" starting with 0.

Offset 1, canonical program `A093348.P9820017468597884023`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093348 (n : ℕ) : ℤ :=
  A093348.P9820017468597884023.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093348.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093423.P17422038579525010043

`lcm(A068424(n+1), A141419(n+1))/A068424(n+1)`
-/

namespace A093423.P17422038579525010043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A068424 (n + 1)) (A141419 (n + 1)) : ℚ) / (A068424 (n + 1) : ℚ)

end

end A093423.P17422038579525010043

noncomputable section

/-- A093423: Consider the triangle whose first part is shown as an example in the entry A093422. If the n-th term of the triangle read by rows is a fraction then a(n) is the denominator of the fraction, otherwise a(n)=1.

Offset 1, canonical program `A093423.P17422038579525010043`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2413 terms. -/
def A093423 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A093423.P17422038579525010043.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2413 terms. -/
def A093423.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093446.P18408503001264720502

`record[∑[A111651(n+1)]/A104709(n)]`
-/

namespace A093446.P18408503001264720502
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111651 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / (A104709 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A093446.P18408503001264720502

noncomputable section

/-- A093446: Largest member of the n-th row of the triangular triangle (A093445).

Offset 1, canonical program `A093446.P18408503001264720502`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. -/
def A093446 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A093446.P18408503001264720502.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. -/
def A093446.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093523.P9923788401914151724

`∑{#}[n, (-1)^(n-#)*C(n, #)*A010054(#)]`
-/

namespace A093523.P9923788401914151724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A010054 k : ℚ)

end

end A093523.P9923788401914151724

noncomputable section

/-- A093523: Inverse binomial transform of A010054 (1 if triangular number else 0).

Offset 0, canonical program `A093523.P9923788401914151724`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. -/
def A093523 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A093523.P9923788401914151724.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. -/
def A093523.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094069.P10196989370020764207

`p?[A006450(n+1)-4]`
-/

namespace A094069.P10196989370020764207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094069.P10196989370020764207

noncomputable section

/-- A094069: Prime(p)-4 for primes p such that prime(p) - 4 is prime.

Offset 1, canonical program `A094069.P10196989370020764207`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 778 terms. -/
def A094069 (n : ℕ) : ℤ :=
  A094069.P10196989370020764207.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 778 terms. -/
def A094069.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094104.P401703695270972638

`p?[A001748(n+1)+A001223(n+1)]`
-/

namespace A094104.P401703695270972638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) + A001223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094104.P401703695270972638

noncomputable section

/-- A094104: Primes of the form 2*prime(n) + prime(n+1).

Offset 1, canonical program `A094104.P401703695270972638`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2488 terms. -/
def A094104 (n : ℕ) : ℤ :=
  A094104.P401703695270972638.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2488 terms. -/
def A094104.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094205.P2936233271097691643

`p?[A031215(n+1)-2]`
-/

namespace A094205.P2936233271097691643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094205.P2936233271097691643

noncomputable section

/-- A094205: Lower bounds of twin prime pairs of the form prime(2n+1).

Offset 0, canonical program `A094205.P2936233271097691643`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. -/
def A094205 (n : ℕ) : ℤ :=
  A094205.P2936233271097691643.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. -/
def A094205.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094338.P1442083035279906980

`Δ[A051352(A179865(1+n))]`
-/

namespace A094338.P1442083035279906980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051352 (A179865 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A094338.P1442083035279906980

noncomputable section

/-- A094338: (Sum of composites among next n numbers)-(sum of primes among next n numbers).

Offset 1, canonical program `A094338.P1442083035279906980`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. -/
def A094338 (n : ℕ) : ℤ :=
  A094338.P1442083035279906980.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. -/
def A094338.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094350.P14244143428650771041

`lt[A003231(1+n)%5, 2]`
-/

namespace A094350.P14244143428650771041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003231 (1 + n)) 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A094350.P14244143428650771041

noncomputable section

/-- A094350: Numbers k such that A094291(k) is not a square.

Offset 1, canonical program `A094350.P14244143428650771041`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 960 terms. -/
def A094350 (n : ℕ) : ℤ :=
  (A094350.P14244143428650771041.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 960 terms. -/
def A094350.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094496.P5352265176090289686

`A007318(C(row(n)+1, 2)+col(n))-A094495(C(row(n)+1, 2)+col(n))`
-/

namespace A094496.P5352265176090289686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) - A094495 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A094496.P5352265176090289686

noncomputable section

/-- A094496: Triangle read by rows: T(n,k) = binomial(n,k) - binomial(n,k) mod n^2, with T(0,0) = 1.

Offset 0, canonical program `A094496.P5352265176090289686`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A094495, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A094496 (n : ℕ) : ℤ :=
  A094496.P5352265176090289686.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A094495, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A094496.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A094517.P18314110436842178638

`p?[n*(1-A075743(2*n+3))]`
-/

namespace A094517.P18314110436842178638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (1 - A075743 (2 * n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094517.P18314110436842178638

noncomputable section

/-- A094517: Primes p such that 6p+11 is not a prime.

Offset 1, canonical program `A094517.P18314110436842178638`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A094517 (n : ℕ) : ℤ :=
  A094517.P18314110436842178638.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A094517.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094531.P797233414222346420

`A027907(2*n-col(n))`
-/

namespace A094531.P797233414222346420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (2 * n - SequenceMachineLib.triCol n)

end

end A094531.P797233414222346420

noncomputable section

/-- A094531: Array read by rows: right-hand side of triangle A027907 of trinomial coefficients.

Offset 0, canonical program `A094531.P797233414222346420`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. -/
def A094531 (n : ℕ) : ℤ :=
  A094531.P797233414222346420.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. -/
def A094531.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094537.P10446689447530711500

`A094536(n)/2`
-/

namespace A094537.P10446689447530711500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094536 n : ℚ) / 2

end

end A094537.P10446689447530711500

noncomputable section

/-- A094537: A094536/2.

Offset 0, canonical program `A094537.P10446689447530711500`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. -/
def A094537 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A094537.P10446689447530711500.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. -/
def A094537.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094565.P10986564490219607756

`record[A058071(A002262(n)+n)]`
-/

namespace A094565.P10986564490219607756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058071 (A002262 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094565.P10986564490219607756

noncomputable section

/-- A094565: Triangle read by rows: binary products of Fibonacci numbers.

Offset 1, canonical program `A094565.P10986564490219607756`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2486 terms. -/
def A094565 (n : ℕ) : ℤ :=
  A094565.P10986564490219607756.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2486 terms. -/
def A094565.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094571.P6651088130842317953

`A007598(A002262(n))+A007598(A025581(n))`
-/

namespace A094571.P6651088130842317953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 (A002262 n).toNat + A007598 (A025581 n).toNat

end

end A094571.P6651088130842317953

noncomputable section

/-- A094571: Triangle of binary sums of squares of Fibonacci numbers.

Offset 0, canonical program `A094571.P6651088130842317953`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A094571 (n : ℕ) : ℤ :=
  A094571.P6651088130842317953.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A094571.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094743.P3700161173286017778

`p?[xor(1, A008864(n+1))]`
-/

namespace A094743.P3700161173286017778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A008864 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094743.P3700161173286017778

noncomputable section

/-- A094743: Beginning with 2, increasing primes such that the sum of successive differences is also prime.

Offset 1, canonical program `A094743.P3700161173286017778`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A094743 (n : ℕ) : ℤ :=
  A094743.P3700161173286017778.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A094743.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095072.P18120118798397790743

`p?[A031444(n+1)]`
-/

namespace A095072.P18120118798397790743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031444 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A095072.P18120118798397790743

noncomputable section

/-- A095072: Primes in whose binary expansion the number of 0-bits is one more than the number of 1-bits.

Offset 1, canonical program `A095072.P18120118798397790743`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 956 terms. -/
def A095072 (n : ℕ) : ℤ :=
  A095072.P18120118798397790743.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 956 terms. -/
def A095072.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095403.P6923104078230111594

`A007953(n+1)-A095402(n+1)`
-/

namespace A095403.P6923104078230111594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1) - A095402 (n + 1)

end

end A095403.P6923104078230111594

noncomputable section

/-- A095403: Sum of digits of n minus the sum of digits of all distinct prime factors of n.

Offset 1, canonical program `A095403.P6923104078230111594`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A095402, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A095403 (n : ℕ) : ℤ :=
  A095403.P6923104078230111594.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A095402, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A095403.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A095408.P2538879780517524759

`A095407(n+1)-A055642(n+1)`
-/

namespace A095408.P2538879780517524759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095407 (n + 1) - A055642 (n + 1)

end

end A095408.P2538879780517524759

noncomputable section

/-- A095408: Total number of decimal digits in all distinct prime factors of n minus number of digits in n.

Offset 1, canonical program `A095408.P2538879780517524759`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A095407, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A095408 (n : ℕ) : ℤ :=
  A095408.P2538879780517524759.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A095407, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A095408.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A095672.P5355300457214611570

`p?[A073273(n+3)-1]`
-/

namespace A095672.P5355300457214611570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073273 (n + 3) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A095672.P5355300457214611570

noncomputable section

/-- A095672: Primes p = p_(n+1) such that p_n + p_(n+2) = 2*p_(n+1) + 4.

Offset 1, canonical program `A095672.P5355300457214611570`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 833 terms. -/
def A095672 (n : ℕ) : ℤ :=
  A095672.P5355300457214611570.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 833 terms. -/
def A095672.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095772.P9689434051256186322

`Δ[record[(n+1)*A094217(n+1)]]`
-/

namespace A095772.P9689434051256186322
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A094217 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A095772.P9689434051256186322

noncomputable section

/-- A095772: Number of times n appears in A093878.

Offset 1, canonical program `A095772.P9689434051256186322`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A095772 (n : ℕ) : ℤ :=
  A095772.P9689434051256186322.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A095772.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095775.P3833551508889081788

`A003160(eq[1, A095774(n+1)+1]+1)`
-/

namespace A095775.P3833551508889081788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095774 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003160 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A095775.P3833551508889081788

noncomputable section

/-- A095775: n/2 when 2*A003160(n) = n.

Offset 1, canonical program `A095775.P3833551508889081788`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A095775 (n : ℕ) : ℤ :=
  A095775.P3833551508889081788.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A095775.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095800.P8184852849266296313

`A002260(n+1)*A209279(n+1)`
-/

namespace A095800.P8184852849266296313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A209279 (n + 1)

end

end A095800.P8184852849266296313

noncomputable section

/-- A095800: Triangle T(n,k) = abs( k *( (2*n+1)*(-1)^(n+k)+2*k-1) /4 ) read by rows, 1<=k<=n.

Offset 1, canonical program `A095800.P8184852849266296313`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A095800 (n : ℕ) : ℤ :=
  A095800.P8184852849266296313.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A095800.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095866.P11179933391095799096

`10^(n+1)-1-A095864(n+1)`
-/

namespace A095866.P11179933391095799096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ (n + 1) : ℤ) - 1 - A095864 (n + 1)

end

end A095866.P11179933391095799096

noncomputable section

/-- A095866: Largest n-digit number - largest n-digit triangular number.

Offset 1, canonical program `A095866.P11179933391095799096`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A095864, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A095866 (n : ℕ) : ℤ :=
  A095866.P11179933391095799096.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A095864, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A095866.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A096034.P9733165752376480381

`A003462(A004736(n+1))*A074909(n)`
-/

namespace A096034.P9733165752376480381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (A004736 (n + 1)).toNat * A074909 n

end

end A096034.P9733165752376480381

noncomputable section

/-- A096034: Triangle read by rows: T(n,k) = (n+1,k)-th element of (M^3-M)/2, where M is the infinite lower Pascal's triangle matrix, 1<=k<=n.

Offset 1, canonical program `A096034.P9733165752376480381`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096034 (n : ℕ) : ℤ :=
  A096034.P9733165752376480381.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096034.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096039.P14324154058973614487

`A003463(A004736(n+1))*A074909(n)`
-/

namespace A096039.P14324154058973614487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 (A004736 (n + 1)).toNat * A074909 n

end

end A096039.P14324154058973614487

noncomputable section

/-- A096039: Triangle read by rows: T(n,k) = (n+1,k)-th element of (M^5-M)/4, where M is the infinite lower Pascal's triangle matrix, 1<=k<=n.

Offset 1, canonical program `A096039.P14324154058973614487`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8532 terms. -/
def A096039 (n : ℕ) : ℤ :=
  A096039.P14324154058973614487.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8532 terms. -/
def A096039.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096041.P7952884623463201919

`A023000(A004736(n+1))*A074909(n)`
-/

namespace A096041.P7952884623463201919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 (A004736 (n + 1)).toNat * A074909 n

end

end A096041.P7952884623463201919

noncomputable section

/-- A096041: Triangle read by rows: T(n,k) = (n+1,k)-th element of (M^7-M)/6, where M is the infinite lower Pascal's triangle matrix, 1<=k<=n.

Offset 1, canonical program `A096041.P7952884623463201919`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6338 terms. -/
def A096041 (n : ℕ) : ℤ :=
  A096041.P7952884623463201919.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6338 terms. -/
def A096041.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096042.P55449679465903240

`A023001(A004736(n+1))*A074909(n)`
-/

namespace A096042.P55449679465903240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023001 (A004736 (n + 1)).toNat * A074909 n

end

end A096042.P55449679465903240

noncomputable section

/-- A096042: Triangle read by rows: T(n,k) = (n+1,k)-th element of (M^8-M)/7, where M is the infinite lower Pascal's triangle matrix, 1<=k<=n.

Offset 1, canonical program `A096042.P55449679465903240`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5679 terms. -/
def A096042 (n : ℕ) : ℤ :=
  A096042.P55449679465903240.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5679 terms. -/
def A096042.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096111.P4945051898542242552

`A121663(ceil(n/2))`
-/

namespace A096111.P4945051898542242552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121663 ⌈(n : ℚ) / 2⌉.toNat

end

end A096111.P4945051898542242552

noncomputable section

/-- A096111: If n = 2^k - 1, then a(n) = k+1, otherwise a(n) = (A000523(n)+1)*a(A053645(n)).

Offset 0, canonical program `A096111.P4945051898542242552`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096111 (n : ℕ) : ℤ :=
  A096111.P4945051898542242552.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096111.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096169.P15892696127636071477

`eq[A141310(n), A193929(n)]`
-/

namespace A096169.P15892696127636071477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193929 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A096169.P15892696127636071477

noncomputable section

/-- A096169: Odd n such that (n^4+1)/2 is prime.

Offset 1, canonical program `A096169.P15892696127636071477`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 868 terms. -/
def A096169 (n : ℕ) : ℤ :=
  (A096169.P15892696127636071477.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 868 terms. -/
def A096169.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096218.P10209809842821438212

`p?[A000040(n+1)+2*A001043(n+1)]`
-/

namespace A096218.P10209809842821438212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2 * A001043 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A096218.P10209809842821438212

noncomputable section

/-- A096218: Primes of the form 3*prime(n) + 2*prime(n+1).

Offset 1, canonical program `A096218.P10209809842821438212`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2445 terms. -/
def A096218 (n : ℕ) : ℤ :=
  A096218.P10209809842821438212.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2445 terms. -/
def A096218.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096304.P11476468655270838725

`lt[0, A039969(n)]+1`
-/

namespace A096304.P11476468655270838725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039969 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A096304.P11476468655270838725

noncomputable section

/-- A096304: Numbers k such that 3k does not divide (6k-4)!/((3k-2)!*(3k-1)!).

Offset 1, canonical program `A096304.P11476468655270838725`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 600 terms. -/
def A096304 (n : ℕ) : ℤ :=
  (A096304.P11476468655270838725.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 600 terms. -/
def A096304.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096316.P3466102467306380675

`A036439(2+n)%10`
-/

namespace A096316.P3466102467306380675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036439 (2 + n)) 10

end

end A096316.P3466102467306380675

noncomputable section

/-- A096316: Given the number wheel 0,1,2,3,4,5,6,7,8,9 then starting with 2, the next number is a prime p number of positions from the previous number found, for p=2,3,...

Offset 0, canonical program `A096316.P3466102467306380675`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A096316 (n : ℕ) : ℤ :=
  A096316.P3466102467306380675.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A096316.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096490.P8790020191321555782

`lt[A000217(n), A067558(n+1)]+1`
-/

namespace A096490.P8790020191321555782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067558 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A096490.P8790020191321555782

noncomputable section

/-- A096490: Numbers k such that sigma_2(k) >= (3/2) * k^2, where sigma_2(k) is the sum of the squares of the divisors of k.

Offset 1, canonical program `A096490.P8790020191321555782`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 259 terms. -/
def A096490 (n : ℕ) : ℤ :=
  (A096490.P8790020191321555782.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 259 terms. -/
def A096490.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096713.P930713430449413805

`A066325(record[n-(row(n)-col(n))])`
-/

namespace A096713.P930713430449413805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066325 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A096713.P930713430449413805

noncomputable section

/-- A096713: Irregular triangle T(n,k) of nonzero coefficients of the modified Hermite polynomials (n >= 0 and 0 <= k <= floor(n/2)).

Offset 0, canonical program `A096713.P930713430449413805`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3543 terms. -/
def A096713 (n : ℕ) : ℤ :=
  A096713.P930713430449413805.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3543 terms. -/
def A096713.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096766.P12794279211445644240

`A005181(abs(1-n))-A000045(n)`
-/

namespace A096766.P12794279211445644240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005181 |1 - (n : ℤ)|.toNat - A000045 n

end

end A096766.P12794279211445644240

noncomputable section

/-- A096766: Difference between ceiling(e^(n/2 - 1)) (A005181) and the n-th Fibonacci number (A000045).

Offset 0, canonical program `A096766.P12794279211445644240`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 463 terms. -/
def A096766 (n : ℕ) : ℤ :=
  A096766.P12794279211445644240.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 463 terms. -/
def A096766.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096916.P11970356656094627604

`p?[gcd(n+1, ((n+1)/A006530(n+1))²)]`
-/

namespace A096916.P11970356656094627604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (A006530 (n + 1) : ℚ)) ^ 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A096916.P11970356656094627604

noncomputable section

/-- A096916: Lesser prime factor of n-th product of two distinct primes.

Offset 1, canonical program `A096916.P11970356656094627604`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096916 (n : ℕ) : ℤ :=
  (A096916.P11970356656094627604.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096916.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096960.P8465108645444461852

`∑{d}[n+1, A001227(#)*A059378((n+1)/#)]`
-/

namespace A096960.P8465108645444461852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001227 d * A059378 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A096960.P8465108645444461852

noncomputable section

/-- A096960: a(n) = Sum_{0<d|n, n/d odd} d^5.

Offset 1, canonical program `A096960.P8465108645444461852`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096960 (n : ℕ) : ℤ :=
  A096960.P8465108645444461852.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096960.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097188.P11448230231202733973

`A025748(n+1)`
-/

namespace A097188.P11448230231202733973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025748 (n + 1)

end

end A097188.P11448230231202733973

noncomputable section

/-- A097188: G.f. A(x) satisfies A057083(x*A(x)) = A(x) and so equals the ratio of the g.f.s of any two adjacent diagonals of triangle A097186.

Offset 0, canonical program `A097188.P11448230231202733973`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025748, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A097188 (n : ℕ) : ℤ :=
  A097188.P11448230231202733973.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025748, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A097188.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A097331.P4426990625459901142

`A208355(n-2)-a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A097331.P4426990625459901142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A208355 (n - 2) - a (n - 1)

end

end A097331.P4426990625459901142

noncomputable section

/-- A097331: Expansion of 1 + 2x/(1 + sqrt(1 - 4x^2)).

Offset 0, canonical program `A097331.P4426990625459901142`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 347 terms. -/
def A097331 (n : ℕ) : ℤ :=
  A097331.P4426990625459901142.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 347 terms. -/
def A097331.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097356.P3447950867476528985

`A026820(A179865(n+1)-A028391(n))`
-/

namespace A097356.P3447950867476528985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026820 (A179865 (n + 1) - A028391 n).toNat

end

end A097356.P3447950867476528985

noncomputable section

/-- A097356: Number of partitions of n into parts not greater than sqrt(n).

Offset 0, canonical program `A097356.P3447950867476528985`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 142 terms. -/
def A097356 (n : ℕ) : ℤ :=
  A097356.P3447950867476528985.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 142 terms. -/
def A097356.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097361.P14403592286291128386

`p?[2*A001043(n+1)-1]`
-/

namespace A097361.P14403592286291128386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001043 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097361.P14403592286291128386

noncomputable section

/-- A097361: Primes of the form 2(p+q) - 1, where p and q are consecutive primes.

Offset 1, canonical program `A097361.P14403592286291128386`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A097361 (n : ℕ) : ℤ :=
  A097361.P14403592286291128386.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A097361.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097415.P765900112222958148

`lt[8, A008952(n)]`
-/

namespace A097415.P765900112222958148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008952 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A097415.P765900112222958148

noncomputable section

/-- A097415: Values of k such that the first digit of 2^k is 9.

Offset 1, canonical program `A097415.P765900112222958148`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2288 terms. -/
def A097415 (n : ℕ) : ℤ :=
  (A097415.P765900112222958148.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2288 terms. -/
def A097415.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097703.P2355678231752813967

`eq[0, A156277(2*n+1)]`
-/

namespace A097703.P2355678231752813967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156277 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P2355678231752813967

noncomputable section

/-- A097703: Numbers j such that m = 216*j + 108 satisfies sigma(m) != 2*usigma(m).

Offset 1, canonical program `A097703.P2355678231752813967`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A097703 (n : ℕ) : ℤ :=
  (A097703.P2355678231752813967.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A097703.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097894.P17971153168502010195

`∑[A014531(1+n)]`
-/

namespace A097894.P17971153168502010195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014531 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097894.P17971153168502010195

noncomputable section

/-- A097894: Partial sums of A014531.

Offset 1, canonical program `A097894.P17971153168502010195`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. -/
def A097894 (n : ℕ) : ℤ :=
  A097894.P17971153168502010195.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. -/
def A097894.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097974.P13462057315751312311

`∑{p}[A072504(1+n), #]`
-/

namespace A097974.P13462057315751312311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072504 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A097974.P13462057315751312311

noncomputable section

/-- A097974: Sum of distinct prime divisors of n which are <= sqrt(n).

Offset 1, canonical program `A097974.P13462057315751312311`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A097974 (n : ℕ) : ℤ :=
  (A097974.P13462057315751312311.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A097974.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098002.P13783417143501541443

`∑{p}[A072504(1+n), #²]`
-/

namespace A098002.P13783417143501541443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072504 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p ^ 2

end

end A098002.P13783417143501541443

noncomputable section

/-- A098002: Sum of squares of distinct prime divisors p of n, where each p <= sqrt(n).

Offset 1, canonical program `A098002.P13783417143501541443`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098002 (n : ℕ) : ℤ :=
  (A098002.P13783417143501541443.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098002.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098014.P11442637500900151086

`p?[Δ[A006254(n+1)]]`
-/

namespace A098014.P11442637500900151086
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A098014.P11442637500900151086

noncomputable section

/-- A098014: A098013/2.

Offset 1, canonical program `A098014.P11442637500900151086`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A098014 (n : ℕ) : ℤ :=
  A098014.P11442637500900151086.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A098014.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098015.P15060828265845716309

`eq[2, A001222(A001223(n+1))]+1`
-/

namespace A098015.P15060828265845716309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001223 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A098015.P15060828265845716309

noncomputable section

/-- A098015: Indices x such that (1/2)(prime(x+1) - prime(x)) is prime.

Offset 1, canonical program `A098015.P15060828265845716309`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098015 (n : ℕ) : ℤ :=
  (A098015.P15060828265845716309.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098015.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098018.P16080189493114239269

`Δ[-A332509(A028310(n))]`
-/

namespace A098018.P16080189493114239269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A332509 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A098018.P16080189493114239269

noncomputable section

/-- A098018: a(n) = Sum_{k|n, k>=2} mu(k-1), where mu() is the Moebius function.

Offset 1, canonical program `A098018.P16080189493114239269`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098018 (n : ℕ) : ℤ :=
  A098018.P16080189493114239269.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098018.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098042.P4605575753571514886

`p?[A006450(n+1)-A001057(A073131(n+1))]`
-/

namespace A098042.P4605575753571514886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1) - A001057 (A073131 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A098042.P4605575753571514886

noncomputable section

/-- A098042: Primes of the form (prime(prime(k)) + prime(prime(k+1)))/2.

Offset 1, canonical program `A098042.P4605575753571514886`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 379 terms. -/
def A098042 (n : ℕ) : ℤ :=
  A098042.P4605575753571514886.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 379 terms. -/
def A098042.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098043.P367051223371950583

`p?[A001281(A073131(n+1))]`
-/

namespace A098043.P367051223371950583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A073131 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A098043.P367051223371950583

noncomputable section

/-- A098043: Primes of the form (prime(prime(k+1)) - prime(prime(k)))/2.

Offset 1, canonical program `A098043.P367051223371950583`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1687 terms. -/
def A098043 (n : ℕ) : ℤ :=
  A098043.P367051223371950583.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1687 terms. -/
def A098043.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098142.P9774141478526730411

`eq[1, A099910(n+2)]+2`
-/

namespace A098142.P9774141478526730411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099910 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A098142.P9774141478526730411

noncomputable section

/-- A098142: Numbers n such that (p*(q-1)+(p-1)*q)/2 is prime, where p and q are consecutive odd primes, p<q and p_n is the n-th prime.

Offset 1, canonical program `A098142.P9774141478526730411`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 360 terms. -/
def A098142 (n : ℕ) : ℤ :=
  (A098142.P9774141478526730411.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 360 terms. -/
def A098142.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098201.P3345256809965612835

`a(A082023(2*n+1))+1` with `a(0)=2`
-/

namespace A098201.P3345256809965612835
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A082023 (2 * n + 1)).toNat + 1

end

end A098201.P3345256809965612835

noncomputable section

/-- A098201: Number of distinct terms in iteration-list when cototient-function[=A051953] is iterated and the initial value is odd number.

Offset 1, canonical program `A098201.P3345256809965612835`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A098201 (n : ℕ) : ℤ :=
  (A098201.P3345256809965612835.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A098201.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098392.P2010536417266136406

`A000040(n+1)-A000523(A098388(n+1))`
-/

namespace A098392.P2010536417266136406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A000523 (A098388 (n + 1)).toNat

end

end A098392.P2010536417266136406

noncomputable section

/-- A098392: Prime(n)-Log2(Log2(prime(n))), where Log2=A000523.

Offset 1, canonical program `A098392.P2010536417266136406`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098392 (n : ℕ) : ℤ :=
  A098392.P2010536417266136406.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098392.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098505.P5754595311087351672

`A007318(n)/gcd(A007318(n), A168256(n))`
-/

namespace A098505.P5754595311087351672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) / (Int.gcd (A007318 n) (A168256 n) : ℚ)

end

end A098505.P5754595311087351672

noncomputable section

/-- A098505: Numerators in inverse of a Catalan scaled binomial matrix.

Offset 0, canonical program `A098505.P5754595311087351672`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098505 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A098505.P5754595311087351672.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098505.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098617.P7179912907923077978

`A126869(n)+2*A100097(n)`
-/

namespace A098617.P7179912907923077978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n + 2 * A100097 n

end

end A098617.P7179912907923077978

noncomputable section

/-- A098617: G.f. A(x) satisfies: A(x*G(x)) = G(x), where G(x) is the g.f. for A098616(n) = Pell(n+1)*Catalan(n).

Offset 0, canonical program `A098617.P7179912907923077978`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 222 terms. -/
def A098617 (n : ℕ) : ℤ :=
  A098617.P7179912907923077978.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 222 terms. -/
def A098617.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098649.P8053554610354284248

`p?[2*A001043(n+1)+1]`
-/

namespace A098649.P8053554610354284248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001043 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A098649.P8053554610354284248

noncomputable section

/-- A098649: Primes of the form 2(p+q) + 1, where p and q are consecutive primes.

Offset 1, canonical program `A098649.P8053554610354284248`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A098649 (n : ℕ) : ℤ :=
  A098649.P8053554610354284248.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A098649.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098737.P17122941559797591169

`A075362(n+1)/2*A108872(n+1)`
-/

namespace A098737.P17122941559797591169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075362 (n + 1) : ℚ) / 2 * (A108872 (n + 1) : ℚ)

end

end A098737.P17122941559797591169

noncomputable section

/-- A098737: Triangle read by rows: number of triangles formed by lines from two vertices of a triangle to the opposite side that segment the opposite sides into m and n segments. Since f(m,n) = f(n,m), it suffices to give the results in a triangular table.

Offset 1, canonical program `A098737.P17122941559797591169`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098737 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A098737.P17122941559797591169.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098737.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098761.P3457865346520638397

`p?[A096379(n+1)]`
-/

namespace A098761.P3457865346520638397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096379 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A098761.P3457865346520638397

noncomputable section

/-- A098761: Primes of the form prime(n) + prime(n+1) - prime(n+2) with multiplicity, ordered by increasing n.

Offset 1, canonical program `A098761.P3457865346520638397`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1882 terms. -/
def A098761 (n : ℕ) : ℤ :=
  A098761.P3457865346520638397.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1882 terms. -/
def A098761.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098827.P13582355249411680889

`record[-(A055615(n+1)*A055615(n+2))]`
-/

namespace A098827.P13582355249411680889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A055615 (n + 1) * A055615 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A098827.P13582355249411680889

noncomputable section

/-- A098827: Squarefree oblong (pronic) numbers having an odd number of prime factors.

Offset 1, canonical program `A098827.P13582355249411680889`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3216 terms. -/
def A098827 (n : ℕ) : ℤ :=
  A098827.P13582355249411680889.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3216 terms. -/
def A098827.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098833.P11614478305007327553

`eq[0, A066628(A001414(n+1))]+1`
-/

namespace A098833.P11614478305007327553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066628 (A001414 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A098833.P11614478305007327553

noncomputable section

/-- A098833: Numbers n such that the sum of primes dividing n (with repetition) is a Fibonacci number.

Offset 1, canonical program `A098833.P11614478305007327553`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 220 terms. -/
def A098833 (n : ℕ) : ℤ :=
  (A098833.P11614478305007327553.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 220 terms. -/
def A098833.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098952.P494826860385429382

`eq[n, lcm(n, A055642(n))]`
-/

namespace A098952.P494826860385429382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A055642 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A098952.P494826860385429382

noncomputable section

/-- A098952: Integers divisible by their number of digits.

Offset 1, canonical program `A098952.P494826860385429382`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2606 terms. -/
def A098952 (n : ℕ) : ℤ :=
  (A098952.P494826860385429382.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2606 terms. -/
def A098952.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098991.P5792837169112827656

`eq[0, A098035(n+1)]+1`
-/

namespace A098991.P5792837169112827656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098035 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A098991.P5792837169112827656

noncomputable section

/-- A098991: Numbers n where A098035(n)=0.

Offset 1, canonical program `A098991.P5792837169112827656`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1867 terms. -/
def A098991 (n : ℕ) : ℤ :=
  (A098991.P5792837169112827656.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1867 terms. -/
def A098991.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098999.P17959862734840284500

`∑[A030078(1+n)]`
-/

namespace A098999.P17959862734840284500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030078 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A098999.P17959862734840284500

noncomputable section

/-- A098999: Sum of cubes of the first n primes.

Offset 1, canonical program `A098999.P17959862734840284500`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098999 (n : ℕ) : ℤ :=
  A098999.P17959862734840284500.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098999.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099026.P7282398254408915574

`A003986(n)-A002262(n)`
-/

namespace A099026.P7282398254408915574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003986 n - A002262 n

end

end A099026.P7282398254408915574

noncomputable section

/-- A099026: Array x AND NOT y, read by rising antidiagonals.

Offset 0, canonical program `A099026.P7282398254408915574`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A099026 (n : ℕ) : ℤ :=
  A099026.P7282398254408915574.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A099026.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099252.P12031571717558512345

`A005043(Δ[n²])`
-/

namespace A099252.P12031571717558512345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005043 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A099252.P12031571717558512345

noncomputable section

/-- A099252: Bisection of A005043.

Offset 0, canonical program `A099252.P12031571717558512345`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A099252 (n : ℕ) : ℤ :=
  A099252.P12031571717558512345.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A099252.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099324.P10384757998136511703

`A168491(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A099324.P10384757998136511703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A168491 (n - 1) - a (n - 1)

end

end A099324.P10384757998136511703

noncomputable section

/-- A099324: Expansion of (1 + sqrt(1 + 4x))/(2(1 + x)).

Offset 0, canonical program `A099324.P10384757998136511703`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A099324 (n : ℕ) : ℤ :=
  A099324.P10384757998136511703.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A099324.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099477.P13035816439201915022

`lt[A099475(1+n), 1]+1`
-/

namespace A099477.P13035816439201915022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099475 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A099477.P13035816439201915022

noncomputable section

/-- A099477: Numbers having no divisors d such that also d+2 is a divisor.

Offset 1, canonical program `A099477.P13035816439201915022`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4781 terms. -/
def A099477 (n : ℕ) : ℤ :=
  (A099477.P13035816439201915022.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4781 terms. -/
def A099477.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099615.P5109352358618095330

`A075363(comp[∑[n]]+1)`
-/

namespace A099615.P5109352358618095330
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075363 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A099615.P5109352358618095330

noncomputable section

/-- A099615: Triangle read by rows, 2<=k<=n: T(n,k) = denominator of (1+1/n)^k-(1+k/n) and of (1-1/n)^k-(1-k/n).

Offset 1, canonical program `A099615.P5109352358618095330`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1595 terms. -/
def A099615 (n : ℕ) : ℤ :=
  A099615.P5109352358618095330.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1595 terms. -/
def A099615.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099637.P7631160485541919359

`lt[A099636(n+1), A099635(n+1)]+1`
-/

namespace A099637.P7631160485541919359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099635 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A099637.P7631160485541919359

noncomputable section

/-- A099637: Numbers such that gcd(Sum,n) = A099635 and gcd(Sum,Product) = A099636 are not identical. Sum and Product here are the sum and product of all distinct prime factors of n.

Offset 1, canonical program `A099637.P7631160485541919359`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 723 terms. -/
def A099637 (n : ℕ) : ℤ :=
  (A099637.P7631160485541919359.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 723 terms. -/
def A099637.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099751.P5958073501571747320

`abs(A256232(1+n))`
-/

namespace A099751.P5958073501571747320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A256232 (1 + n)|

end

end A099751.P5958073501571747320

noncomputable section

/-- A099751: Number of ways to write n as differences of (-4)-gonal numbers. If pe(n):=1/2*n*((e-2)*n+(4-e)) is the n-th e-gonal number, then a(n) = |{(m,k) of Z X Z; pe(-1)(m+k)-pe(m-1)=n}| for e=-4.

Offset 1, canonical program `A099751.P5958073501571747320`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A099751 (n : ℕ) : ℤ :=
  A099751.P5958073501571747320.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A099751.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099850.P9005446623443452744

`∑[A004648(1+n)]`
-/

namespace A099850.P9005446623443452744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004648 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A099850.P9005446623443452744

noncomputable section

/-- A099850: Partial sums of A004648.

Offset 1, canonical program `A099850.P9005446623443452744`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A099850 (n : ℕ) : ℤ :=
  A099850.P9005446623443452744.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A099850.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100098.P15120307028825142980

`A126869(n)+A100099(n)`
-/

namespace A100098.P15120307028825142980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n + A100099 n

end

end A100098.P15120307028825142980

noncomputable section

/-- A100098: An inverse Chebyshev transform of (1-x)/(1-2x).

Offset 0, canonical program `A100098.P15120307028825142980`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 253 terms. -/
def A100098 (n : ℕ) : ℤ :=
  A100098.P15120307028825142980.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 253 terms. -/
def A100098.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100238.P12257532579322367336

`char[1-n²]-A025227(n)*A033999(n)`
-/

namespace A100238.P12257532579322367336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n ^ 2 : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A025227 n * A033999 n

end

end A100238.P12257532579322367336

noncomputable section

/-- A100238: G.f. A(x) satisfies: 2^n + 1 = Sum_{k=0..n} [x^k] A(x)^n for n>=1.

Offset 0, canonical program `A100238.P12257532579322367336`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. -/
def A100238 (n : ℕ) : ℤ :=
  A100238.P12257532579322367336.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. -/
def A100238.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100282.P11700922516647250805

`A100280(A100280(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A100282.P11700922516647250805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100280 (A100280 n).toNat

end

end A100282.P11700922516647250805

noncomputable section

/-- A100282: a(n) = A100280(A100280(n)).

Offset 0, canonical program `A100282.P11700922516647250805`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A100280, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A100282 (n : ℕ) : ℤ :=
  A100282.P11700922516647250805.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A100280, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A100282.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A100318.P17095725171134732642

`A071538(a(n-1))+n+3` with `a(0)=3`
-/

namespace A100318.P17095725171134732642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A071538 (a (n - 1)).toNat + (n + 3 : ℤ)

end

end A100318.P17095725171134732642

noncomputable section

/-- A100318: Numbers n such that at least one of n-1 and n+1 is composite.

Offset 1, canonical program `A100318.P17095725171134732642`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100318 (n : ℕ) : ℤ :=
  A100318.P17095725171134732642.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100318.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100470.P5715799717501174216

`a(n-A055642(a(n-1)))+1` with `a(0)=0`
-/

namespace A100470.P5715799717501174216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a ((n : ℤ) - A055642 (a (n - 1))).toNat + 1

end

end A100470.P5715799717501174216

noncomputable section

/-- A100470: n appears A055642(n) times (appearances equal number of decimal digits).

Offset 0, canonical program `A100470.P5715799717501174216`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100470 (n : ℕ) : ℤ :=
  (A100470.P5715799717501174216.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100470.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100612.P4523410804941101029

`A049782(eq[1, ∏{e}[n, #+1]-1])`
-/

namespace A100612.P4523410804941101029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049782 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A100612.P4523410804941101029

noncomputable section

/-- A100612: a(n) = (0! + 1! + ... + (p-1)!) mod p, where p = prime(n).

Offset 1, canonical program `A100612.P4523410804941101029`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. -/
def A100612 (n : ℕ) : ℤ :=
  A100612.P4523410804941101029.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. -/
def A100612.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100637.P13819822131188342482

`A075743(n)+a(n-1)` with `a(0)=2`
-/

namespace A100637.P13819822131188342482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A075743 n + a (n - 1)

end

end A100637.P13819822131188342482

noncomputable section

/-- A100637: Trisection of A000720.

Offset 0, canonical program `A100637.P13819822131188342482`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100637 (n : ℕ) : ℤ :=
  A100637.P13819822131188342482.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100637.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100661.P7812073447938409122

`A080468(2+n)+1`
-/

namespace A100661.P7812073447938409122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080468 (2 + n) + 1

end

end A100661.P7812073447938409122

noncomputable section

/-- A100661: Quet transform of A006519 (see A101387 for definition). Also, least k such that n+k has at most k ones in its binary representation.

Offset 1, canonical program `A100661.P7812073447938409122`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100661 (n : ℕ) : ℤ :=
  A100661.P7812073447938409122.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100661.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100737.P7532990618770377108

`a(A004526(n))*A001317(n)` with `a(0)=1`
-/

namespace A100737.P7532990618770377108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (A004526 n).toNat * A001317 n

end

end A100737.P7532990618770377108

noncomputable section

/-- A100737: Inverse modulo 2 binomial transform of 4^n.

Offset 0, canonical program `A100737.P7532990618770377108`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A100737 (n : ℕ) : ℤ :=
  A100737.P7532990618770377108.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A100737.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100746.P5629646402280203876

`a(A004526(n))*A001317(A004526(n))` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A100746.P5629646402280203876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 1] fun n a =>
  a (A004526 n).toNat * A001317 (A004526 n).toNat

end

end A100746.P5629646402280203876

noncomputable section

/-- A100746: Inverse modulo 2 binomial transform of Jacobsthal numbers J(n).

Offset 0, canonical program `A100746.P5629646402280203876`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A100746 (n : ℕ) : ℤ :=
  A100746.P5629646402280203876.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A100746.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100791.P13433836889308004350

`Δ[A000217(A212013(n+1)-A004736(n+1))]`
-/

namespace A100791.P13433836889308004350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A212013 (n + 1) - A004736 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100791.P13433836889308004350

noncomputable section

/-- A100791: Group the natural numbers so that the n-th group contains n(n+1)/2 = T(n) terms: (1), (2,3,4), (5,6,7,8,9,10), (11,12,13,14,15,16,17,18,19,20),(21,22,23,24,25,26,27,28,29,30,31,32,33,34,35),... The n-th row of the following triangle is formed from the sum of first n terms, next n-1 terms,next n-2 terms ... of the n-th group; e.g. third row is (5+6+7), (8+9), (10) or 18,17,10. Sequence contains the triangle read by rows.

Offset 1, canonical program `A100791.P13433836889308004350`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1555 terms. -/
def A100791 (n : ℕ) : ℤ :=
  A100791.P13433836889308004350.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1555 terms. -/
def A100791.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100808.P5626742646817709604

`Δ[eq[1, A156728(n-a(n-1)+1)]]` with `a(0)=1`
-/

namespace A100808.P5626742646817709604
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f3 =>
  A156728 ((n : ℤ) - f3 (n - 1) + 1).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A100808.P5626742646817709604

noncomputable section

/-- A100808: Quet transform (see A101387 for definition) of Kolakoski sequence A000002.

Offset 1, canonical program `A100808.P5626742646817709604`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. -/
def A100808 (n : ℕ) : ℤ :=
  A100808.P5626742646817709604.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. -/
def A100808.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100820.P7630605589815054898

`floor(A046933(1+n)/2)`
-/

namespace A100820.P7630605589815054898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A046933 (1 + n) : ℚ) / 2⌋

end

end A100820.P7630605589815054898

noncomputable section

/-- A100820: Number of odd numbers between prime(n) and prime(n+1).

Offset 1, canonical program `A100820.P7630605589815054898`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100820 (n : ℕ) : ℤ :=
  A100820.P7630605589815054898.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100820.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100846.P7539906209974408570

`1+10^(2*A055642(n)+1)+n*(10+10^(1+A055642(n)))`
-/

namespace A100846.P7539906209974408570
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (10 : ℚ) ^ (2 * A055642 n + 1 : ℤ) + (n : ℚ) * (10 + (10 : ℚ) ^ (1 + A055642 n : ℤ))

end

end A100846.P7539906209974408570

noncomputable section

/-- A100846: Concatenate (1,n,n,1).

Offset 0, canonical program `A100846.P7539906209974408570`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100846 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A100846.P7539906209974408570.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100846.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100923.P17128876040247013713

`Δ[A071538(3*(2*n+1))]`
-/

namespace A100923.P17128876040247013713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071538 (3 * (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100923.P17128876040247013713

noncomputable section

/-- A100923: a(n) = 1 iff 6*n+1 and 6*n-1 are both prime numbers (0 otherwise).

Offset 1, canonical program `A100923.P17128876040247013713`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100923 (n : ℕ) : ℤ :=
  A100923.P17128876040247013713.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100923.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100990.P4659070907444853652

`A170786(n)%100`
-/

namespace A100990.P4659070907444853652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A170786 n) 100

end

end A100990.P4659070907444853652

noncomputable section

/-- A100990: a(n) = n^21 mod 100.

Offset 0, canonical program `A100990.P4659070907444853652`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100990 (n : ℕ) : ℤ :=
  A100990.P4659070907444853652.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100990.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101038.P1344624487250661860

`A065168(A004736(n+1))-A065164(A004736(n+1))`
-/

namespace A101038.P1344624487250661860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065168 (A004736 (n + 1)).toNat - A065164 (A004736 (n + 1)).toNat

end

end A101038.P1344624487250661860

noncomputable section

/-- A101038: Inverse to sequence matrix for odd numbers.

Offset 0, canonical program `A101038.P1344624487250661860`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101038 (n : ℕ) : ℤ :=
  A101038.P1344624487250661860.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101038.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101080.P10162260254502051975

`A000120(A003987(n))`
-/

namespace A101080.P10162260254502051975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A003987 n).toNat

end

end A101080.P10162260254502051975

noncomputable section

/-- A101080: Table of Hamming distances between binary vectors representing i and j, for i >= 0, j >= 0, read by antidiagonals.

Offset 0, canonical program `A101080.P10162260254502051975`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101080 (n : ℕ) : ℤ :=
  A101080.P10162260254502051975.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101080.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101306.P16946006981524181189

`∑[A007652(1+n)]`
-/

namespace A101306.P16946006981524181189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007652 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P16946006981524181189

noncomputable section

/-- A101306: a(n) = Sum_{i=1..n} {last digit of prime(i)}.

Offset 1, canonical program `A101306.P16946006981524181189`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101306 (n : ℕ) : ℤ :=
  A101306.P16946006981524181189.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101306.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101337.P15264390236450479127

`∑{digits}[1+n, #^A055642(n)]`
-/

namespace A101337.P15264390236450479127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => (x : ℚ) ^ (A055642 n : ℤ)).sum

end

end A101337.P15264390236450479127

noncomputable section

/-- A101337: Sum of (each digit of n raised to the power (number of digits in n)).

Offset 1, canonical program `A101337.P15264390236450479127`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101337 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A101337.P15264390236450479127.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101337.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101369.P7115576714777993508

`A086377(floor(n/2)+1)+A001057(n)`
-/

namespace A101369.P7115576714777993508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086377 (⌊(n : ℚ) / 2⌋ + 1).toNat + A001057 n

end

end A101369.P7115576714777993508

noncomputable section

/-- A101369: a(2n-1) = the smallest positive integer not occurring earlier in the sequence. a(2n) = the a(2n-1)th smallest positive integer among those not occurring earlier in the sequence.

Offset 1, canonical program `A101369.P7115576714777993508`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101369 (n : ℕ) : ℤ :=
  A101369.P7115576714777993508.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101369.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101449.P8418376230797074727

`2^col(n)*C(row(n), col(n))*A030981(row(n)+1-col(n))`
-/

namespace A101449.P8418376230797074727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A030981 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A101449.P8418376230797074727

noncomputable section

/-- A101449: Triangle read by rows: T(n,k) is number of noncrossing trees with n edges and having k nonroot nodes of degree 1.

Offset 1, canonical program `A101449.P8418376230797074727`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030981, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A101449 (n : ℕ) : ℤ :=
  A101449.P8418376230797074727.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030981, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A101449.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A101550.P12953146134593468356

`lt[4*(n+2), A006530(n+1)²]+1`
-/

namespace A101550.P12953146134593468356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A101550.P12953146134593468356

noncomputable section

/-- A101550: Lopsided (or biased) numbers: numbers n such that the largest prime factor of n is > 2*sqrt(n).

Offset 1, canonical program `A101550.P12953146134593468356`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101550 (n : ℕ) : ℤ :=
  (A101550.P12953146134593468356.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101550.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101596.P1056686908292103334

`2^n*A002057(n)`
-/

namespace A101596.P1056686908292103334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A002057 n

end

end A101596.P1056686908292103334

noncomputable section

/-- A101596: Expansion of g.f. c(2*x)^4, where c(x) is the g.f. of A000108.

Offset 0, canonical program `A101596.P1056686908292103334`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A101596 (n : ℕ) : ℤ :=
  A101596.P1056686908292103334.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A101596.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101638.P11906782754422928034

`∑{d}[n+1, A101637(#)]`
-/

namespace A101638.P11906782754422928034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A101637 d

end

end A101638.P11906782754422928034

noncomputable section

/-- A101638: Number of distinct 4-almost primes A014613 which are factors of n.

Offset 1, canonical program `A101638.P11906782754422928034`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101638 (n : ℕ) : ℤ :=
  A101638.P11906782754422928034.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101638.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101656.P2452111853965697328

`a(n-1)*a(A071412(n+1)%2)` with `a(0)=1, a(1)=2`
-/

namespace A101656.P2452111853965697328
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) * a (Int.tmod (A071412 (n + 1)) 2).toNat

end

end A101656.P2452111853965697328

noncomputable section

/-- A101656: a(n)=Product{k=0..n, 1+0^A101650(k)}/2.

Offset 0, canonical program `A101656.P2452111853965697328`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 896 terms. -/
def A101656 (n : ℕ) : ℤ :=
  (A101656.P2452111853965697328.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 896 terms. -/
def A101656.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101657.P2248602799950987862

`∏[A000040(a(A101650(n)))]` with `a(0)=1`
-/

namespace A101657.P2248602799950987862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A000040 (f1 (A101650 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A101657.P2248602799950987862

noncomputable section

/-- A101657: a(n)=Product{k=0..n, 1+2^A101650(k)}/2.

Offset 0, canonical program `A101657.P2248602799950987862`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A101657 (n : ℕ) : ℤ :=
  A101657.P2248602799950987862.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A101657.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101658.P12420169299485616279

`∏[A000123(a(A101650(n)))]` with `a(0)=1`
-/

namespace A101658.P12420169299485616279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A000123 (f1 (A101650 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A101658.P12420169299485616279

noncomputable section

/-- A101658: a(n)=Product{k=0..n, 1+3^A101650(k)}/2.

Offset 0, canonical program `A101658.P12420169299485616279`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A101658 (n : ℕ) : ℤ :=
  A101658.P12420169299485616279.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A101658.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101666.P9242844238172747154

`A101661(A006257(n))`
-/

namespace A101666.P9242844238172747154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101661 (A006257 n).toNat

end

end A101666.P9242844238172747154

noncomputable section

/-- A101666: Fixed point of morphism 0 -> 01, 1 -> 12, 2 -> 10, starting with 0.

Offset 0, canonical program `A101666.P9242844238172747154`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101666 (n : ℕ) : ℤ :=
  A101666.P9242844238172747154.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101666.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101681.P7450056971872264129

`lt[A056617(n), n]`
-/

namespace A101681.P7450056971872264129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056617 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A101681.P7450056971872264129

noncomputable section

/-- A101681: Numbers k such that gcd(C(2k,k), 2k+1) > 1.

Offset 1, canonical program `A101681.P7450056971872264129`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6666 terms. -/
def A101681 (n : ℕ) : ℤ :=
  (A101681.P7450056971872264129.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6666 terms. -/
def A101681.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102022.P5708708046769488506

`Δ[A109652(1+n)]`
-/

namespace A102022.P5708708046769488506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109652 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A102022.P5708708046769488506

noncomputable section

/-- A102022: First differences of A109652.

Offset 1, canonical program `A102022.P5708708046769488506`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A102022 (n : ℕ) : ℤ :=
  A102022.P5708708046769488506.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A102022.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102298.P5118764005913408075

`∑{e}[A068780(1+n)+1, #]`
-/

namespace A102298.P5118764005913408075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068780 (1 + n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A102298.P5118764005913408075

noncomputable section

/-- A102298: Number of prime divisors with multiplicity of n+1 where n and n+1 are composite or twin composite numbers.

Offset 1, canonical program `A102298.P5118764005913408075`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A102298 (n : ℕ) : ℤ :=
  (A102298.P5118764005913408075.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A102298.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102299.P7255372198739106516

`∑{e}[A068780(1+n), #]`
-/

namespace A102299.P7255372198739106516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068780 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A102299.P7255372198739106516

noncomputable section

/-- A102299: Number of prime divisors with multiplicity of n where n and n+1 are composite or twin composite numbers.

Offset 1, canonical program `A102299.P7255372198739106516`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A102299 (n : ℕ) : ℤ :=
  (A102299.P7255372198739106516.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A102299.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102318.P7695360913830832486

`(A005043(n)+∑[A002212(n)])/2`
-/

namespace A102318.P7695360913830832486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A005043 n + ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A102318.P7695360913830832486

noncomputable section

/-- A102318: A mean binomial transform of the Catalan numbers.

Offset 0, canonical program `A102318.P7695360913830832486`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 148 terms. -/
def A102318 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A102318.P7695360913830832486.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 148 terms. -/
def A102318.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102338.P16079120537261959385

`A024913(1+n)-1`
-/

namespace A102338.P16079120537261959385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024913 (1 + n) - 1

end

end A102338.P16079120537261959385

noncomputable section

/-- A102338: Numbers k such that 10k+3 is prime.

Offset 1, canonical program `A102338.P16079120537261959385`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A102338 (n : ℕ) : ℤ :=
  A102338.P16079120537261959385.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A102338.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102493.P17760226261126790933

`A001281(A056143(n)+n)`
-/

namespace A102493.P17760226261126790933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A056143 n + (n : ℤ)).toNat

end

end A102493.P17760226261126790933

noncomputable section

/-- A102493: Numbers in base-60 representation that can be written with decimal digits.

Offset 1, canonical program `A102493.P17760226261126790933`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A102493 (n : ℕ) : ℤ :=
  A102493.P17760226261126790933.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A102493.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102546.P17437580635271678725

`floor(A062800(1+n)/10)`
-/

namespace A102546.P17437580635271678725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A062800 (1 + n) : ℚ) / 10⌋

end

end A102546.P17437580635271678725

noncomputable section

/-- A102546: Numbers t such that t1 is prime and t is a multiple of 10.

Offset 1, canonical program `A102546.P17437580635271678725`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A102546 (n : ℕ) : ℤ :=
  A102546.P17437580635271678725.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A102546.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102593.P10801818663038716517

`A110616(n)-A110616(n+1)%A092276(n+1)`
-/

namespace A102593.P10801818663038716517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110616 n - Int.tmod (A110616 (n + 1)) (A092276 (n + 1))

end

end A102593.P10801818663038716517

noncomputable section

/-- A102593: Triangle read by rows: T(n,k) is the number of noncrossing trees with n edges in which the maximum number of contiguous border edges starting from the root in counterclockwise direction is equal to k.

Offset 0, canonical program `A102593.P10801818663038716517`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. -/
def A102593 (n : ℕ) : ℤ :=
  A102593.P10801818663038716517.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. -/
def A102593.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102615.P10388190395145087000

`A141468(A141468(n+2)+1)`
-/

namespace A102615.P10388190395145087000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (A141468 (n + 2) + 1).toNat

end

end A102615.P10388190395145087000

noncomputable section

/-- A102615: Nonprime numbers of order 2.

Offset 1, canonical program `A102615.P10388190395145087000`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A102615 (n : ℕ) : ℤ :=
  A102615.P10388190395145087000.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A102615.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102624.P12330737729857547922

`eq[10*10*n+23, A006530(10*10*n+23)]`
-/

namespace A102624.P12330737729857547922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (10 * n) + 23

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (10 * (10 * n) + 23)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A102624.P12330737729857547922

noncomputable section

/-- A102624: Numbers k such that the number k23 is prime.

Offset 1, canonical program `A102624.P12330737729857547922`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. -/
def A102624 (n : ℕ) : ℤ :=
  (A102624.P12330737729857547922.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. -/
def A102624.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102724.P3108573229262639011

`∑[A001043(1+n)]`
-/

namespace A102724.P3108573229262639011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A102724.P3108573229262639011

noncomputable section

/-- A102724: Sum of the first n pairs of consecutive primes (for example, a(3) = (2+3) + (3+5) + (5+7) = 25).

Offset 1, canonical program `A102724.P3108573229262639011`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A102724 (n : ℕ) : ℤ :=
  A102724.P3108573229262639011.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A102724.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102733.P8423406068844763618

`eq[2*(n+50)+1, A006530(2*(n+50)+1)]`
-/

namespace A102733.P8423406068844763618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 50) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * (n + 50) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A102733.P8423406068844763618

noncomputable section

/-- A102733: Numbers n such that 2*n + 101 is prime.

Offset 1, canonical program `A102733.P8423406068844763618`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9567 terms. -/
def A102733 (n : ℕ) : ℤ :=
  (A102733.P8423406068844763618.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9567 terms. -/
def A102733.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103114.P15093904350537325420

`abs(A000045(A113655(n+1))-A102905(n))`
-/

namespace A103114.P15093904350537325420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000045 (A113655 (n + 1)).toNat - A102905 n|

end

end A103114.P15093904350537325420

noncomputable section

/-- A103114: a(n) = abs( f(Fibonacci(n)) - Fibonacci(f(n)) ), where f(n) = n-2 if (n mod 3) = 0, f(n) = n+2 if (n mod 3) = 1, otherwise f(n) = n.

Offset 1, canonical program `A103114.P15093904350537325420`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 480 terms. -/
def A103114 (n : ℕ) : ℤ :=
  A103114.P15093904350537325420.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 480 terms. -/
def A103114.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103136.P17148923877267266007

`A033878(A061579(n))*A097807(n)`
-/

namespace A103136.P17148923877267266007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033878 (A061579 n).toNat * A097807 n

end

end A103136.P17148923877267266007

noncomputable section

/-- A103136: Inverse of the Delannoy triangle.

Offset 0, canonical program `A103136.P17148923877267266007`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9181 terms. -/
def A103136 (n : ℕ) : ℤ :=
  A103136.P17148923877267266007.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9181 terms. -/
def A103136.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103190.P4046247394355433449

`eq[10*10*n+29, A006530(10*10*n+29)]`
-/

namespace A103190.P4046247394355433449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (10 * n) + 29

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (10 * (10 * n) + 29)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A103190.P4046247394355433449

noncomputable section

/-- A103190: Numbers k such that k29 is prime.

Offset 1, canonical program `A103190.P4046247394355433449`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. -/
def A103190 (n : ℕ) : ℤ :=
  (A103190.P4046247394355433449.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. -/
def A103190.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103416.P11972475855525546389

`A103355(n+1)-1`
-/

namespace A103416.P11972475855525546389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103355 (n + 1) - 1

end

end A103416.P11972475855525546389

noncomputable section

/-- A103416: a(n) = n - ceiling(sqrt(prime(n))).

Offset 0, canonical program `A103416.P11972475855525546389`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A103416 (n : ℕ) : ℤ :=
  A103416.P11972475855525546389.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A103416.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103440.P7885621993487044640

`∑{d}[1+n, #*A162397(#)]`
-/

namespace A103440.P7885621993487044640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A162397 d

end

end A103440.P7885621993487044640

noncomputable section

/-- A103440: a(n) = Sum[d|n, d==1 (mod 3), d^2] - Sum[d|n, d==2 (mod 3), d^2].

Offset 1, canonical program `A103440.P7885621993487044640`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A103440 (n : ℕ) : ℤ :=
  A103440.P7885621993487044640.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A103440.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103449.P15821363235425661569

`eq[0, A103448(n)]`
-/

namespace A103449.P15821363235425661569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103448 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A103449.P15821363235425661569

noncomputable section

/-- A103449: Values of k such that Sum_{m=0..k} Moebius(binomial(k,m)) = 0.

Offset 1, canonical program `A103449.P15821363235425661569`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A103449 (n : ℕ) : ℤ :=
  (A103449.P15821363235425661569.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A103449.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103450.P15759975905584063005

`A007318(n)+A025581(n)*A097805(n)`
-/

namespace A103450.P15759975905584063005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + A025581 n * A097805 n

end

end A103450.P15759975905584063005

noncomputable section

/-- A103450: A figurate number triangle read by rows.

Offset 0, canonical program `A103450.P15759975905584063005`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. -/
def A103450 (n : ℕ) : ℤ :=
  A103450.P15759975905584063005.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. -/
def A103450.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103588.P7339551686273575280

`1-A103582(n)`
-/

namespace A103588.P7339551686273575280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A103582 n

end

end A103588.P7339551686273575280

noncomputable section

/-- A103588: 1's complement of A103582.

Offset 0, canonical program `A103588.P7339551686273575280`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A103588 (n : ℕ) : ℤ :=
  A103588.P7339551686273575280.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A103588.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103589.P9320291138281548847

`1-A103583(n)`
-/

namespace A103589.P9320291138281548847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A103583 n

end

end A103589.P9320291138281548847

noncomputable section

/-- A103589: 1's complement of A103583.

Offset 0, canonical program `A103589.P9320291138281548847`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A103589 (n : ℕ) : ℤ :=
  A103589.P9320291138281548847.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A103589.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103636.P3747029318413453185

`∑{d}[n+1, (#-A091684(#))²]`
-/

namespace A103636.P3747029318413453185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) - A091684 d) ^ 2

end

end A103636.P3747029318413453185

noncomputable section

/-- A103636: a(n) = Sum_{d|n, d==0 mod 3} d^2.

Offset 1, canonical program `A103636.P3747029318413453185`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A103636 (n : ℕ) : ℤ :=
  A103636.P3747029318413453185.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A103636.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103745.P6321366916771548531

`A103528(n+1)+2^n`
-/

namespace A103745.P6321366916771548531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103528 (n + 1) + (2 ^ n : ℤ)

end

end A103745.P6321366916771548531

noncomputable section

/-- A103745: a(n) = (A102371(n) + n)/2.

Offset 1, canonical program `A103745.P6321366916771548531`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A103528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A103745 (n : ℕ) : ℤ :=
  A103745.P6321366916771548531.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A103528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A103745.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A103803.P168175832880173124

`record[A006530(A049481(n+1)+15)]`
-/

namespace A103803.P168175832880173124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A049481 (n + 1) + 15).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103803.P168175832880173124

noncomputable section

/-- A103803: Primes p such that both 2p - 15 and 2p + 15 are primes.

Offset 1, canonical program `A103803.P168175832880173124`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 605 terms. -/
def A103803 (n : ℕ) : ℤ :=
  A103803.P168175832880173124.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 605 terms. -/
def A103803.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103872.P8304879027521000891

`2*A005043(1+n)`
-/

namespace A103872.P8304879027521000891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005043 (1 + n)

end

end A103872.P8304879027521000891

noncomputable section

/-- A103872: a(n) = 3*trinomial(n+1,0) - trinomial(n+2,0).

Offset 0, canonical program `A103872.P8304879027521000891`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. -/
def A103872 (n : ℕ) : ℤ :=
  A103872.P8304879027521000891.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. -/
def A103872.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103930.P10715719795851237896

`A001008(1+n)²`
-/

namespace A103930.P10715719795851237896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001008 (1 + n) ^ 2

end

end A103930.P10715719795851237896

noncomputable section

/-- A103930: Numerators of squares of harmonic numbers A001008/A002805.

Offset 1, canonical program `A103930.P10715719795851237896`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A103930 (n : ℕ) : ℤ :=
  A103930.P10715719795851237896.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A103930.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103931.P3014984627800094442

`A002805(1+n)²`
-/

namespace A103931.P3014984627800094442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002805 (1 + n) ^ 2

end

end A103931.P3014984627800094442

noncomputable section

/-- A103931: Denominators of squares of harmonic numbers A001008/A002805.

Offset 1, canonical program `A103931.P3014984627800094442`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A103931 (n : ℕ) : ℤ :=
  A103931.P3014984627800094442.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A103931.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103945.P12112293346248204690

`(n+3)*A069720(n+1)-A103944(n+1)`
-/

namespace A103945.P12112293346248204690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A069720 (n + 1) - A103944 (n + 1)

end

end A103945.P12112293346248204690

noncomputable section

/-- A103945: Number of rooted dual-unicursal n-edge maps in the plane (planar with a distinguished outside face).

Offset 1, canonical program `A103945.P12112293346248204690`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A103944, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A103945 (n : ℕ) : ℤ :=
  A103945.P12112293346248204690.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A103944, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A103945.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A103973.P3322991728647571882

`A060546(n)*A089849(n)`
-/

namespace A103973.P3322991728647571882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 n * A089849 n

end

end A103973.P3322991728647571882

noncomputable section

/-- A103973: Expansion of (sqrt(1-8*x^2)+8*x^2+2*x-1)/(2*x*sqrt(1-8*x^2)).

Offset 0, canonical program `A103973.P3322991728647571882`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 226 terms. -/
def A103973 (n : ℕ) : ℤ :=
  A103973.P3322991728647571882.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 226 terms. -/
def A103973.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103976.P11703973973985451522

`∑[A040976(1+n)]`
-/

namespace A103976.P11703973973985451522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103976.P11703973973985451522

noncomputable section

/-- A103976: Partial sums of A040976 (= primes-2).

Offset 1, canonical program `A103976.P11703973973985451522`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A103976 (n : ℕ) : ℤ :=
  A103976.P11703973973985451522.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A103976.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103978.P10574377061937498485

`A056449(n)*A089849(n)`
-/

namespace A103978.P10574377061937498485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056449 n * A089849 n

end

end A103978.P10574377061937498485

noncomputable section

/-- A103978: Expansion of (sqrt(1-12*x^2)+12*x^2+2*x-1)/(2*x*sqrt(1-12*x^2)).

Offset 0, canonical program `A103978.P10574377061937498485`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 188 terms. -/
def A103978 (n : ℕ) : ℤ :=
  A103978.P10574377061937498485.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 188 terms. -/
def A103978.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104044.P9215107508309263018

`floor(A166547(n+1)/10)`
-/

namespace A104044.P9215107508309263018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A166547 (n + 1) : ℚ) / 10⌋

end

end A104044.P9215107508309263018

noncomputable section

/-- A104044: Numbers k such that 10*k + 7 is prime and k is a multiple of ten.

Offset 1, canonical program `A104044.P9215107508309263018`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104044 (n : ℕ) : ℤ :=
  A104044.P9215107508309263018.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104044.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104048.P4278246881923550054

`∩[A101471(n+1), A008592(n)]`
-/

namespace A104048.P4278246881923550054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A104048.P4278246881923550054

noncomputable section

/-- A104048: Numbers k such that k11 is prime and k is a multiple of ten.

Offset 1, canonical program `A104048.P4278246881923550054`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1007 terms. -/
def A104048 (n : ℕ) : ℤ :=
  (A104048.P4278246881923550054.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1007 terms. -/
def A104048.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104106.P18096681459971172444

`A089242(n+1)%2`
-/

namespace A104106.P18096681459971172444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089242 (n + 1)) 2

end

end A104106.P18096681459971172444

noncomputable section

/-- A104106: a(1) = 1; thereafter, if A(k) = sequence of first 2^k -1 terms, then A(k+1) = A(k),1,A(k) if a(k) = 0, and A(k+1) = A(k),0,A(k) if a(k) = 1.

Offset 1, canonical program `A104106.P18096681459971172444`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A089242, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A104106 (n : ℕ) : ℤ :=
  A104106.P18096681459971172444.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A089242, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A104106.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A104130.P14073346175180825314

`∩[A101472(n+1), A008592(n)]`
-/

namespace A104130.P14073346175180825314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101472 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A104130.P14073346175180825314

noncomputable section

/-- A104130: Numbers n such that n33 is prime and n is a multiple of ten.

Offset 1, canonical program `A104130.P14073346175180825314`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 992 terms. -/
def A104130 (n : ℕ) : ℤ :=
  (A104130.P14073346175180825314.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 992 terms. -/
def A104130.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104147.P9377835822850010100

`A263846(1+n)+1`
-/

namespace A104147.P9377835822850010100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263846 (1 + n) + 1

end

end A104147.P9377835822850010100

noncomputable section

/-- A104147: Number of cubes <= n-th prime.

Offset 0, canonical program `A104147.P9377835822850010100`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. -/
def A104147 (n : ℕ) : ℤ :=
  A104147.P9377835822850010100.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. -/
def A104147.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104172.P15057019180774606762

`A061397(A005185(n+1))`
-/

namespace A104172.P15057019180774606762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (A005185 (n + 1)).toNat

end

end A104172.P15057019180774606762

noncomputable section

/-- A104172: Replace nonprimes in A005185 with zeros.

Offset 0, canonical program `A104172.P15057019180774606762`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104172 (n : ℕ) : ℤ :=
  A104172.P15057019180774606762.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104172.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104174.P256506782751078123

`A001008(n+1)%A002805(n+1)`
-/

namespace A104174.P256506782751078123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001008 (n + 1)) (A002805 (n + 1))

end

end A104174.P256506782751078123

noncomputable section

/-- A104174: Numerator of the fractional part of a harmonic number.

Offset 1, canonical program `A104174.P256506782751078123`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A104174 (n : ℕ) : ℤ :=
  A104174.P256506782751078123.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A104174.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104181.P5219235661978751105

`C(37, A039710(n+1))`
-/

namespace A104181.P5219235661978751105
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 37 (A039710 (n + 1)).toNat

end

end A104181.P5219235661978751105

noncomputable section

/-- A104181: Let f(n)=mod(prime(n),12); then a(n) = binomial(prime(12),f(n)).

Offset 1, canonical program `A104181.P5219235661978751105`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104181 (n : ℕ) : ℤ :=
  (A104181.P5219235661978751105.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104181.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104189.P11190057796343068594

`record[A362778(1+n)]`
-/

namespace A104189.P11190057796343068594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362778 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104189.P11190057796343068594

noncomputable section

/-- A104189: Prime numbers arising from Schorn's proof that there are infinitely many primes.

Offset 1, canonical program `A104189.P11190057796343068594`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A104189 (n : ℕ) : ℤ :=
  A104189.P11190057796343068594.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A104189.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104406.P7624888089885934483

`∑[A039966(1+n)]`
-/

namespace A104406.P7624888089885934483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039966 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104406.P7624888089885934483

noncomputable section

/-- A104406: Number of numbers <= n having no 2 in ternary representation.

Offset 1, canonical program `A104406.P7624888089885934483`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104406 (n : ℕ) : ℤ :=
  A104406.P7624888089885934483.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104406.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104531.P9981510547626428378

`A100087(2*n)`
-/

namespace A104531.P9981510547626428378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100087 (2 * n)

end

end A104531.P9981510547626428378

noncomputable section

/-- A104531: Expansion of (1+sqrt(1-4*x))/(5*sqrt(1-4*x)-3).

Offset 0, canonical program `A104531.P9981510547626428378`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. -/
def A104531 (n : ℕ) : ℤ :=
  A104531.P9981510547626428378.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. -/
def A104531.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104556.P6796621206097482971

`A049403(n+1)*A097807(n)`
-/

namespace A104556.P6796621206097482971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049403 (n + 1) * A097807 n

end

end A104556.P6796621206097482971

noncomputable section

/-- A104556: Matrix inverse of triangle A001497 of Bessel polynomials, read by rows; essentially the same as triangle A096713 of modified Hermite polynomials.

Offset 0, canonical program `A104556.P6796621206097482971`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6848 terms. -/
def A104556 (n : ℕ) : ℤ :=
  A104556.P6796621206097482971.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6848 terms. -/
def A104556.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104574.P11918091381051242592

`∑[a(n-2)+A002426(n)-A005043(n)]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A104574.P11918091381051242592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  f1 (n - 2) + (A002426 n - A005043 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104574.P11918091381051242592

noncomputable section

/-- A104574: Sum of trapezoid weights of all Motzkin paths of length n.

Offset 1, canonical program `A104574.P11918091381051242592`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A104574 (n : ℕ) : ℤ :=
  A104574.P11918091381051242592.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A104574.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104641.P16051552740361381644

`eq[A104639(n+1), A104640(n+1)]+1`
-/

namespace A104641.P16051552740361381644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104640 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A104641.P16051552740361381644

noncomputable section

/-- A104641: Numbers n such that n^3 has equal number of odd and even digits.

Offset 1, canonical program `A104641.P16051552740361381644`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1500 terms. -/
def A104641 (n : ℕ) : ℤ :=
  (A104641.P16051552740361381644.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1500 terms. -/
def A104641.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104692.P14109630690310913269

`lt[A104640(n+1), A104639(n+1)]+1`
-/

namespace A104692.P14109630690310913269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104640 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104639 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A104692.P14109630690310913269

noncomputable section

/-- A104692: Numbers n such that in n^3, number of odd digits is less than number of even digits.

Offset 1, canonical program `A104692.P14109630690310913269`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4292 terms. -/
def A104692 (n : ℕ) : ℤ :=
  (A104692.P14109630690310913269.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4292 terms. -/
def A104692.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104693.P4864952721135800102

`lt[A104639(n+1), A104640(n+1)]+1`
-/

namespace A104693.P4864952721135800102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104640 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A104693.P4864952721135800102

noncomputable section

/-- A104693: Numbers n such that in n^3, number of odd digits is larger than number of even digits.

Offset 1, canonical program `A104693.P4864952721135800102`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A104693 (n : ℕ) : ℤ :=
  (A104693.P4864952721135800102.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A104693.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104716.P16250963704566436174

`2*A104634(n+1)-A000217(A004736(n+1))`
-/

namespace A104716.P16250963704566436174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104634 (n + 1) - A000217 (A004736 (n + 1)).toNat

end

end A104716.P16250963704566436174

noncomputable section

/-- A104716: Triangle T(n,k) = (2k-3+4n)*(k-1-n)*(k-2-n)/6, 1<=k<=n.

Offset 1, canonical program `A104716.P16250963704566436174`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104716 (n : ℕ) : ℤ :=
  A104716.P16250963704566436174.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104716.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104734.P992030025902733125

`A104732(1+comp[∑[n]])`
-/

namespace A104734.P992030025902733125
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104732 (1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A104734.P992030025902733125

noncomputable section

/-- A104734: Triangle T(n,k) = sum_{j=k..n} (2n-2j+1)*binomial(k,j-k), read by rows, 0<=k<=n.

Offset 0, canonical program `A104734.P992030025902733125`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. -/
def A104734 (n : ℕ) : ℤ :=
  A104734.P992030025902733125.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. -/
def A104734.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104970.P3543221888348874227

`A004171(n)-A091520(n)`
-/

namespace A104970.P3543221888348874227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n - A091520 n

end

end A104970.P3543221888348874227

noncomputable section

/-- A104970: Sum of squares of terms in even-indexed rows of triangle A104967.

Offset 0, canonical program `A104970.P3543221888348874227`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A104970 (n : ℕ) : ℤ :=
  A104970.P3543221888348874227.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A104970.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105089.P15788366358881064948

`Δ[A036439(A016777(3*n))]`
-/

namespace A105089.P15788366358881064948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036439 (A016777 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105089.P15788366358881064948

noncomputable section

/-- A105089: Sum of the primes in ordered 3 X 3 prime squares.

Offset 1, canonical program `A105089.P15788366358881064948`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A105089 (n : ℕ) : ℤ :=
  A105089.P15788366358881064948.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A105089.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105100.P7877407466230205485

`Δ[A036439(A016777(2*n))]`
-/

namespace A105100.P7877407466230205485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036439 (A016777 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105100.P7877407466230205485

noncomputable section

/-- A105100: Sum of ordered 3 prime sided prime triangles.

Offset 1, canonical program `A105100.P7877407466230205485`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A105100 (n : ℕ) : ℤ :=
  A105100.P7877407466230205485.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A105100.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105135.P7438831623917599193

`eq[1, A101264(4*(4*n+2))]`
-/

namespace A105135.P7438831623917599193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (4 * (4 * n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105135.P7438831623917599193

noncomputable section

/-- A105135: Numbers n such that 32n+17 is prime.

Offset 1, canonical program `A105135.P7438831623917599193`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 589 terms. -/
def A105135 (n : ℕ) : ℤ :=
  (A105135.P7438831623917599193.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 589 terms. -/
def A105135.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105161.P5037065569945565347

`A065091(A064427(n+1)-n)-n`
-/

namespace A105161.P5037065569945565347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A064427 (n + 1) - (n : ℤ)).toNat - (n : ℤ)

end

end A105161.P5037065569945565347

noncomputable section

/-- A105161: Difference between n and the second-smallest prime larger than n.

Offset 0, canonical program `A105161.P5037065569945565347`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105161 (n : ℕ) : ℤ :=
  A105161.P5037065569945565347.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105161.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105235.P366460928391636486

`∑[A105234(n)]`
-/

namespace A105235.P366460928391636486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105235.P366460928391636486

noncomputable section

/-- A105235: Partial sums of the central column of a Moebius-binomial triangle.

Offset 0, canonical program `A105235.P366460928391636486`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105235 (n : ℕ) : ℤ :=
  A105235.P366460928391636486.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105235.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105501.P5244751122571021061

`eq[1, A008963(n)]`
-/

namespace A105501.P5244751122571021061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105501.P5244751122571021061

noncomputable section

/-- A105501: Numbers n such that 1 is the leading digit of the n-th Fibonacci number in decimal representation.

Offset 1, canonical program `A105501.P5244751122571021061`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3011 terms. -/
def A105501 (n : ℕ) : ℤ :=
  (A105501.P5244751122571021061.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3011 terms. -/
def A105501.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105502.P5982354816921253403

`eq[2, A008963(n)]`
-/

namespace A105502.P5982354816921253403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105502.P5982354816921253403

noncomputable section

/-- A105502: Numbers m such that 2 is the leading digit of the m-th Fibonacci number in decimal representation.

Offset 1, canonical program `A105502.P5982354816921253403`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1762 terms. -/
def A105502 (n : ℕ) : ℤ :=
  (A105502.P5982354816921253403.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1762 terms. -/
def A105502.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105503.P13182227572281853625

`eq[3, A008963(n)]`
-/

namespace A105503.P13182227572281853625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105503.P13182227572281853625

noncomputable section

/-- A105503: Numbers n such that 3 is the leading digit of the n-th Fibonacci number in decimal representation.

Offset 1, canonical program `A105503.P13182227572281853625`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1250 terms. -/
def A105503 (n : ℕ) : ℤ :=
  (A105503.P13182227572281853625.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1250 terms. -/
def A105503.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105504.P12281381645323141339

`eq[4, A008963(n)]`
-/

namespace A105504.P12281381645323141339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105504.P12281381645323141339

noncomputable section

/-- A105504: Numbers m such that 4 is the leading digit of the n-th Fibonacci number in decimal representation.

Offset 1, canonical program `A105504.P12281381645323141339`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 968 terms. -/
def A105504 (n : ℕ) : ℤ :=
  (A105504.P12281381645323141339.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 968 terms. -/
def A105504.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105505.P6034328891926240916

`eq[5, A008963(n)]`
-/

namespace A105505.P6034328891926240916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105505.P6034328891926240916

noncomputable section

/-- A105505: Numbers n such that 5 is the leading digit of the n-th Fibonacci number in decimal representation.

Offset 1, canonical program `A105505.P6034328891926240916`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 792 terms. -/
def A105505 (n : ℕ) : ℤ :=
  (A105505.P6034328891926240916.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 792 terms. -/
def A105505.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105506.P1349886026794230767

`eq[6, A008963(n)]`
-/

namespace A105506.P1349886026794230767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105506.P1349886026794230767

noncomputable section

/-- A105506: Numbers m such that 6 is the leading digit of the n-th Fibonacci number in decimal representation.

Offset 1, canonical program `A105506.P1349886026794230767`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 668 terms. -/
def A105506 (n : ℕ) : ℤ :=
  (A105506.P1349886026794230767.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 668 terms. -/
def A105506.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105507.P15299317297022117526

`eq[7, A008963(n)]`
-/

namespace A105507.P15299317297022117526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105507.P15299317297022117526

noncomputable section

/-- A105507: Numbers m such that 7 is the leading digit of the n-th Fibonacci number in decimal representation.

Offset 1, canonical program `A105507.P15299317297022117526`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 580 terms. -/
def A105507 (n : ℕ) : ℤ :=
  (A105507.P15299317297022117526.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 580 terms. -/
def A105507.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105509.P8616086371887791814

`lt[8, A008963(n)]`
-/

namespace A105509.P8616086371887791814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A105509.P8616086371887791814

noncomputable section

/-- A105509: Numbers m such that 9 is the leading digit of the m-th Fibonacci number in decimal representation.

Offset 1, canonical program `A105509.P8616086371887791814`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 456 terms. -/
def A105509 (n : ℕ) : ℤ :=
  (A105509.P8616086371887791814.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 456 terms. -/
def A105509.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105515.P13688755755943163422

`∑[val(A008963(A028310(n)), 5)]`
-/

namespace A105515.P13688755755943163422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A008963 (A028310 n).toNat).toNat 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105515.P13688755755943163422

noncomputable section

/-- A105515: Number of times 5 is the leading digit of the first n+1 Fibonacci numbers in decimal representation.

Offset 0, canonical program `A105515.P13688755755943163422`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105515 (n : ℕ) : ℤ :=
  (A105515.P13688755755943163422.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105515.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105516.P5711877861182647803

`∑[val(A008963(A028310(n)), 6)]`
-/

namespace A105516.P5711877861182647803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A008963 (A028310 n).toNat).toNat 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105516.P5711877861182647803

noncomputable section

/-- A105516: Number of times 6 is the leading digit of the first n+1 Fibonacci numbers in decimal representation.

Offset 0, canonical program `A105516.P5711877861182647803`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105516 (n : ℕ) : ℤ :=
  (A105516.P5711877861182647803.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105516.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105517.P17288421911646567995

`∑[val(A008963(A028310(n)), 7)]`
-/

namespace A105517.P17288421911646567995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A008963 (A028310 n).toNat).toNat 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105517.P17288421911646567995

noncomputable section

/-- A105517: Number of times 7 is the leading digit of the first n+1 Fibonacci numbers in decimal representation.

Offset 0, canonical program `A105517.P17288421911646567995`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105517 (n : ℕ) : ℤ :=
  (A105517.P17288421911646567995.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105517.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105518.P355548810768695919

`∑[val(A008963(abs(1-n)+1), 8)]`
-/

namespace A105518.P355548810768695919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A008963 (|1 - (n : ℤ)| + 1).toNat).toNat 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105518.P355548810768695919

noncomputable section

/-- A105518: Number of times 8 is the leading digit of the first n+1 Fibonacci numbers in decimal representation.

Offset 0, canonical program `A105518.P355548810768695919`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105518 (n : ℕ) : ℤ :=
  (A105518.P355548810768695919.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105518.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105519.P16876643181777690168

`∑[C(A008963(n), 9)]`
-/

namespace A105519.P16876643181777690168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A008963 n).toNat 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105519.P16876643181777690168

noncomputable section

/-- A105519: Number of times 9 is the leading digit of the first n+1 Fibonacci numbers in decimal representation.

Offset 0, canonical program `A105519.P16876643181777690168`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105519 (n : ℕ) : ℤ :=
  (A105519.P16876643181777690168.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105519.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105598.P11298029730937636855

`∑[A105597(n)]`
-/

namespace A105598.P11298029730937636855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105598.P11298029730937636855

noncomputable section

/-- A105598: Partial sums of central numbers for a Moebius-binomial triangle.

Offset 0, canonical program `A105598.P11298029730937636855`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105598 (n : ℕ) : ℤ :=
  A105598.P11298029730937636855.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105598.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105772.P13562742460051906180

`round(A045392(n+1)/7)`
-/

namespace A105772.P13562742460051906180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A045392 (n + 1) : ℚ) / 7)

end

end A105772.P13562742460051906180

noncomputable section

/-- A105772: Numbers k such that 7*k + 2 is prime.

Offset 1, canonical program `A105772.P13562742460051906180`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105772 (n : ℕ) : ℤ :=
  A105772.P13562742460051906180.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A105772.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105996.P1500255354748479049

`A050030(2^n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A105996.P1500255354748479049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050030 (2 ^ n + 1)

end

end A105996.P1500255354748479049

noncomputable section

/-- A105996: A050030(2^n+1).

Offset 0, canonical program `A105996.P1500255354748479049`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050030, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A105996 (n : ℕ) : ℤ :=
  A105996.P1500255354748479049.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050030, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A105996.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A106035.P16227525705012729151

`A006340(A049473(n+1)-A049473(n))`
-/

namespace A106035.P16227525705012729151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006340 (A049473 (n + 1) - A049473 n).toNat

end

end A106035.P16227525705012729151

noncomputable section

/-- A106035: The "Octanacci" sequence: Trajectory of 1 under the morphism 1->{1,2,1}, 2->{1}.

Offset 0, canonical program `A106035.P16227525705012729151`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106035 (n : ℕ) : ℤ :=
  A106035.P16227525705012729151.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106035.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106181.P18239189246069917284

`Δ[A105523(n)]*A062157(n)`
-/

namespace A106181.P18239189246069917284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A062157 n

end

end A106181.P18239189246069917284

noncomputable section

/-- A106181: Expansion of c(-x^2)(1+2x-sqrt(1+4x^2))/2, c(x) the g.f. of A000108.

Offset 0, canonical program `A106181.P18239189246069917284`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 343 terms. -/
def A106181 (n : ℕ) : ℤ :=
  A106181.P18239189246069917284.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 343 terms. -/
def A106181.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106194.P16834953921356500625

`A055248(n)+2*T(n-1,k)` with `a(0)=1`
-/

namespace A106194.P16834953921356500625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A055248 n + 2 * SequenceMachineLib.triUp a n

end

end A106194.P16834953921356500625

noncomputable section

/-- A106194: Triangle read by rows, generated from binomial transforms of odd numbers.

Offset 0, canonical program `A106194.P16834953921356500625`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106194 (n : ℕ) : ℤ :=
  A106194.P16834953921356500625.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106194.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106269.P2701720384490681382

`ceil(A106188(n)/2)`
-/

namespace A106269.P2701720384490681382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A106188 n : ℚ) / 2⌉

end

end A106269.P2701720384490681382

noncomputable section

/-- A106269: Expansion of 1/((1 - x^2)*(2 - c(x))), where c(x) is the g.f. of A000108.

Offset 0, canonical program `A106269.P2701720384490681382`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A106269 (n : ℕ) : ℤ :=
  A106269.P2701720384490681382.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A106269.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106409.P1242283913524723069

`xor(1+n, A032742(1+n))`
-/

namespace A106409.P1242283913524723069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 + n : ℤ) (A032742 (1 + n))

end

end A106409.P1242283913524723069

noncomputable section

/-- A106409: n XOR (greatest proper divisor of n).

Offset 1, canonical program `A106409.P1242283913524723069`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106409 (n : ℕ) : ℤ :=
  A106409.P1242283913524723069.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106409.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106490.P116001094096294288

`1+a(A067029(n+1)-1)+a(A028234(n+1)-1)` with `a(0)=0, a(1)=1`
-/

namespace A106490.P116001094096294288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  1 + a (A067029 (n + 1) - 1).toNat + a (A028234 (n + 1) - 1).toNat

end

end A106490.P116001094096294288

noncomputable section

/-- A106490: Total number of bases and exponents in Quetian Superfactorization of n, excluding the unity-exponents at the tips of branches.

Offset 1, canonical program `A106490.P116001094096294288`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A106490 (n : ℕ) : ℤ :=
  (A106490.P116001094096294288.a (n - 1) : ℤ)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A106490.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A106496.P16386922076205204334

`∑{#}[n, C(n, #)*A004736(#+1)]`
-/

namespace A106496.P16386922076205204334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A004736 (k + 1)

end

end A106496.P16386922076205204334

noncomputable section

/-- A106496: Binomial transform of a fractal structured sequence.

Offset 1, canonical program `A106496.P16386922076205204334`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. -/
def A106496 (n : ℕ) : ℤ :=
  A106496.P16386922076205204334.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. -/
def A106496.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106543.P16776134595658652118

`filter[A007916(n+1), A005171(#)]`
-/

namespace A106543.P16776134595658652118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A106543.P16776134595658652118

noncomputable section

/-- A106543: Composite numbers that are not perfect powers.

Offset 1, canonical program `A106543.P16776134595658652118`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8758 terms. -/
def A106543 (n : ℕ) : ℤ :=
  A106543.P16776134595658652118.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8758 terms. -/
def A106543.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106566.P15038054948988524136

`2*A100100(n)-A092392(n)`
-/

namespace A106566.P15038054948988524136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100100 n - A092392 n

end

end A106566.P15038054948988524136

noncomputable section

/-- A106566: Triangle T(n,k), 0 <= k <= n, read by rows, given by [0, 1, 1, 1, 1, 1, 1, 1, ... ] DELTA [1, 0, 0, 0, 0, 0, 0, 0, ... ] where DELTA is the operator defined in A084938.

Offset 0, canonical program `A106566.P15038054948988524136`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106566 (n : ℕ) : ℤ :=
  A106566.P15038054948988524136.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106566.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106667.P14492978380674947463

`A154955(∑{e}[A052147(1+n), #])`
-/

namespace A106667.P14492978380674947463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A106667.P14492978380674947463

noncomputable section

/-- A106667: a(n) = 1 if prime(n) + 2 is a prime, a(n) = -1 if prime(n) + 2 is a semiprime, otherwise 0.

Offset 1, canonical program `A106667.P14492978380674947463`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106667 (n : ℕ) : ℤ :=
  A106667.P14492978380674947463.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106667.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106671.P17412400557065683852

`xor(1, A066116(n+3))%3`
-/

namespace A106671.P17412400557065683852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.xor 1 (A066116 (n + 3))) 3

end

end A106671.P17412400557065683852

noncomputable section

/-- A106671: a(n) = ( prime(n + 2) * prime(n) - prime(n + 1)^2 ) modulo 3.

Offset 1, canonical program `A106671.P17412400557065683852`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106671 (n : ℕ) : ℤ :=
  A106671.P17412400557065683852.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106671.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106740.P18203027849950181357

`A000045(gcd(A025581(n), A133196(n+1)))`
-/

namespace A106740.P18203027849950181357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Int.gcd (A025581 n) (A133196 (n + 1)))

end

end A106740.P18203027849950181357

noncomputable section

/-- A106740: Triangle read by rows: greatest common divisors of pairs of Fibonacci numbers greater than 1: T(n, k) = gcd(Fibonacci(n), Fibonacci(k)).

Offset 3, canonical program `A106740.P18203027849950181357`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. -/
def A106740 (n : ℕ) : ℤ :=
  A106740.P18203027849950181357.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. -/
def A106740.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106762.P16451836161243382953

`A045319(eq[23, A007605(n+1)])`
-/

namespace A106762.P16451836161243382953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  23

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007605 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A106762.P16451836161243382953

noncomputable section

/-- A106762: Primes with digit sum = 23.

Offset 1, canonical program `A106762.P16451836161243382953`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 875 terms. -/
def A106762 (n : ℕ) : ℤ :=
  A106762.P16451836161243382953.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 875 terms. -/
def A106762.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106876.P9661437305989954609

`∩[A002145(n+1), A034027(n+1)]`
-/

namespace A106876.P9661437305989954609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034027 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106876.P9661437305989954609

noncomputable section

/-- A106876: Primes of the form 3x^2-2xy+3y^2, with x and y nonnegative.

Offset 1, canonical program `A106876.P9661437305989954609`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 692 terms. -/
def A106876 (n : ℕ) : ℤ :=
  (A106876.P9661437305989954609.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 692 terms. -/
def A106876.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106927.P1792570215804592626

`∩[A038894(n+1), A045373(n+1)]`
-/

namespace A106927.P1792570215804592626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038894 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045373 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106927.P1792570215804592626

noncomputable section

/-- A106927: Primes of the form 2x^2+xy+8y^2, with x and y any integer.

Offset 1, canonical program `A106927.P1792570215804592626`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5003 terms. -/
def A106927 (n : ℕ) : ℤ :=
  (A106927.P1792570215804592626.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5003 terms. -/
def A106927.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107108.P9202005962894118963

`A069100(n+1)-A178500(n)`
-/

namespace A107108.P9202005962894118963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069100 (n + 1) - A178500 n

end

end A107108.P9202005962894118963

noncomputable section

/-- A107108: Shorthand of n-th smallest n-digit prime, see comments.

Offset 1, canonical program `A107108.P9202005962894118963`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A107108 (n : ℕ) : ℤ :=
  A107108.P9202005962894118963.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A107108.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107227.P15220513421727167996

`∑[A306672(val(1+n, 2))]`
-/

namespace A107227.P15220513421727167996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306672 (SequenceMachineLib.valuation (1 + n) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A107227.P15220513421727167996

noncomputable section

/-- A107227: Numbers having no odd terms in their Zeckendorf representation.

Offset 1, canonical program `A107227.P15220513421727167996`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A107227 (n : ℕ) : ℤ :=
  A107227.P15220513421727167996.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A107227.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107279.P5813486238703992788

`(A014683(xor(1, n)+1)+1)%(n+1)`
-/

namespace A107279.P5813486238703992788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014683 (Nat.xor 1 n + 1) + 1) (n + 1 : ℤ)

end

end A107279.P5813486238703992788

noncomputable section

/-- A107279: a(n) = 1 if n is an odd prime, a(n) = 2 if n is a nonzero even number, otherwise a(n) = 0.

Offset 0, canonical program `A107279.P5813486238703992788`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A107279 (n : ℕ) : ℤ :=
  A107279.P5813486238703992788.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A107279.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107288.P2457429078809289937

`p?[A028839(n+1)]`
-/

namespace A107288.P2457429078809289937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028839 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A107288.P2457429078809289937

noncomputable section

/-- A107288: Primes whose digit sum is a square.

Offset 1, canonical program `A107288.P2457429078809289937`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1248 terms. -/
def A107288 (n : ℕ) : ℤ :=
  A107288.P2457429078809289937.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1248 terms. -/
def A107288.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107306.P15693966426560053633

`(A140543(1+n)+19)/17`
-/

namespace A107306.P15693966426560053633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140543 (1 + n) + 19 : ℚ) / 17

end

end A107306.P15693966426560053633

noncomputable section

/-- A107306: Numbers k such that (17*k - 19) is prime.

Offset 1, canonical program `A107306.P15693966426560053633`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107306 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A107306.P15693966426560053633.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107306.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107711.P18303887428430519513

`gcd(A014473(n)+1, A097805(n+1))`
-/

namespace A107711.P18303887428430519513
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014473 n + 1) (A097805 (n + 1))

end

end A107711.P18303887428430519513

noncomputable section

/-- A107711: Triangle read by rows: T(0,0)=1, T(n,m) = binomial(n,m) * gcd(n,m)/n.

Offset 0, canonical program `A107711.P18303887428430519513`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107711 (n : ℕ) : ℤ :=
  (A107711.P18303887428430519513.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107711.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107730.P12269102477692489208

`lt[A001223(n+1)%5, 1]+1`
-/

namespace A107730.P12269102477692489208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1)) 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A107730.P12269102477692489208

noncomputable section

/-- A107730: Numbers n such that prime(n+1) has the same last digit as prime(n).

Offset 1, canonical program `A107730.P12269102477692489208`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7505 terms. -/
def A107730 (n : ℕ) : ℤ :=
  (A107730.P12269102477692489208.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7505 terms. -/
def A107730.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107737.P10847822241434354246

`eq[1, ∑{e}[A008474(n+1), #]]+1`
-/

namespace A107737.P10847822241434354246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008474 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A107737.P10847822241434354246

noncomputable section

/-- A107737: Numbers n such that, in prime decomposition of n, sum of all prime factors and their orders is prime.

Offset 1, canonical program `A107737.P10847822241434354246`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A107737 (n : ℕ) : ℤ :=
  (A107737.P10847822241434354246.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A107737.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107800.P13306673971916203850

`A001221(A006049(n+1))`
-/

namespace A107800.P13306673971916203850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A006049 (n + 1)).toNat

end

end A107800.P13306673971916203850

noncomputable section

/-- A107800: a(n) = number of distinct primes dividing A006049(n) (and dividing A006049(n)+1).

Offset 1, canonical program `A107800.P13306673971916203850`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A006049, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A107800 (n : ℕ) : ℤ :=
  A107800.P13306673971916203850.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A006049, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A107800.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A107958.P8038566449556300179

`A107947(2^(n+1)-1)`
-/

namespace A107958.P8038566449556300179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107947 (2 ^ (n + 1) - 1)

end

end A107958.P8038566449556300179

noncomputable section

/-- A107958: a(n) = term at position 2^n in A107957.

Offset 0, canonical program `A107958.P8038566449556300179`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A107947, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A107958 (n : ℕ) : ℤ :=
  A107958.P8038566449556300179.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A107947, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A107958.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A107960.P17116757509198375743

`ceil(A141857(1+n)/11)`
-/

namespace A107960.P17116757509198375743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A141857 (1 + n) : ℚ) / 11⌉

end

end A107960.P17116757509198375743

noncomputable section

/-- A107960: Numbers n such that 11*n - 1 is prime.

Offset 1, canonical program `A107960.P17116757509198375743`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107960 (n : ℕ) : ℤ :=
  A107960.P17116757509198375743.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107960.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107992.P13483522775086230856

`ceil(A141855(1+n)/11)`
-/

namespace A107992.P13483522775086230856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A141855 (1 + n) : ℚ) / 11⌉

end

end A107992.P13483522775086230856

noncomputable section

/-- A107992: Numbers n such that 11*n - 3 is prime.

Offset 1, canonical program `A107992.P13483522775086230856`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107992 (n : ℕ) : ℤ :=
  A107992.P13483522775086230856.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107992.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108063.P12610813069636294894

`A058071(n)-A006498(A003056(n))`
-/

namespace A108063.P12610813069636294894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058071 n - A006498 (A003056 n).toNat

end

end A108063.P12610813069636294894

noncomputable section

/-- A108063: Triangle, read by rows, where T(n,k) = A006498(n+1) - A106408(n,k). A006498 are the central numbers of A106408.

Offset 1, canonical program `A108063.P12610813069636294894`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. -/
def A108063 (n : ℕ) : ℤ :=
  A108063.P12610813069636294894.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. -/
def A108063.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108222.P17402844413063193059

`eq[A005171(n+1)+1, A010051(A075119(n+1)+1)]+1`
-/

namespace A108222.P17402844413063193059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A075119 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108222.P17402844413063193059

noncomputable section

/-- A108222: Primes p such that ceiling(sqrt(p)) = prime.

Offset 1, canonical program `A108222.P17402844413063193059`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. -/
def A108222 (n : ℕ) : ℤ :=
  (A108222.P17402844413063193059.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. -/
def A108222.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108232.P17544376485331446930

`ceil(A141851(1+n)/11)`
-/

namespace A108232.P17544376485331446930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A141851 (1 + n) : ℚ) / 11⌉

end

end A108232.P17544376485331446930

noncomputable section

/-- A108232: Numbers n such that 11*n - 7 is prime.

Offset 1, canonical program `A108232.P17544376485331446930`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A108232 (n : ℕ) : ℤ :=
  A108232.P17544376485331446930.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A108232.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108283.P3125279410794842026

`A059045(A140978(1+n)-n)`
-/

namespace A108283.P3125279410794842026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059045 (A140978 (1 + n) - (n : ℤ)).toNat

end

end A108283.P3125279410794842026

noncomputable section

/-- A108283: Triangle read by rows, generated from (..., 3, 2, 1).

Offset 1, canonical program `A108283.P3125279410794842026`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4560 terms. -/
def A108283 (n : ℕ) : ℤ :=
  A108283.P3125279410794842026.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4560 terms. -/
def A108283.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108524.P1272162441215940971

`(A047891(n+1)+a(n-1))/2` with `a(0)=1`
-/

namespace A108524.P1272162441215940971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((A047891 (n + 1) : ℚ) + a (n - 1)) / 2

end

end A108524.P1272162441215940971

noncomputable section

/-- A108524: Number of ordered rooted trees with n generators.

Offset 1, canonical program `A108524.P1272162441215940971`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A108524 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A108524.P1272162441215940971.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A108524.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108584.P5029166946692665020

`A024913(1+n)+9`
-/

namespace A108584.P5029166946692665020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024913 (1 + n) + 9

end

end A108584.P5029166946692665020

noncomputable section

/-- A108584: Numbers k such that 10*k - 97 is prime.

Offset 1, canonical program `A108584.P5029166946692665020`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A108584 (n : ℕ) : ℤ :=
  A108584.P5029166946692665020.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A108584.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108753.P13669871838152555098

`∑[A073497(1+n)]`
-/

namespace A108753.P13669871838152555098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073497 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108753.P13669871838152555098

noncomputable section

/-- A108753: Difference between the n-th partial sum of the squares (A000330) and the n-th partial sum of the primes (A007504).

Offset 1, canonical program `A108753.P13669871838152555098`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A108753 (n : ℕ) : ℤ :=
  A108753.P13669871838152555098.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A108753.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108806.P6232652331350941254

`∑{#}[n, A000002(#+1)*A000002(n-#+1)]`
-/

namespace A108806.P6232652331350941254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000002 (k + 1) * A000002 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A108806.P6232652331350941254

noncomputable section

/-- A108806: Self-convolution of A000002 (Kolakoski sequence).

Offset 1, canonical program `A108806.P6232652331350941254`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A108806 (n : ℕ) : ℤ :=
  A108806.P6232652331350941254.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A108806.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108853.P5490182894748010106

`eq[0, A005171(A007448(n))]`
-/

namespace A108853.P5490182894748010106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A007448 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108853.P5490182894748010106

noncomputable section

/-- A108853: Indices of prime Knuth numbers; that is, integers n such that the n-th Knuth number is prime. Indices of primes in A007448.

Offset 1, canonical program `A108853.P5490182894748010106`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1627 terms. -/
def A108853 (n : ℕ) : ℤ :=
  (A108853.P5490182894748010106.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1627 terms. -/
def A108853.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108855.P10922145306609028773

`A108588(n+3)-3`
-/

namespace A108855.P10922145306609028773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108588 (n + 3) - 3

end

end A108855.P10922145306609028773

noncomputable section

/-- A108855: Numbers n such that 10*n + 127 is prime.

Offset 1, canonical program `A108855.P10922145306609028773`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. -/
def A108855 (n : ℕ) : ℤ :=
  A108855.P10922145306609028773.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. -/
def A108855.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108863.P15641938226968541285

`A027914(n)-A005717(n+1)`
-/

namespace A108863.P15641938226968541285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - A005717 (n + 1)

end

end A108863.P15641938226968541285

noncomputable section

/-- A108863: Number of Dyck paths containing exactly one UUUD.

Offset 0, canonical program `A108863.P15641938226968541285`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. -/
def A108863 (n : ℕ) : ℤ :=
  A108863.P15641938226968541285.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. -/
def A108863.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108891.P1859047118743160518

`A104219(C(row(n)+1, 2)+col(n))*2^(col(n)+1)`
-/

namespace A108891.P1859047118743160518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104219 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) * (2 ^ (SequenceMachineLib.triCol n + 1) : ℤ)

end

end A108891.P1859047118743160518

noncomputable section

/-- A108891: Triangle read by rows: T(n,k) = number of Schroeder (or royal) n-paths (A006318) containing k returns to the diagonal y=x. (A northeast step lying on y=x contributes a return.)

Offset 1, canonical program `A108891.P1859047118743160518`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A104219, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A108891 (n : ℕ) : ℤ :=
  A108891.P1859047118743160518.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A104219, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A108891.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A108933.P18278089617904627690

`eq[1, ∑{e}[A108911(n+1), #]]+1`
-/

namespace A108933.P18278089617904627690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108911 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108933.P18278089617904627690

noncomputable section

/-- A108933: Numbers n such that the absolute value of (n - sum of the factorials of its digits) is prime.

Offset 1, canonical program `A108933.P18278089617904627690`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 137 terms. -/
def A108933 (n : ℕ) : ℤ :=
  (A108933.P18278089617904627690.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 137 terms. -/
def A108933.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108977.P2586144263914696590

`floor(A138640(1+n)/19)`
-/

namespace A108977.P2586144263914696590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A138640 (1 + n) : ℚ) / 19⌋

end

end A108977.P2586144263914696590

noncomputable section

/-- A108977: Numbers n such that 19*n + 17 is prime.

Offset 1, canonical program `A108977.P2586144263914696590`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A108977 (n : ℕ) : ℤ :=
  A108977.P2586144263914696590.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A108977.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109263.P13637171917933416295

`Δ[(A081696(abs(1-n))-1)/2]`
-/

namespace A109263.P13637171917933416295
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081696 |1 - (n : ℤ)|.toNat - 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109263.P13637171917933416295

noncomputable section

/-- A109263: A Catalan transform of F(n-1)-0^n.

Offset 0, canonical program `A109263.P13637171917933416295`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. -/
def A109263 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A109263.P13637171917933416295.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. -/
def A109263.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109447.P904525505183481324

`A074909(2*n-A259361(n))`
-/

namespace A109447.P904525505183481324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 ((2 * n : ℤ) - A259361 n).toNat

end

end A109447.P904525505183481324

noncomputable section

/-- A109447: Binomial coefficients C(n,k) with n-k odd, read by rows.

Offset 1, canonical program `A109447.P904525505183481324`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5776 terms. -/
def A109447 (n : ℕ) : ℤ :=
  A109447.P904525505183481324.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5776 terms. -/
def A109447.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109555.P16983294411619929337

`p?[A006005(n+1)-A255270(A003056(n))]`
-/

namespace A109555.P16983294411619929337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1) - A255270 (A003056 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109555.P16983294411619929337

noncomputable section

/-- A109555: prime(k) for those k where floor(2*(((prime(k + 1) - prime(k))*PrimePi(k)) mod (8*k)) / k) = m with m = 0.

Offset 1, canonical program `A109555.P16983294411619929337`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 446 terms. -/
def A109555 (n : ℕ) : ℤ :=
  A109555.P16983294411619929337.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 446 terms. -/
def A109555.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109579.P17298587085802351173

`∑[A109578(1+n)]`
-/

namespace A109579.P17298587085802351173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109578 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109579.P17298587085802351173

noncomputable section

/-- A109579: Sum([pi(j+1)-pi(j)][prime(j+1)-prime(j)],j=1..n), where pi(k) is the number of prime numbers less than or equal to k and prime(k) is the k-th prime.

Offset 1, canonical program `A109579.P17298587085802351173`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A109579 (n : ℕ) : ℤ :=
  A109579.P17298587085802351173.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A109579.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109796.P18272465440102275405

`∑[A109791(1+n)]`
-/

namespace A109796.P18272465440102275405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109791 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109796.P18272465440102275405

noncomputable section

/-- A109796: a(n) = prime(1^4) + prime(2^4) + ... + prime(n^4).

Offset 1, canonical program `A109796.P18272465440102275405`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A109796 (n : ℕ) : ℤ :=
  A109796.P18272465440102275405.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A109796.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109971.P6528677000630366975

`A143603(n+1)-A143603(n+2)%A092276(n+1)`
-/

namespace A109971.P6528677000630366975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143603 (n + 1) - Int.tmod (A143603 (n + 2)) (A092276 (n + 1))

end

end A109971.P6528677000630366975

noncomputable section

/-- A109971: Inverse of Riordan array (1,x(1-x)^2), A109970.

Offset 0, canonical program `A109971.P6528677000630366975`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7875 terms. -/
def A109971 (n : ℕ) : ℤ :=
  A109971.P6528677000630366975.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7875 terms. -/
def A109971.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109974.P2214011444914212300

`∑{d}[A004736(n+1), #^A002262(n)]`
-/

namespace A109974.P2214011444914212300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℚ) ^ (A002262 n : ℤ)

end

end A109974.P2214011444914212300

noncomputable section

/-- A109974: Array read by downwards antidiagonals: sigma_k(n) for n >= 1, k >= 0.

Offset 0, canonical program `A109974.P2214011444914212300`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4726 terms. -/
def A109974 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A109974.P2214011444914212300.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4726 terms. -/
def A109974.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110003.P13048558525306348465

`A110001(A116966(n))`
-/

namespace A110003.P13048558525306348465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110001 (A116966 n).toNat

end

end A110003.P13048558525306348465

noncomputable section

/-- A110003: n followed by n^3 followed by n^2 followed by n^4.

Offset 1, canonical program `A110003.P13048558525306348465`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110003 (n : ℕ) : ℤ :=
  A110003.P13048558525306348465.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110003.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110004.P6947858922265010117

`A110001(A056699(n+1))`
-/

namespace A110004.P6947858922265010117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110001 (A056699 (n + 1)).toNat

end

end A110004.P6947858922265010117

noncomputable section

/-- A110004: n followed by n^3 followed by n^4 followed by n^2.

Offset 1, canonical program `A110004.P6947858922265010117`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110004 (n : ℕ) : ℤ :=
  A110004.P6947858922265010117.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110004.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110006.P5526033503692058386

`n+1-A066096(A003622(n+1)%(n+1))`
-/

namespace A110006.P5526033503692058386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A066096 (Int.tmod (A003622 (n + 1)) (n + 1 : ℤ)).toNat

end

end A110006.P5526033503692058386

noncomputable section

/-- A110006: a(n) = n-F(F(n)) where F(x)=A120613(x)=floor(phi*floor(x/phi)) and phi=(1+sqrt(5))/2.

Offset 1, canonical program `A110006.P5526033503692058386`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110006 (n : ℕ) : ℤ :=
  A110006.P5526033503692058386.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110006.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110184.P13079875143077863507

`A001109(n)+2*A110127(n)`
-/

namespace A110184.P13079875143077863507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 n + 2 * A110127 n

end

end A110184.P13079875143077863507

noncomputable section

/-- A110184: Number of (1,1)-steps on the lines y=x, y=x+1 and y=x-1 in all Delannoy paths of length n.

Offset 0, canonical program `A110184.P13079875143077863507`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. -/
def A110184 (n : ℕ) : ℤ :=
  A110184.P13079875143077863507.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. -/
def A110184.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110226.P12561086171439548655

`∑[record[A101637(n+1)*n+1]]`
-/

namespace A110226.P12561086171439548655
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101637 (n + 1) * (n : ℤ) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110226.P12561086171439548655

noncomputable section

/-- A110226: 1 + sum of first n 4-almost primes.

Offset 0, canonical program `A110226.P12561086171439548655`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110226 (n : ℕ) : ℤ :=
  A110226.P12561086171439548655.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110226.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110228.P56886554202489931

`lt[1, A082299(n+1)*A101637(n+1)]+1`
-/

namespace A110228.P56886554202489931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082299 (n + 1) * A101637 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A110228.P56886554202489931

noncomputable section

/-- A110228: 4-almost primes p * q * r * s not relatively prime to p + q + r + s.

Offset 1, canonical program `A110228.P56886554202489931`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1783 terms. -/
def A110228 (n : ℕ) : ℤ :=
  (A110228.P56886554202489931.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1783 terms. -/
def A110228.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110321.P11224065943009073344

`A007318(n)*A052585(row(n)-col(n))`
-/

namespace A110321.P11224065943009073344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A052585 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A110321.P11224065943009073344

noncomputable section

/-- A110321: A Jacobsthal number related number triangle.

Offset 0, canonical program `A110321.P11224065943009073344`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1891 terms. -/
def A110321 (n : ℕ) : ℤ :=
  A110321.P11224065943009073344.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1891 terms. -/
def A110321.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110382.P6591527354739509776

`10*a(floor((n+1)/2)-1)+A000120(n+1)` with `a(0)=1`
-/

namespace A110382.P6591527354739509776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat + A000120 (n + 1)

end

end A110382.P6591527354739509776

noncomputable section

/-- A110382: Numbers which are sum of distinct unary numbers (containing only ones), i.e., numbers which are sum of distinct numbers of the form (10^k - 1)/9.

Offset 1, canonical program `A110382.P6591527354739509776`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110382 (n : ℕ) : ℤ :=
  A110382.P6591527354739509776.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110382.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110436.P5138722982715240081

`floor(A054432(2*n+3)/A000079(n+1))`
-/

namespace A110436.P5138722982715240081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A054432 (2 * n + 3) : ℚ) / (A000079 (n + 1) : ℚ)⌋

end

end A110436.P5138722982715240081

noncomputable section

/-- A110436: A weighted sum of Jacobi function values.

Offset 1, canonical program `A110436.P5138722982715240081`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A110436 (n : ℕ) : ℤ :=
  A110436.P5138722982715240081.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A110436.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110485.P11135789409240485846

`A110001(xor(1, n)+1)`
-/

namespace A110485.P11135789409240485846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110001 (Nat.xor 1 n + 1)

end

end A110485.P11135789409240485846

noncomputable section

/-- A110485: n^2 followed by n followed by n^4 followed by n^3.

Offset 1, canonical program `A110485.P11135789409240485846`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110485 (n : ℕ) : ℤ :=
  A110485.P11135789409240485846.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110485.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110535.P7686816047522917521

`ceil(A089072(n+1)/A075363(n+1))`
-/

namespace A110535.P7686816047522917521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A089072 (n + 1) : ℚ) / (A075363 (n + 1) : ℚ)⌉

end

end A110535.P7686816047522917521

noncomputable section

/-- A110535: Triangle formed from ceiling(k^n/n^k).

Offset 0, canonical program `A110535.P7686816047522917521`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1652 terms. -/
def A110535 (n : ℕ) : ℤ :=
  A110535.P7686816047522917521.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1652 terms. -/
def A110535.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110552.P17093704478189528423

`A097805(n+1)+A097805(n)*A137688(n)`
-/

namespace A110552.P17093704478189528423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (n + 1) + A097805 n * A137688 n

end

end A110552.P17093704478189528423

noncomputable section

/-- A110552: A triangular array related to A077028 and distributing the values of A007582.

Offset 1, canonical program `A110552.P17093704478189528423`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. -/
def A110552 (n : ℕ) : ℤ :=
  A110552.P17093704478189528423.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. -/
def A110552.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110555.P13250314358823884929

`A033999(A002262(n))*A071919(n)`
-/

namespace A110555.P13250314358823884929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002262 n).toNat * A071919 n

end

end A110555.P13250314358823884929

noncomputable section

/-- A110555: Triangle of partial sums of alternating binomial coefficients: T(n, k) = Sum_{j=0..k} binomial(n, j)*(-1)^j, for n >= 0, 0 <= k <= n.

Offset 0, canonical program `A110555.P13250314358823884929`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110555 (n : ℕ) : ℤ :=
  A110555.P13250314358823884929.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110555.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110560.P3912990218243023519

`A090585(A131055(n+1))`
-/

namespace A110560.P3912990218243023519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090585 (A131055 (n + 1)).toNat

end

end A110560.P3912990218243023519

noncomputable section

/-- A110560: Numerators of T(n+1)/n! reduced to lowest terms, where T(n) are the triangular numbers A000217.

Offset 0, canonical program `A110560.P3912990218243023519`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110560 (n : ℕ) : ℤ :=
  A110560.P3912990218243023519.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110560.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110602.P5511609513092958212

`eq[2, ∑{e}[A007090(n), #]]`
-/

namespace A110602.P5511609513092958212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A110602.P5511609513092958212

noncomputable section

/-- A110602: Numbers n whose base 4 representations, interpreted as base 10 integers, are semiprimes.

Offset 1, canonical program `A110602.P5511609513092958212`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 828 terms. -/
def A110602 (n : ℕ) : ℤ :=
  (A110602.P5511609513092958212.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 828 terms. -/
def A110602.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110603.P11415736149408068389

`eq[2, A001222(A007091(1+n))]+1`
-/

namespace A110603.P11415736149408068389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007091 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A110603.P11415736149408068389

noncomputable section

/-- A110603: Numbers n whose base 5 representations, interpreted as base 10 integers, are semiprimes.

Offset 1, canonical program `A110603.P11415736149408068389`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 663 terms. -/
def A110603 (n : ℕ) : ℤ :=
  (A110603.P11415736149408068389.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 663 terms. -/
def A110603.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110671.P14702464879593556510

`∑[A110670(n)]`
-/

namespace A110671.P14702464879593556510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110670 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110671.P14702464879593556510

noncomputable section

/-- A110671: Sequence is {a(6,n)}, where a(m,n) is defined at sequence A110665.

Offset 0, canonical program `A110671.P14702464879593556510`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110671 (n : ℕ) : ℤ :=
  A110671.P14702464879593556510.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110671.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110769.P10652015305062646144

`A093445(A038722(1+n))`
-/

namespace A110769.P10652015305062646144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093445 (A038722 (1 + n)).toNat

end

end A110769.P10652015305062646144

noncomputable section

/-- A110769: The r-th term of the n-th row of the following triangle contains sum of r successive numbers in decreasing order beginning from T(n)-T(r-1) where T(n) is the n-th triangular number. 1 3 3 6 9 6 10 17 18 10 15 27 33 30 15 ... Sequence contains the triangle by rows.

Offset 1, canonical program `A110769.P10652015305062646144`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A110769 (n : ℕ) : ℤ :=
  A110769.P10652015305062646144.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A110769.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075326.P6416656601313117773

`(10*n)%A297469(n)`
-/

namespace A075326.P6416656601313117773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (10 * n : ℤ) (A297469 n)

end

end A075326.P6416656601313117773

noncomputable section

/-- A075326: Anti-Fibonacci numbers: start with a(0) = 0, and extend by the rule that the next term is the sum of the two smallest numbers that are not in the sequence nor were used to form an earlier sum.

Offset 0, canonical program `A075326.P6416656601313117773`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075326 (n : ℕ) : ℤ :=
  A075326.P6416656601313117773.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075326.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075437.P10657013221455466057

`A070887(∑[A267708(n)])*A267708(n)`
-/

namespace A075437.P10657013221455466057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267708 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070887 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A267708 n

end

end A075437.P10657013221455466057

noncomputable section

/-- A075437: Triangle read by rows giving successive iterations of the Rule 110 elementary cellular automaton starting with a single black (1) cell where row n is of length 2n+1.

Offset 0, canonical program `A075437.P10657013221455466057`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075437 (n : ℕ) : ℤ :=
  A075437.P10657013221455466057.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075437.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075704.P3489623955875780024

`p?[A110801(n+1)]`
-/

namespace A075704.P3489623955875780024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A075704.P3489623955875780024

noncomputable section

/-- A075704: p and 12*p+1 are both primes.

Offset 0, canonical program `A075704.P3489623955875780024`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 956 terms. -/
def A075704 (n : ℕ) : ℤ :=
  A075704.P3489623955875780024.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 956 terms. -/
def A075704.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076150.P17154060652409901030

`lt[10, A013632(n)]+1`
-/

namespace A076150.P17154060652409901030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A076150.P17154060652409901030

noncomputable section

/-- A076150: Start of 10 consecutive composite numbers.

Offset 1, canonical program `A076150.P17154060652409901030`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1974 terms. -/
def A076150 (n : ℕ) : ℤ :=
  (A076150.P17154060652409901030.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1974 terms. -/
def A076150.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076167.P1925826582817303362

`p?[A036301(n+1)]`
-/

namespace A076167.P1925826582817303362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A076167.P1925826582817303362

noncomputable section

/-- A076167: Primes p such that sum of even digits of p equals sum of odd digits of p.

Offset 1, canonical program `A076167.P1925826582817303362`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 766 terms. -/
def A076167 (n : ℕ) : ℤ :=
  A076167.P1925826582817303362.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 766 terms. -/
def A076167.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076355.P15231804744908893617

`(A140840(n+1)-11)/210`
-/

namespace A076355.P15231804744908893617
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140840 (n + 1) - 11 : ℚ) / 210

end

end A076355.P15231804744908893617

noncomputable section

/-- A076355: Numbers n such that 210*n + 11 is prime.

Offset 1, canonical program `A076355.P15231804744908893617`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A140840, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076355 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A076355.P15231804744908893617.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A140840, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076355.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A076571.P12176485452125884622

`A119502(n)*A143409(A061579(n))`
-/

namespace A076571.P12176485452125884622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119502 n * A143409 (A061579 n).toNat

end

end A076571.P12176485452125884622

noncomputable section

/-- A076571: Binomial triangle based on factorials.

Offset 0, canonical program `A076571.P12176485452125884622`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. -/
def A076571 (n : ℕ) : ℤ :=
  A076571.P12176485452125884622.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. -/
def A076571.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076763.P7586696728486630368

`∩[A294277(n+1)+1, A294278(n+1)]`
-/

namespace A076763.P7586696728486630368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294277 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294278 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A076763.P7586696728486630368

noncomputable section

/-- A076763: 1-apexes of omega: numbers n such that omega(n-1) < omega(n) > omega(n+1), where omega(m) = the number of distinct prime factors of m.

Offset 1, canonical program `A076763.P7586696728486630368`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6813 terms. -/
def A076763 (n : ℕ) : ℤ :=
  (A076763.P7586696728486630368.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6813 terms. -/
def A076763.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076764.P2673609182765345381

`∩[A322840(n+1)+1, A322840(n+1)]`
-/

namespace A076764.P2673609182765345381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322840 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322840 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A076764.P2673609182765345381

noncomputable section

/-- A076764: n such that Omega(n-1) < Omega(n) < Omega(n+1), where Omega(m) = the number of prime factors of m, counting multiplicity.

Offset 1, canonical program `A076764.P2673609182765345381`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1367 terms. -/
def A076764 (n : ℕ) : ℤ :=
  (A076764.P2673609182765345381.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1367 terms. -/
def A076764.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077542.P10484935026448224365

`record[A175856(n+1)/A130321(n)]`
-/

namespace A077542.P10484935026448224365
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175856 (n + 1) : ℚ) / (A130321 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077542.P10484935026448224365

noncomputable section

/-- A077542: Least number of terms required in the product (k+1)*(k+2)*... to make it a multiple of the product of next n numbers, where k = n*(n+1)/2.

Offset 1, canonical program `A077542.P10484935026448224365`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. -/
def A077542 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A077542.P10484935026448224365.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. -/
def A077542.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A077767.P13635593134705149289

`Δ[A348195(1+n)]`
-/

namespace A077767.P13635593134705149289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348195 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077767.P13635593134705149289

noncomputable section

/-- A077767: Number of primes of form 4k+3 between n^2 and (n+1)^2.

Offset 1, canonical program `A077767.P13635593134705149289`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A077767 (n : ℕ) : ℤ :=
  A077767.P13635593134705149289.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A077767.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A078643.P15551770542448101721

`A059389(comp[∑[n-1]]-char[1])`
-/

namespace A078643.P15551770542448101721
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059389 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n - (if ∃ j, f3 j = n then 1 else 0))

end

end A078643.P15551770542448101721

noncomputable section

/-- A078643: Numbers with exactly one representation as the sum of two Fibonacci numbers.

Offset 1, canonical program `A078643.P15551770542448101721`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9861 terms. -/
def A078643 (n : ℕ) : ℤ :=
  A078643.P15551770542448101721.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9861 terms. -/
def A078643.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079251.P10366369306939895838

`∑[A166517(A048298(A006068(n)))]`
-/

namespace A079251.P10366369306939895838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 (A048298 (A006068 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079251.P10366369306939895838

noncomputable section

/-- A079251: Complement of A079000.

Offset 1, canonical program `A079251.P10366369306939895838`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. -/
def A079251 (n : ℕ) : ℤ :=
  A079251.P10366369306939895838.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. -/
def A079251.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079253.P15242631493155660978

`A079000(1+n)-1`
-/

namespace A079253.P15242631493155660978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (1 + n) - 1

end

end A079253.P15242631493155660978

noncomputable section

/-- A079253: a(n) is taken to be the smallest positive integer greater than a(n-1) which is consistent with the condition "n is a member of the sequence if and only if a(n) is even".

Offset 0, canonical program `A079253.P15242631493155660978`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079253 (n : ℕ) : ℤ :=
  A079253.P15242631493155660978.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079253.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079259.P2631864347333458662

`∑[(char[A283965(1+n)]+1)²]`
-/

namespace A079259.P2631864347333458662
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283965 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079259.P2631864347333458662

noncomputable section

/-- A079259: a(n) is taken to be the smallest positive integer greater than a(n-1) such that the condition "n is in the sequence if and only if a(n) and a(n+1) are both odd" can be satisfied.

Offset 1, canonical program `A079259.P2631864347333458662`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079259 (n : ℕ) : ℤ :=
  (A079259.P2631864347333458662.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079259.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079551.P1605593596487844367

`∑[char[A000040(n+1)]*A274010(n)]`
-/

namespace A079551.P1605593596487844367
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A274010 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079551.P1605593596487844367

noncomputable section

/-- A079551: a(n) = Sum_{primes p <= n} d(p-1), where d() = A000005.

Offset 0, canonical program `A079551.P1605593596487844367`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079551 (n : ℕ) : ℤ :=
  A079551.P1605593596487844367.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079551.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079662.P8062691922964598358

`A118430(n)+A005314(n+1)`
-/

namespace A079662.P8062691922964598358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118430 n + A005314 (n + 1)

end

end A079662.P8062691922964598358

noncomputable section

/-- A079662: a(n) = the number of occurrences of 1 in all compositions of n without 2's = # of occurrences of the integer k in compositions of n+k-1 without 2's (k > 2).

Offset 1, canonical program `A079662.P8062691922964598358`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 402 terms. -/
def A079662 (n : ℕ) : ℤ :=
  A079662.P8062691922964598358.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 402 terms. -/
def A079662.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A079952.P4380485692026145180

`A055679(p?[xor(1, n)]-1)`
-/

namespace A079952.P4380485692026145180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055679 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) - 1)

end

end A079952.P4380485692026145180

noncomputable section

/-- A079952: Number of primes less than prime(n)/2.

Offset 1, canonical program `A079952.P4380485692026145180`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 554 terms. -/
def A079952 (n : ℕ) : ℤ :=
  A079952.P4380485692026145180.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 554 terms. -/
def A079952.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080037.P7803047585790766488

`A049068(n+1)-A240025(n)`
-/

namespace A080037.P7803047585790766488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049068 (n + 1) - A240025 n

end

end A080037.P7803047585790766488

noncomputable section

/-- A080037: a(0)=2; for n > 0, a(n) = n + floor(sqrt(4n-3)) + 2.

Offset 0, canonical program `A080037.P7803047585790766488`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080037 (n : ℕ) : ℤ :=
  A080037.P7803047585790766488.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080037.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080076.P7647134114525430828

`p?[A080075(n+1)]`
-/

namespace A080076.P7647134114525430828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080076.P7647134114525430828

noncomputable section

/-- A080076: Proth primes: primes of the form k*2^m + 1 with odd k < 2^m, m >= 1.

Offset 1, canonical program `A080076.P7647134114525430828`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 249 terms. -/
def A080076 (n : ℕ) : ℤ :=
  A080076.P7647134114525430828.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 249 terms. -/
def A080076.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080086.P10803025907538498928

`A276376(n)+a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A080086.P10803025907538498928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A276376 n + a (n - 1)

end

end A080086.P10803025907538498928

noncomputable section

/-- A080086: Number of factors of 3 in the factorial of the n-th prime, counted with multiplicity.

Offset 1, canonical program `A080086.P10803025907538498928`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080086 (n : ℕ) : ℤ :=
  A080086.P10803025907538498928.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080086.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080236.P11120207343015903809

`2*A080233(n)-A302764(n+1)`
-/

namespace A080236.P11120207343015903809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080233 n - A302764 (n + 1)

end

end A080236.P11120207343015903809

noncomputable section

/-- A080236: Triangle of differences of consecutive pairs of row elements of triangle A080233.

Offset 0, canonical program `A080236.P11120207343015903809`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080236 (n : ℕ) : ℤ :=
  A080236.P11120207343015903809.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080236.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080308.P11228319071732552119

`eq[1, A305436(2*(n+1))]+1`
-/

namespace A080308.P11228319071732552119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305436 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080308.P11228319071732552119

noncomputable section

/-- A080308: Non-multiples of Fermat numbers 2^(2^n)+1.

Offset 1, canonical program `A080308.P11228319071732552119`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080308 (n : ℕ) : ℤ :=
  (A080308.P11228319071732552119.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080308.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080426.P3949291038634264302

`or(1, A026465(n+1))`
-/

namespace A080426.P3949291038634264302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A026465 (n + 1))

end

end A080426.P3949291038634264302

noncomputable section

/-- A080426: a(1)=1, a(2)=3; all terms are either 1 or 3; each run of 3's is followed by a run of two 1's; and a(n) is the length of the n-th run of 3's.

Offset 1, canonical program `A080426.P3949291038634264302`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080426 (n : ℕ) : ℤ :=
  A080426.P3949291038634264302.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080426.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080722.P13409397924054965325

`A006166(n-A057427(n))+n`
-/

namespace A080722.P13409397924054965325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006166 ((n : ℤ) - A057427 n).toNat + (n : ℤ)

end

end A080722.P13409397924054965325

noncomputable section

/-- A080722: a(0) = 0; for n > 0, a(n) is taken to be the smallest positive integer greater than a(n-1) which is consistent with the condition "n is a term of the sequence if and only if a(n) == 1 (mod 3)".

Offset 0, canonical program `A080722.P13409397924054965325`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080722 (n : ℕ) : ℤ :=
  A080722.P13409397924054965325.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A080722.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081134.P5939115943637325282

`n+1-A006166(n+1)`
-/

namespace A081134.P5939115943637325282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A006166 (n + 1)

end

end A081134.P5939115943637325282

noncomputable section

/-- A081134: Distance to nearest power of 3.

Offset 1, canonical program `A081134.P5939115943637325282`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A006166, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A081134 (n : ℕ) : ℤ :=
  A081134.P5939115943637325282.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A006166, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A081134.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A081288.P4176146987399022176

`A072643(2*A081290(n))`
-/

namespace A081288.P4176146987399022176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 (2 * A081290 n).toNat

end

end A081288.P4176146987399022176

noncomputable section

/-- A081288: a(n) is the minimal i such that A000108(i) > n.

Offset 0, canonical program `A081288.P4176146987399022176`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A081288 (n : ℕ) : ℤ :=
  A081288.P4176146987399022176.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A081288.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081988.P13950426844741901832

`eq[1, A001065(A007954(n)+1)]`
-/

namespace A081988.P13950426844741901832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081988.P13950426844741901832

noncomputable section

/-- A081988: Product of digits + 1 is a prime.

Offset 1, canonical program `A081988.P13950426844741901832`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3124 terms. -/
def A081988 (n : ℕ) : ℤ :=
  (A081988.P13950426844741901832.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3124 terms. -/
def A081988.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A081989.P12347566630486416426

`eq[0, A267866(A007954(n))]`
-/

namespace A081989.P12347566630486416426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267866 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081989.P12347566630486416426

noncomputable section

/-- A081989: Numbers k such that 1 + product of digits of k is a square greater than 1.

Offset 1, canonical program `A081989.P12347566630486416426`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 998 terms. -/
def A081989 (n : ℕ) : ℤ :=
  (A081989.P12347566630486416426.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 998 terms. -/
def A081989.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082498.P4125374070918318573

`A106345(A010078(2+n)-1)`
-/

namespace A082498.P4125374070918318573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106345 (A010078 (2 + n) - 1).toNat

end

end A082498.P4125374070918318573

noncomputable section

/-- A082498: a(0)=0, a(1)=1, a(2n)=a(n), a(2n+1)=a(n)+a(n-1).

Offset 0, canonical program `A082498.P4125374070918318573`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A082498 (n : ℕ) : ℤ :=
  A082498.P4125374070918318573.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A082498.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A082649.P1838193265575278355

`A156308(A038722(1+n))*A262616(n)`
-/

namespace A082649.P1838193265575278355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156308 (A038722 (1 + n)).toNat * A262616 n

end

end A082649.P1838193265575278355

noncomputable section

/-- A082649: Triangle of coefficients in expansion of sinh^2(n*x) in powers of sinh(x).

Offset 1, canonical program `A082649.P1838193265575278355`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8814 terms. -/
def A082649 (n : ℕ) : ℤ :=
  A082649.P1838193265575278355.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8814 terms. -/
def A082649.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083094.P9155610752686370673

`2*A074939(n)`
-/

namespace A083094.P9155610752686370673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A074939 n

end

end A083094.P9155610752686370673

noncomputable section

/-- A083094: Numbers k such that Sum_{j=0..k} (binomial(k,j) mod 3) is odd.

Offset 1, canonical program `A083094.P9155610752686370673`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A074939, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083094 (n : ℕ) : ℤ :=
  A083094.P9155610752686370673.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A074939, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083094.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A083097.P13791379161997685885

`A074939(n)/2`
-/

namespace A083097.P13791379161997685885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074939 n : ℚ) / 2

end

end A083097.P13791379161997685885

noncomputable section

/-- A083097: a(n) = A083096(n)/6.

Offset 1, canonical program `A083097.P13791379161997685885`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A074939, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083097 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A083097.P13791379161997685885.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A074939, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A083097.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A083716.P2755060906059376070

`floor(A136548(n+2)/A006530(n+1))`
-/

namespace A083716.P2755060906059376070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A136548 (n + 2) : ℚ) / (A006530 (n + 1) : ℚ)⌋

end

end A083716.P2755060906059376070

noncomputable section

/-- A083716: a(n) = integer part of (greatest prime <= n)/(greatest prime factor of n); a(1) = 1.

Offset 1, canonical program `A083716.P2755060906059376070`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4999 terms. -/
def A083716 (n : ℕ) : ℤ :=
  A083716.P2755060906059376070.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4999 terms. -/
def A083716.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083866.P1354389941836142156

`eq[0, A323908(n)]`
-/

namespace A083866.P1354389941836142156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323908 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A083866.P1354389941836142156

noncomputable section

/-- A083866: Positions of zeros in Per Nørgård's infinity sequence (A004718).

Offset 0, canonical program `A083866.P1354389941836142156`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5227 terms. -/
def A083866 (n : ℕ) : ℤ :=
  (A083866.P1354389941836142156.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5227 terms. -/
def A083866.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084075.P12702547969313597553

`A084078(1+n)/2`
-/

namespace A084075.P12702547969313597553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084078 (1 + n) : ℚ) / 2

end

end A084075.P12702547969313597553

noncomputable section

/-- A084075: Length of list created by n substitutions k -> Range( -abs(k+1), abs(k-1), 2) starting with {1}.

Offset 0, canonical program `A084075.P12702547969313597553`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 197 terms. -/
def A084075 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A084075.P12702547969313597553.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 197 terms. -/
def A084075.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084176.P7826877778170467656

`record[A059389(n+1)%A108035(n+1)]`
-/

namespace A084176.P7826877778170467656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059389 (n + 1)) (A108035 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A084176.P7826877778170467656

noncomputable section

/-- A084176: Sums of two Fibonacci numbers (allowing 0 as a summand).

Offset 1, canonical program `A084176.P7826877778170467656`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9723 terms. -/
def A084176 (n : ℕ) : ℤ :=
  A084176.P7826877778170467656.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9723 terms. -/
def A084176.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084368.P13468740036220326377

`eq[0, A085975(1+n)]+1`
-/

namespace A084368.P13468740036220326377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085975 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A084368.P13468740036220326377

noncomputable section

/-- A084368: Numbers k such that prime(k) does not contain the digit 1.

Offset 1, canonical program `A084368.P13468740036220326377`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4675 terms. -/
def A084368 (n : ℕ) : ℤ :=
  (A084368.P13468740036220326377.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4675 terms. -/
def A084368.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084400.P13046145720619798035

`record[n*A302777(n+1)+1]`
-/

namespace A084400.P13046145720619798035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A302777 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A084400.P13046145720619798035

noncomputable section

/-- A084400: a(1) = 1; for n>1, a(n) = smallest number that does not divide the product of all previous terms.

Offset 1, canonical program `A084400.P13046145720619798035`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6607 terms. -/
def A084400 (n : ℕ) : ℤ :=
  A084400.P13046145720619798035.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6607 terms. -/
def A084400.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084416.P5743035901092531329

`A084417(∑[char[∑[n]]]²-n)`
-/

namespace A084416.P5743035901092531329
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084417 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A084416.P5743035901092531329

noncomputable section

/-- A084416: Triangle read by rows: T(n,k) = Sum_{i=k..n} i!*Stirling2(n,i), n >= 1, 1 <= k <= n.

Offset 1, canonical program `A084416.P5743035901092531329`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2080 terms. -/
def A084416 (n : ℕ) : ℤ :=
  A084416.P5743035901092531329.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2080 terms. -/
def A084416.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084471.P9683436322160393130

`A088697(1+n)-A124108(A035327(n+1))`
-/

namespace A084471.P9683436322160393130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088697 (1 + n) - A124108 (A035327 (n + 1)).toNat

end

end A084471.P9683436322160393130

noncomputable section

/-- A084471: Change 0 to 00 in binary representation of n.

Offset 1, canonical program `A084471.P9683436322160393130`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A084471 (n : ℕ) : ℤ :=
  A084471.P9683436322160393130.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A084471.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084841.P14712040274349294301

`runs[A005145(A005100(n+1))]`
-/

namespace A084841.P14712040274349294301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005145 (A005100 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A084841.P14712040274349294301

noncomputable section

/-- A084841: Write the numbers 1, 2, ... in a triangle with n terms in the n-th row; a(n) = number of deficient integers in n-th row.

Offset 1, canonical program `A084841.P14712040274349294301`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. -/
def A084841 (n : ℕ) : ℤ :=
  (A084841.P14712040274349294301.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. -/
def A084841.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084916.P17538053219360215237

`eq[1, char[A120865(n+1)]]`
-/

namespace A084916.P17538053219360215237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120865 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A084916.P17538053219360215237

noncomputable section

/-- A084916: Positive numbers of the form k = x^2 - 3*y^2.

Offset 1, canonical program `A084916.P17538053219360215237`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1315 terms. -/
def A084916 (n : ℕ) : ℤ :=
  (A084916.P17538053219360215237.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1315 terms. -/
def A084916.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084950.P11041438467242688939

`A011973(n)²*A082375(n)!`
-/

namespace A084950.P11041438467242688939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011973 n ^ 2 * (Nat.factorial (A082375 n).toNat : ℤ)

end

end A084950.P11041438467242688939

noncomputable section

/-- A084950: Array of coefficients of denominator polynomials of the n-th approximation of the continued fraction x/(1+x/(2+x/(3+..., related to Laguerre polynomial coefficients.

Offset 0, canonical program `A084950.P11041438467242688939`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1260 terms. -/
def A084950 (n : ℕ) : ℤ :=
  A084950.P11041438467242688939.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1260 terms. -/
def A084950.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085238.P1483515972947616747

`val(A006899(n+1), or(2, A085239(n+1)))`
-/

namespace A085238.P1483515972947616747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A006899 (n + 1)).toNat (Int.lor 2 (A085239 (n + 1))).toNat

end

end A085238.P1483515972947616747

noncomputable section

/-- A085238: Sort the numbers 2^i and 3^j. Then a(n) is the exponent of the n-th term.

Offset 1, canonical program `A085238.P1483515972947616747`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 542 terms. -/
def A085238 (n : ℕ) : ℤ :=
  (A085238.P1483515972947616747.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 542 terms. -/
def A085238.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085241.P3423153488941981480

`A085242(n+2)-A085242(n+1)`
-/

namespace A085241.P3423153488941981480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085242 (n + 2) - A085242 (n + 1)

end

end A085241.P3423153488941981480

noncomputable section

/-- A085241: a(n) = A085239(n+1) - A085239(n).

Offset 1, canonical program `A085241.P3423153488941981480`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A085241 (n : ℕ) : ℤ :=
  A085241.P3423153488941981480.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A085241.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085769.P15824904913732760678

`A253638(n+1)+A027870(n+1)`
-/

namespace A085769.P15824904913732760678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253638 (n + 1) + A027870 (n + 1)

end

end A085769.P15824904913732760678

noncomputable section

/-- A085769: Total number of zeros in the decimal expansions of 2^n and 5^n.

Offset 1, canonical program `A085769.P15824904913732760678`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A085769 (n : ℕ) : ℤ :=
  A085769.P15824904913732760678.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A085769.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A085982.P15034443967157609974

`∑{digits}[A000040(n+1), A253638(#)]`
-/

namespace A085982.P15034443967157609974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A253638 x).sum

end

end A085982.P15034443967157609974

noncomputable section

/-- A085982: Number of 8's in decimal expansion of prime(n).

Offset 1, canonical program `A085982.P15034443967157609974`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085982 (n : ℕ) : ℤ :=
  A085982.P15034443967157609974.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A085982.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086096.P6781603370646093491

`lt[2, A105700(A000120(n))*A105700(n)]`
-/

namespace A086096.P6781603370646093491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A000120 n).toNat * A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A086096.P6781603370646093491

noncomputable section

/-- A086096: Semiprimes with a semiprime number of 1's in their binary representation.

Offset 1, canonical program `A086096.P6781603370646093491`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1045 terms. -/
def A086096 (n : ℕ) : ℤ :=
  (A086096.P6781603370646093491.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1045 terms. -/
def A086096.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086246.P7157768835649708098

`A168049(C(2, n)+n)`
-/

namespace A086246.P7157768835649708098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168049 (Nat.choose 2 n + n)

end

end A086246.P7157768835649708098

noncomputable section

/-- A086246: Expansion of (1 + x - sqrt(1 - 2*x - 3*x^2)) / 2 in powers of x.

Offset 0, canonical program `A086246.P7157768835649708098`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 219 terms. -/
def A086246 (n : ℕ) : ℤ :=
  A086246.P7157768835649708098.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 219 terms. -/
def A086246.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A086398.P7357814214744844564

`A284753(n+1)-1`
-/

namespace A086398.P7357814214744844564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284753 (n + 1) - 1

end

end A086398.P7357814214744844564

noncomputable section

/-- A086398: a(1)=1; a(n)=a(n-1)+2 if n is in the sequence; a(n)=a(n-1)+2 if n and (n-1) are not in the sequence; a(n)=a(n-1)+4 if n is not in the sequence but (n-1) is in the sequence.

Offset 1, canonical program `A086398.P7357814214744844564`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A284753, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A086398 (n : ℕ) : ℤ :=
  A086398.P7357814214744844564.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A284753, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A086398.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A086670.P715310048333815188

`A286015(n+1)-A000593(n+1)`
-/

namespace A086670.P715310048333815188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286015 (n + 1) - A000593 (n + 1)

end

end A086670.P715310048333815188

noncomputable section

/-- A086670: Sum of floor(d/2) where d is a divisor of n.

Offset 1, canonical program `A086670.P715310048333815188`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A286015, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A086670 (n : ℕ) : ℤ :=
  A086670.P715310048333815188.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A286015, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A086670.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A086764.P3817544697028132486

`A068106(n)/A233543(n)`
-/

namespace A086764.P3817544697028132486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068106 n : ℚ) / (A233543 n : ℚ)

end

end A086764.P3817544697028132486

noncomputable section

/-- A086764: Triangle T(n, k), read by row, related to Euler's difference table A068106 (divide column k of A068106 by k!).

Offset 0, canonical program `A086764.P3817544697028132486`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2543 terms. -/
def A086764 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A086764.P3817544697028132486.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2543 terms. -/
def A086764.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087469.P6856193176695260017

`A135711(n+1)%(A300154(n+1)+1)`
-/

namespace A087469.P6856193176695260017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135711 (n + 1)) (A300154 (n + 1) + 1)

end

end A087469.P6856193176695260017

noncomputable section

/-- A087469: a(n) = number of the row (counting from initial row 0) of the array R in A087468 that contains n.

Offset 1, canonical program `A087469.P6856193176695260017`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A087469 (n : ℕ) : ℤ :=
  A087469.P6856193176695260017.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A087469.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A087809.P10650941775456812475

`A047098(n)+A321957(n)/2`
-/

namespace A087809.P10650941775456812475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047098 n : ℚ) + (A321957 n : ℚ) / 2

end

end A087809.P10650941775456812475

noncomputable section

/-- A087809: Number of triangulations (by Euclidean triangles) having 3+3n vertices of a triangle with each side subdivided by n additional points.

Offset 0, canonical program `A087809.P10650941775456812475`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. -/
def A087809 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A087809.P10650941775456812475.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. -/
def A087809.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088026.P192637538877465575

`A206703(C(2*n+1, 2)+n)`
-/

namespace A088026.P192637538877465575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206703 (Nat.choose (2 * n + 1) 2 + n)

end

end A088026.P192637538877465575

noncomputable section

/-- A088026: Number of "sets of even lists" for even n, cf. A000262.

Offset 0, canonical program `A088026.P192637538877465575`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A206703, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A088026 (n : ℕ) : ℤ :=
  A088026.P192637538877465575.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A206703, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A088026.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A088033.P4823212740709942347

`A088034(n+1)²`
-/

namespace A088033.P4823212740709942347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088034 (n + 1) ^ 2

end

end A088033.P4823212740709942347

noncomputable section

/-- A088033: Even squares k such that k-1 is divisible by a square > 1.

Offset 1, canonical program `A088033.P4823212740709942347`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A088034, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A088033 (n : ℕ) : ℤ :=
  A088033.P4823212740709942347.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A088034, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A088033.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A088517.P6831708866838311153

`A001462(n+2)-A001462(n+1)`
-/

namespace A088517.P6831708866838311153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (n + 2) - A001462 (n + 1)

end

end A088517.P6831708866838311153

noncomputable section

/-- A088517: First differences of Golomb's sequence.

Offset 1, canonical program `A088517.P6831708866838311153`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088517 (n : ℕ) : ℤ :=
  A088517.P6831708866838311153.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A088517.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A088526.P8703883917156406737

`A061017(n+1)-A000720(n+1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A088526.P8703883917156406737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061017 (n + 1) - A000720 (n + 1) - 1

end

end A088526.P8703883917156406737

noncomputable section

/-- A088526: a(n) = A061017(n) - pi(n) - 1.

Offset 1, canonical program `A088526.P8703883917156406737`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A061017, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A088526 (n : ℕ) : ℤ :=
  A088526.P8703883917156406737.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A061017, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A088526.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A089398.P14975224840772739470

`A000120(A103530(n+3)-1)`
-/

namespace A089398.P14975224840772739470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A103530 (n + 3) - 1).toNat

end

end A089398.P14975224840772739470

noncomputable section

/-- A089398: a(n) = n-th column sum of binary digits of k*2^(k-1), where summation is over k>=1, without carrying between columns.

Offset 1, canonical program `A089398.P14975224840772739470`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A089398 (n : ℕ) : ℤ :=
  A089398.P14975224840772739470.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A089398.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089443.P3212227870292618403

`p?[A110801(n+1)-1]`
-/

namespace A089443.P3212227870292618403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110801 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A089443.P3212227870292618403

noncomputable section

/-- A089443: Primes p such that 12*p + 13 is prime.

Offset 1, canonical program `A089443.P3212227870292618403`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 999 terms. -/
def A089443 (n : ℕ) : ℤ :=
  A089443.P3212227870292618403.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 999 terms. -/
def A089443.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089721.P6798565344662168487

`∩[A042992(n+1), A327752(n+1)]`
-/

namespace A089721.P6798565344662168487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042992 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A089721.P6798565344662168487

noncomputable section

/-- A089721: Primes ending in 1 such that floor(p/7) ends in a digit > 3.

Offset 1, canonical program `A089721.P6798565344662168487`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2493 terms. -/
def A089721 (n : ℕ) : ℤ :=
  (A089721.P6798565344662168487.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2493 terms. -/
def A089721.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089960.P1978568559231808263

`∩[A003233(n+1), A247425(n+1)]`
-/

namespace A089960.P1978568559231808263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A089960.P1978568559231808263

noncomputable section

/-- A089960: Positions in A089959 where 4 occurs.

Offset 1, canonical program `A089960.P1978568559231808263`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6180 terms. -/
def A089960 (n : ℕ) : ℤ :=
  (A089960.P1978568559231808263.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6180 terms. -/
def A089960.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090634.P4273808198060522228

`A131135(n+1)/2`
-/

namespace A090634.P4273808198060522228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131135 (n + 1) : ℚ) / 2

end

end A090634.P4273808198060522228

noncomputable section

/-- A090634: Start with the sequence [1, 1/2, 1/3, ..., 1/n]; form new sequence of n-1 terms by taking averages of successive terms; repeat until reach a single number F(n); a(n) = denominator of F(n).

Offset 1, canonical program `A090634.P4273808198060522228`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A131135, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A090634 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A090634.P4273808198060522228.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A131135, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A090634.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A090648.P4535664779753439945

`A002450(n)/A177735(n)`
-/

namespace A090648.P4535664779753439945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002450 n : ℚ) / (A177735 n : ℚ)

end

end A090648.P4535664779753439945

noncomputable section

/-- A090648: a(n)=2*(4^n-1)/denominator(B(2n)) where B(k) denotes the k-th Bernoulli number.

Offset 0, canonical program `A090648.P4535664779753439945`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A090648 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A090648.P4535664779753439945.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A090648.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090711.P15665086847025601828

`p?[A031216(n+1)]`
-/

namespace A090711.P15665086847025601828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031216 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A090711.P15665086847025601828

noncomputable section

/-- A090711: Primes whose base-11 expansion is a (valid) decimal expansion of a prime.

Offset 1, canonical program `A090711.P15665086847025601828`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 998 terms. -/
def A090711 (n : ℕ) : ℤ :=
  A090711.P15665086847025601828.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 998 terms. -/
def A090711.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090736.P14073947983549201074

`∑[floor(atan(A000095(n+1)))]`
-/

namespace A090736.P14073947983549201074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (A000095 (n + 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A090736.P14073947983549201074

noncomputable section

/-- A090736: Number of positive integers <= n that can be expressed as a sum of 2 coprime squares > 0.

Offset 1, canonical program `A090736.P14073947983549201074`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A090736 (n : ℕ) : ℤ :=
  A090736.P14073947983549201074.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A090736.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091370.P11714173664932252478

`A104219(comp[∑[n]])`
-/

namespace A091370.P11714173664932252478
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104219 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A091370.P11714173664932252478

noncomputable section

/-- A091370: Triangle read by rows: T(n,k) is the number of dissections of a convex n-gon by nonintersecting diagonals, having a k-gon over a fixed edge (base).

Offset 3, canonical program `A091370.P11714173664932252478`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9180 terms. -/
def A091370 (n : ℕ) : ℤ :=
  A091370.P11714173664932252478.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9180 terms. -/
def A091370.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091785.P17722584434212151531

`A036554(2*(n+1))/2`
-/

namespace A091785.P17722584434212151531
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036554 (2 * (n + 1)) : ℚ) / 2

end

end A091785.P17722584434212151531

noncomputable section

/-- A091785: Evil numbers (see A001969) in A003159.

Offset 1, canonical program `A091785.P17722584434212151531`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036554, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091785 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A091785.P17722584434212151531.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036554, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A091785.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A092053.P1951445893658287448

`2^A092054(n+1)-A001902(n+1)`
-/

namespace A092053.P1951445893658287448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A092054 (n + 1) : ℤ) - (A001902 (n + 1) : ℚ)

end

end A092053.P1951445893658287448

noncomputable section

/-- A092053: Denominators of the convergents of the continued fraction expansion [1;1/2,1/3,1/4,...,1/n,...].

Offset 1, canonical program `A092053.P1951445893658287448`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001902, A092054, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A092053 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A092053.P1951445893658287448.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001902, A092054, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A092053.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A092344.P13515634055615059972

`A092347(n)-∑{d}[n, #]`
-/

namespace A092344.P13515634055615059972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092347 n - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A092344.P13515634055615059972

noncomputable section

/-- A092344: a(0)=1; a(n) = sigma_2(n) + sigma_3(n).

Offset 0, canonical program `A092344.P13515634055615059972`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092344 (n : ℕ) : ℤ :=
  A092344.P13515634055615059972.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092344.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092401.P10773884446493401631

`A007417(A008619(n))*A010684(n)`
-/

namespace A092401.P10773884446493401631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007417 (A008619 n).toNat * A010684 n

end

end A092401.P10773884446493401631

noncomputable section

/-- A092401: List of pairs n, 3n, where n is the least unused number so far.

Offset 1, canonical program `A092401.P10773884446493401631`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092401 (n : ℕ) : ℤ :=
  A092401.P10773884446493401631.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092401.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092433.P2656392453258521260

`∪[A011537(n+1), 7*(n+1)]`
-/

namespace A092433.P2656392453258521260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011537 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A092433.P2656392453258521260

noncomputable section

/-- A092433: Positive numbers from the children's game "Buzz" or "Sevens": positive integers which are divisible by seven, or which contain a seven as a digit.

Offset 1, canonical program `A092433.P2656392453258521260`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092433 (n : ℕ) : ℤ :=
  (A092433.P2656392453258521260.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092433.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092451.P11472134814657966417

`comp[or(1, A052404(n+1))]`
-/

namespace A092451.P11472134814657966417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A052404 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A092451.P11472134814657966417

noncomputable section

/-- A092451: Numbers that either contain the digit 2 or are divisible by 2.

Offset 0, canonical program `A092451.P11472134814657966417`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092451 (n : ℕ) : ℤ :=
  (A092451.P11472134814657966417.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092451.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092454.P5847463884604930939

`∪[5*n, A011535(n+1)]`
-/

namespace A092454.P5847463884604930939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A092454.P5847463884604930939

noncomputable section

/-- A092454: Numbers that either contain the digit 5 or are divisible by 5.

Offset 0, canonical program `A092454.P5847463884604930939`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092454 (n : ℕ) : ℤ :=
  (A092454.P5847463884604930939.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092454.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092455.P1329306576228413859

`∪[A011536(n+1), 6*n]`
-/

namespace A092455.P1329306576228413859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A092455.P1329306576228413859

noncomputable section

/-- A092455: Numbers that either contain the digit 6 or are divisible by 6.

Offset 0, canonical program `A092455.P1329306576228413859`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092455 (n : ℕ) : ℤ :=
  (A092455.P1329306576228413859.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092455.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092456.P17302602622088378195

`∪[8*n, A011538(n+1)]`
-/

namespace A092456.P17302602622088378195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011538 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A092456.P17302602622088378195

noncomputable section

/-- A092456: Numbers that either contain the digit 8 or are divisible by 8.

Offset 0, canonical program `A092456.P17302602622088378195`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092456 (n : ℕ) : ℤ :=
  (A092456.P17302602622088378195.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A092456.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092623.P15617629317689966350

`p?[A092625(n+1)]`
-/

namespace A092623.P15617629317689966350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092625 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A092623.P15617629317689966350

noncomputable section

/-- A092623: Primes with exactly three prime digits.

Offset 1, canonical program `A092623.P15617629317689966350`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1096 terms. -/
def A092623 (n : ℕ) : ℤ :=
  A092623.P15617629317689966350.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1096 terms. -/
def A092623.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A092865.P9800871042429563602

`A007318(A091995(n+1)-1)/A033999(A322832(n))`
-/

namespace A092865.P9800871042429563602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 (A091995 (n + 1) - 1).toNat : ℚ) / (A033999 (A322832 n).toNat : ℚ)

end

end A092865.P9800871042429563602

noncomputable section

/-- A092865: Nonzero elements in Klee's identity Sum[(-1)^k binomial[n,k]binomial[n+k,m],{k,0,n}] == (-1)^n binomial[n,m-n].

Offset 0, canonical program `A092865.P9800871042429563602`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5183 terms. -/
def A092865 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A092865.P9800871042429563602.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5183 terms. -/
def A092865.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093515.P4013259352811988212

`lt[A323162(n+2), 1]+2`
-/

namespace A093515.P4013259352811988212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A093515.P4013259352811988212

noncomputable section

/-- A093515: Numbers k such that either k or k-1 is a prime.

Offset 1, canonical program `A093515.P4013259352811988212`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093515 (n : ℕ) : ℤ :=
  (A093515.P4013259352811988212.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093515.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093811.P18437821125428237801

`∑{d}[1+n, A007954(#)]`
-/

namespace A093811.P18437821125428237801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007954 d

end

end A093811.P18437821125428237801

noncomputable section

/-- A093811: Sum of the digital products of the divisors of n.

Offset 1, canonical program `A093811.P18437821125428237801`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093811 (n : ℕ) : ℤ :=
  A093811.P18437821125428237801.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093811.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094021.P14788715465177345371

`A094040(A038722(n+1))`
-/

namespace A094021.P14788715465177345371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094040 (A038722 (n + 1)).toNat

end

end A094021.P14788715465177345371

noncomputable section

/-- A094021: Triangle read by rows: T(n,k) is the number of noncrossing forests with n vertices and k components (1<=k<=n).

Offset 1, canonical program `A094021.P14788715465177345371`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6670 terms. -/
def A094021 (n : ℕ) : ℤ :=
  A094021.P14788715465177345371.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6670 terms. -/
def A094021.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094405.P3151932794600885057

`floor(A066910(n+2)+acot(n))`
-/

namespace A094405.P3151932794600885057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A066910 (n + 2) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A094405.P3151932794600885057

noncomputable section

/-- A094405: a(1) = 1; a(n) = (sum of previous terms) mod n.

Offset 1, canonical program `A094405.P3151932794600885057`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A094405 (n : ℕ) : ℤ :=
  A094405.P3151932794600885057.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A094405.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A094538.P4112405845201570244

`3^n-A019308(n)`
-/

namespace A094538.P4112405845201570244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A019308 n

end

end A094538.P4112405845201570244

noncomputable section

/-- A094538: Number of ternary words of length n that are not "bifix-free".

Offset 0, canonical program `A094538.P4112405845201570244`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A019308, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A094538 (n : ℕ) : ℤ :=
  A094538.P4112405845201570244.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A019308, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A094538.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A094820.P5005010765945633983

`A211264(n+1)+A000196(n+1)`
-/

namespace A094820.P5005010765945633983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211264 (n + 1) + A000196 (n + 1)

end

end A094820.P5005010765945633983

noncomputable section

/-- A094820: Partial sums of A038548.

Offset 1, canonical program `A094820.P5005010765945633983`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A211264, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A094820 (n : ℕ) : ℤ :=
  A094820.P5005010765945633983.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A211264, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A094820.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A095345.P17455423609397731554

`gcd(3, A108103(n+1))`
-/

namespace A095345.P17455423609397731554
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A108103 (n + 1))

end

end A095345.P17455423609397731554

noncomputable section

/-- A095345: a(n) is the length of the n-th run in A095346.

Offset 1, canonical program `A095345.P17455423609397731554`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A095345 (n : ℕ) : ℤ :=
  (A095345.P17455423609397731554.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A095345.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095709.P15524612993386744663

`A138114(A278818(n))`
-/

namespace A095709.P15524612993386744663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138114 (A278818 n).toNat

end

end A095709.P15524612993386744663

noncomputable section

/-- A095709: Triangle of numbers obtained by reversing the first n digits of Pi and juxtaposing.

Offset 1, canonical program `A095709.P15524612993386744663`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9800 terms. -/
def A095709 (n : ℕ) : ℤ :=
  A095709.P15524612993386744663.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9800 terms. -/
def A095709.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095711.P15570498015989617844

`A138115(A278818(n))`
-/

namespace A095711.P15570498015989617844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138115 (A278818 n).toNat

end

end A095711.P15570498015989617844

noncomputable section

/-- A095711: Triangle of numbers obtained by reversing the first n digits of e and juxtaposing.

Offset 1, canonical program `A095711.P15570498015989617844`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9800 terms. -/
def A095711 (n : ℕ) : ℤ :=
  A095711.P15570498015989617844.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9800 terms. -/
def A095711.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095713.P7210331152073294935

`A138116(A038722(n+1))`
-/

namespace A095713.P7210331152073294935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138116 (A038722 (n + 1)).toNat

end

end A095713.P7210331152073294935

noncomputable section

/-- A095713: Triangle of numbers obtained by reversing the first n digits of golden ratio phi and juxtaposing.

Offset 1, canonical program `A095713.P7210331152073294935`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A095713 (n : ℕ) : ℤ :=
  A095713.P7210331152073294935.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A095713.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095942.P3232262564376004317

`Δ[A138115(∑[1+n])]`
-/

namespace A095942.P3232262564376004317
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138115 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A095942.P3232262564376004317

noncomputable section

/-- A095942: Differences between adjacent digits of e.

Offset 1, canonical program `A095942.P3232262564376004317`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A095942 (n : ℕ) : ℤ :=
  A095942.P3232262564376004317.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A095942.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097750.P16220770182022592649

`A131250(A002378(n)%A080036(n))`
-/

namespace A097750.P16220770182022592649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131250 (Int.tmod (A002378 n) (A080036 n)).toNat

end

end A097750.P16220770182022592649

noncomputable section

/-- A097750: Reversal of the binomial transform of the Whitney triangle A004070 (see A131250), triangle read by rows, T(n,k) for 0 <= k <= n.

Offset 0, canonical program `A097750.P16220770182022592649`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9871 terms. -/
def A097750 (n : ℕ) : ℤ :=
  A097750.P16220770182022592649.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9871 terms. -/
def A097750.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097902.P17574819608236868466

`A138114(A038722(n+1))*A138114(n+1)`
-/

namespace A097902.P17574819608236868466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138114 (A038722 (n + 1)).toNat * A138114 (n + 1)

end

end A097902.P17574819608236868466

noncomputable section

/-- A097902: Multiplication table of the digits of Pi read by antidiagonals.

Offset 0, canonical program `A097902.P17574819608236868466`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A097902 (n : ℕ) : ℤ :=
  A097902.P17574819608236868466.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A097902.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A097975.P3584933818732001972

`A006530(n+1)*A341591(n+1)`
-/

namespace A097975.P3584933818732001972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) * A341591 (n + 1)

end

end A097975.P3584933818732001972

noncomputable section

/-- A097975: a(n) is the prime divisor of n which is >= sqrt(n), or 0 if there is no such prime divisor.

Offset 1, canonical program `A097975.P3584933818732001972`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A097975 (n : ℕ) : ℤ :=
  A097975.P3584933818732001972.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A097975.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098357.P10267421569061637514

`A061017(n+1)-A000720(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A098357.P10267421569061637514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061017 (n + 1) - A000720 (n + 2)

end

end A098357.P10267421569061637514

noncomputable section

/-- A098357: a(n) = A061017(n) - pi(n+1).

Offset 1, canonical program `A098357.P10267421569061637514`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A061017, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A098357 (n : ℕ) : ℤ :=
  A098357.P10267421569061637514.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A061017, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A098357.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A098363.P12678344714837922846

`A138115(A038722(n+1))*A138115(n+1)`
-/

namespace A098363.P12678344714837922846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138115 (A038722 (n + 1)).toNat * A138115 (n + 1)

end

end A098363.P12678344714837922846

noncomputable section

/-- A098363: Multiplication table of the digits of e read by antidiagonals.

Offset 0, canonical program `A098363.P12678344714837922846`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A098363 (n : ℕ) : ℤ :=
  A098363.P12678344714837922846.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A098363.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098368.P456142889449428924

`A139261(A038722(n+1))*A139261(n+1)`
-/

namespace A098368.P456142889449428924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139261 (A038722 (n + 1)).toNat * A139261 (n + 1)

end

end A098368.P456142889449428924

noncomputable section

/-- A098368: Multiplication table of the digits of the Euler-Mascheroni constant read by antidiagonals.

Offset 0, canonical program `A098368.P456142889449428924`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A098368 (n : ℕ) : ℤ :=
  A098368.P456142889449428924.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A098368.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098394.P8766548074756510504

`A011540(n+1)+A000007(n)`
-/

namespace A098394.P8766548074756510504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011540 (n + 1) + A000007 n

end

end A098394.P8766548074756510504

noncomputable section

/-- A098394: Next larger integer including the smallest digit of n.

Offset 1, canonical program `A098394.P8766548074756510504`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098394 (n : ℕ) : ℤ :=
  A098394.P8766548074756510504.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098394.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098736.P3684253920314267868

`n*A007954(n)`
-/

namespace A098736.P3684253920314267868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A007954 n

end

end A098736.P3684253920314267868

noncomputable section

/-- A098736: a(n) = product of n and all its digits.

Offset 0, canonical program `A098736.P3684253920314267868`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A098736 (n : ℕ) : ℤ :=
  A098736.P3684253920314267868.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A098736.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A098858.P15736008101961754754

`p?[A184775(n+1)]`
-/

namespace A098858.P15736008101961754754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184775 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A098858.P15736008101961754754

noncomputable section

/-- A098858: Primes p such that floor(sqrt(2)*p) is also a prime.

Offset 1, canonical program `A098858.P15736008101961754754`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 924 terms. -/
def A098858 (n : ℕ) : ℤ :=
  A098858.P15736008101961754754.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 924 terms. -/
def A098858.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098988.P773780292752232534

`gcd(n, n/A353688(n)*a(n-1))` with `a(0)=1`
-/

namespace A098988.P773780292752232534
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd (n : ℤ) (SequenceMachineLib.roundAway ((n : ℚ) / (A353688 n : ℚ) * (a (n - 1) : ℚ)))

end

end A098988.P773780292752232534

noncomputable section

/-- A098988: Denominators in series expansion of log(Product_{m>=1} (1+q^m)).

Offset 0, canonical program `A098988.P773780292752232534`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098988 (n : ℕ) : ℤ :=
  (A098988.P773780292752232534.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A098988.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099055.P11362990028236912789

`∑[A274010(2*n)]+2*n+1`
-/

namespace A099055.P11362990028236912789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274010 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 * n + 1 : ℤ)

end

end A099055.P11362990028236912789

noncomputable section

/-- A099055: A bisection of A054519.

Offset 0, canonical program `A099055.P11362990028236912789`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A099055 (n : ℕ) : ℤ :=
  A099055.P11362990028236912789.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A099055.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099327.P17907964122088018001

`A134389(n)+A210736(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A099327.P17907964122088018001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A134389 n + (A210736 n + 2 * a (n - 1))

end

end A099327.P17907964122088018001

noncomputable section

/-- A099327: Expansion of ((1-x)*sqrt(1+2x) + (1+x)*sqrt(1-2x))/(2*(1-2x)^(5/2)).

Offset 0, canonical program `A099327.P17907964122088018001`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 322 terms. -/
def A099327 (n : ℕ) : ℤ :=
  A099327.P17907964122088018001.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 322 terms. -/
def A099327.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099849.P9992613573656940042

`a(n-1)+A008480(n+1)` with `a(0)=1`
-/

namespace A099849.P9992613573656940042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A008480 (n + 1)

end

end A099849.P9992613573656940042

noncomputable section

/-- A099849: Partial sums of A008480.

Offset 1, canonical program `A099849.P9992613573656940042`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008480, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A099849 (n : ℕ) : ℤ :=
  A099849.P9992613573656940042.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008480, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A099849.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A099861.P6004856047514362636

`filter[A377897(n+1), A066247(#)]`
-/

namespace A099861.P6004856047514362636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377897 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A099861.P6004856047514362636

noncomputable section

/-- A099861: a(n) = (2*n-1)-st composite number: a bisection of A002808.

Offset 1, canonical program `A099861.P6004856047514362636`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8870 terms. -/
def A099861 (n : ℕ) : ℤ :=
  A099861.P6004856047514362636.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8870 terms. -/
def A099861.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A099894.P11632390264748204457

`A048298(n+1)`
-/

namespace A099894.P11632390264748204457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048298 (n + 1)

end

end A099894.P11632390264748204457

noncomputable section

/-- A099894: XOR BINOMIAL transform of A038712.

Offset 0, canonical program `A099894.P11632390264748204457`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048298, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A099894 (n : ℕ) : ℤ :=
  A099894.P11632390264748204457.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048298, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A099894.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A100181.P3918827157118808602

`A120070(3*(n+1)-comp[n²]+1)`
-/

namespace A100181.P3918827157118808602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120070 ((3 * (n + 1) : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + 1).toNat

end

end A100181.P3918827157118808602

noncomputable section

/-- A100181: Odd terms in A120070.

Offset 1, canonical program `A100181.P3918827157118808602`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100181 (n : ℕ) : ℤ :=
  A100181.P3918827157118808602.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A100181.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100450.P9268367360250409235

`A122553(n)+4*A321879(n)`
-/

namespace A100450.P9268367360250409235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122553 n + 4 * A321879 n

end

end A100450.P9268367360250409235

noncomputable section

/-- A100450: Number of ordered triples (i,j,k) with |i| + |j| + |k| <= n and gcd(i,j,k) <= 1.

Offset 0, canonical program `A100450.P9268367360250409235`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. -/
def A100450 (n : ℕ) : ℤ :=
  A100450.P9268367360250409235.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. -/
def A100450.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100749.P2993982527896392758

`(A329918(comp[∑[n]])+A329918(n))/2`
-/

namespace A100749.P2993982527896392758
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329918 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + A329918 n : ℚ) / 2

end

end A100749.P2993982527896392758

noncomputable section

/-- A100749: Triangle read by rows: T(n,k)=number of 231- and 312-avoiding permutations of [n] having k fixed points.

Offset 0, canonical program `A100749.P2993982527896392758`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. -/
def A100749 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A100749.P2993982527896392758.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. -/
def A100749.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A100817.P14953118249749826166

`A007954(n)*2^A055642(n)`
-/

namespace A100817.P14953118249749826166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007954 n : ℚ) * (2 : ℚ) ^ (A055642 n : ℤ)

end

end A100817.P14953118249749826166

noncomputable section

/-- A100817: Product of the digits of n, each doubled.

Offset 0, canonical program `A100817.P14953118249749826166`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A100817 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A100817.P14953118249749826166.a n)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A100817.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A101256.P5238482961276576930

`A000217(n+1)-A034387(n+1)-1`
-/

namespace A101256.P5238482961276576930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) - A034387 (n + 1) - 1

end

end A101256.P5238482961276576930

noncomputable section

/-- A101256: Sum of composites <= n.

Offset 1, canonical program `A101256.P5238482961276576930`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A034387, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A101256 (n : ℕ) : ℤ :=
  A101256.P5238482961276576930.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A034387, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A101256.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A101309.P11105508438679129334

`A014707(A166453(n))`
-/

namespace A101309.P11105508438679129334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014707 (A166453 n).toNat

end

end A101309.P11105508438679129334

noncomputable section

/-- A101309: Matrix logarithm of A047999 (Pascal's triangle mod 2).

Offset 0, canonical program `A101309.P11105508438679129334`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A101309 (n : ℕ) : ℤ :=
  A101309.P11105508438679129334.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A101309.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101691.P15330832678396903197

`A286548(A001316(abs(1-n)))+A209229(n)`
-/

namespace A101691.P15330832678396903197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286548 (A001316 |1 - (n : ℤ)|.toNat).toNat + A209229 n

end

end A101691.P15330832678396903197

noncomputable section

/-- A101691: A modular binomial sum sequence.

Offset 0, canonical program `A101691.P15330832678396903197`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. -/
def A101691 (n : ℕ) : ℤ :=
  A101691.P15330832678396903197.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. -/
def A101691.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101934.P8442723091966144168

`∩[A294277(n+1), A294278(n+1)+1]`
-/

namespace A101934.P8442723091966144168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294278 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A101934.P8442723091966144168

noncomputable section

/-- A101934: Numbers n with omega(n) smaller than omega(n-1) and omega(n+1).

Offset 1, canonical program `A101934.P8442723091966144168`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A101934 (n : ℕ) : ℤ :=
  (A101934.P8442723091966144168.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A101934.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102562.P6015592311241824231

`filter[A046304(n+1), A379958(#)]`
-/

namespace A102562.P6015592311241824231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379958 (f1 j).toNat = 1) n)

end

end A102562.P6015592311241824231

noncomputable section

/-- A102562: Numbers k such that the cyclic group of order k is not a Hajós group.

Offset 1, canonical program `A102562.P6015592311241824231`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8830 terms. -/
def A102562 (n : ℕ) : ℤ :=
  A102562.P6015592311241824231.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8830 terms. -/
def A102562.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102699.P1856221950307135282

`A210736(n)+A206603(n)`
-/

namespace A102699.P1856221950307135282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210736 n + A206603 n

end

end A102699.P1856221950307135282

noncomputable section

/-- A102699: Number of strings of length n, using as symbols numbers from the set {1, 2, ..., n}, in which consecutive symbols differ by exactly 1.

Offset 0, canonical program `A102699.P1856221950307135282`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. -/
def A102699 (n : ℕ) : ℤ :=
  A102699.P1856221950307135282.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. -/
def A102699.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102721.P16814262278938573346

`A111312(2+n)-1`
-/

namespace A102721.P16814262278938573346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111312 (2 + n) - 1

end

end A102721.P16814262278938573346

noncomputable section

/-- A102721: Numbers n such that 11*n + 13 is prime.

Offset 1, canonical program `A102721.P16814262278938573346`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A102721 (n : ℕ) : ℤ :=
  A102721.P16814262278938573346.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A102721.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A102831.P13488618990207071454

`A216658(2*(n+1))+A216658(2*n+1)`
-/

namespace A102831.P13488618990207071454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216658 (2 * (n + 1)) + A216658 (2 * n + 1)

end

end A102831.P13488618990207071454

noncomputable section

/-- A102831: Number of n-digit 4th powers.

Offset 1, canonical program `A102831.P13488618990207071454`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 401 terms. -/
def A102831 (n : ℕ) : ℤ :=
  A102831.P13488618990207071454.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 401 terms. -/
def A102831.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103579.P11185176783327409651

`floor(p?[A294091(n+1)]/2)`
-/

namespace A103579.P11185176783327409651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 2⌋

end

end A103579.P11185176783327409651

noncomputable section

/-- A103579: Sophie Germain primes that are not Lucasian primes: primes p not 3 (mod 4) such that 2p + 1 is prime.

Offset 1, canonical program `A103579.P11185176783327409651`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A103579 (n : ℕ) : ℤ :=
  A103579.P11185176783327409651.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A103579.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103664.P16967067740305570785

`p?[lt[A274010(n), A274010(n+1)]]`
-/

namespace A103664.P16967067740305570785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274010 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274010 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A103664.P16967067740305570785

noncomputable section

/-- A103664: Primes p such that the number of divisors of p-1 is less than the number of divisors of p+1.

Offset 1, canonical program `A103664.P16967067740305570785`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 554 terms. -/
def A103664 (n : ℕ) : ℤ :=
  (A103664.P16967067740305570785.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 554 terms. -/
def A103664.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A103697.P1410882151425409104

`A103704(n+1)-abs(A187036(n))`
-/

namespace A103697.P1410882151425409104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103704 (n + 1) - |A187036 n|

end

end A103697.P1410882151425409104

noncomputable section

/-- A103697: Add 5 to each of the preceding digits, beginning with 0.

Offset 0, canonical program `A103697.P1410882151425409104`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2184 terms. -/
def A103697 (n : ℕ) : ℤ :=
  A103697.P1410882151425409104.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2184 terms. -/
def A103697.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104236.P4332644214263664855

`(n+1)*A001462(n+1)`
-/

namespace A104236.P4332644214263664855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001462 (n + 1)

end

end A104236.P4332644214263664855

noncomputable section

/-- A104236: n*Golomb's sequence.

Offset 1, canonical program `A104236.P4332644214263664855`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104236 (n : ℕ) : ℤ :=
  A104236.P4332644214263664855.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A104236.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A104248.P3887207961911586058

`A026465(2*(n+1))`
-/

namespace A104248.P3887207961911586058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026465 (2 * (n + 1))

end

end A104248.P3887207961911586058

noncomputable section

/-- A104248: Lengths of successive runs of 1's in the Thue-Morse sequence A010060.

Offset 1, canonical program `A104248.P3887207961911586058`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A026465, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A104248 (n : ℕ) : ℤ :=
  A104248.P3887207961911586058.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A026465, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A104248.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A104275.P760458328655210773

`(A014076(n+1)+1)/2`
-/

namespace A104275.P760458328655210773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014076 (n + 1) + 1 : ℚ) / 2

end

end A104275.P760458328655210773

noncomputable section

/-- A104275: Numbers k such that 2k-1 is not prime.

Offset 1, canonical program `A104275.P760458328655210773`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014076, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A104275 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A104275.P760458328655210773.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014076, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A104275.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A104278.P9462042051971576230

`lt[3, A175851(2*n+1)]`
-/

namespace A104278.P9462042051971576230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A104278.P9462042051971576230

noncomputable section

/-- A104278: Numbers m such that 2m+1 and 2m-1 are not primes.

Offset 1, canonical program `A104278.P9462042051971576230`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104278 (n : ℕ) : ℤ :=
  (A104278.P9462042051971576230.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104278.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105106.P14951231802033951928

`eq[2, A105192(n)]`
-/

namespace A105106.P14951231802033951928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105192 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105106.P14951231802033951928

noncomputable section

/-- A105106: Numbers k such that the string k101 is prime.

Offset 1, canonical program `A105106.P14951231802033951928`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1682 terms. -/
def A105106 (n : ℕ) : ℤ :=
  (A105106.P14951231802033951928.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1682 terms. -/
def A105106.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105348.P15431712592980947353

`A130253(n)-A130250(n)`
-/

namespace A105348.P15431712592980947353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130253 n - A130250 n

end

end A105348.P15431712592980947353

noncomputable section

/-- A105348: An indicator sequence for the Jacobsthal numbers.

Offset 0, canonical program `A105348.P15431712592980947353`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A130250, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A105348 (n : ℕ) : ℤ :=
  A105348.P15431712592980947353.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A130250, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A105348.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A105470.P16886314090569139671

`A175191(n+1)%2`
-/

namespace A105470.P16886314090569139671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175191 (n + 1)) 2

end

end A105470.P16886314090569139671

noncomputable section

/-- A105470: a(n)=1 if there is number of the form 6k+3 with prime(n) <= 6k+3 <= prime(n+1), otherwise 0.

Offset 1, canonical program `A105470.P16886314090569139671`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A105470 (n : ℕ) : ℤ :=
  A105470.P16886314090569139671.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A105470.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105774.P16927579740594688494

`A000045(2+A072649(n))-a(n-A000045(1+A072649(n)))` with `a(0)=1, a(1)=1`
-/

namespace A105774.P16927579740594688494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000045 (2 + A072649 n).toNat - a ((n : ℤ) - A000045 (1 + A072649 n).toNat).toNat

end

end A105774.P16927579740594688494

noncomputable section

/-- A105774: A "fractal" transform of the Fibonacci numbers: a(1)=1; then if F(n) < k <= F(n+1), a(k) = F(n+1) - a(k - F(n)) where F(n) = A000045(n).

Offset 1, canonical program `A105774.P16927579740594688494`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072649, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A105774 (n : ℕ) : ℤ :=
  A105774.P16927579740594688494.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072649, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A105774.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A106270.P1693461683916901715

`A115140(C(comp[∑[n]]-n, 2)-n-char[∑[n-1]])`
-/

namespace A106270.P1693461683916901715
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115140 ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) - ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)).toNat

end

end A106270.P1693461683916901715

noncomputable section

/-- A106270: Inverse of number triangle A106268; triangle T(n,k), 0 <= k <= n.

Offset 0, canonical program `A106270.P1693461683916901715`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106270 (n : ℕ) : ℤ :=
  A106270.P1693461683916901715.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106270.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106467.P10514879498467039191

`A087960(A025581(n))*A106468(n)`
-/

namespace A106467.P10514879498467039191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 (A025581 n).toNat * A106468 n

end

end A106467.P10514879498467039191

noncomputable section

/-- A106467: Inverse of number triangle A106465.

Offset 0, canonical program `A106467.P10514879498467039191`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106467 (n : ℕ) : ℤ :=
  A106467.P10514879498467039191.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A106467.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106754.P11658128273037177493

`p?[A166311(n+1)]`
-/

namespace A106754.P11658128273037177493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166311 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A106754.P11658128273037177493

noncomputable section

/-- A106754: Primes p with digital sum equal to 11.

Offset 1, canonical program `A106754.P11658128273037177493`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 600 terms. -/
def A106754 (n : ℕ) : ℤ :=
  A106754.P11658128273037177493.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 600 terms. -/
def A106754.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106760.P3707916924756019867

`∩[A061238(n+1), A062340(n+1)]`
-/

namespace A106760.P3707916924756019867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106760.P3707916924756019867

noncomputable section

/-- A106760: Primes with digit sum = 20.

Offset 1, canonical program `A106760.P3707916924756019867`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3130 terms. -/
def A106760 (n : ℕ) : ℤ :=
  (A106760.P3707916924756019867.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3130 terms. -/
def A106760.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106763.P16920363089543575446

`∩[A061241(n+1), A062340(n+1)]`
-/

namespace A106763.P16920363089543575446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061241 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106763.P16920363089543575446

noncomputable section

/-- A106763: Primes with digit sum = 25.

Offset 1, canonical program `A106763.P16920363089543575446`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4321 terms. -/
def A106763 (n : ℕ) : ℤ :=
  (A106763.P16920363089543575446.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4321 terms. -/
def A106763.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106972.P7111820639917467714

`∩[A040117(n+1), A141160(n+1)]`
-/

namespace A106972.P7111820639917467714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A106972.P7111820639917467714

noncomputable section

/-- A106972: Primes of the form 5x^2+4xy+5y^2, with x and y any integer.

Offset 1, canonical program `A106972.P7111820639917467714`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5003 terms. -/
def A106972 (n : ℕ) : ℤ :=
  (A106972.P7111820639917467714.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5003 terms. -/
def A106972.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107135.P2710238364664105918

`∪[A139856(n+1), A139859(n+1)]`
-/

namespace A107135.P2710238364664105918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139856 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139859 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A107135.P2710238364664105918

noncomputable section

/-- A107135: Primes of the form 5x^2 + 6y^2.

Offset 1, canonical program `A107135.P2710238364664105918`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107135 (n : ℕ) : ℤ :=
  (A107135.P2710238364664105918.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107135.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107144.P11431327978363662706

`∩[A007521(n+1), A141179(n+1)]`
-/

namespace A107144.P11431327978363662706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107144.P11431327978363662706

noncomputable section

/-- A107144: Primes of the form 5x^2 + 8y^2.

Offset 1, canonical program `A107144.P11431327978363662706`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5004 terms. -/
def A107144 (n : ℕ) : ℤ :=
  (A107144.P11431327978363662706.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5004 terms. -/
def A107144.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107180.P7734283384518982754

`∩[A045373(1+n), A141179(n+1)]`
-/

namespace A107180.P7734283384518982754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045373 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107180.P7734283384518982754

noncomputable section

/-- A107180: Primes of the form 2x^2 + 35y^2.

Offset 1, canonical program `A107180.P7734283384518982754`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2500 terms. -/
def A107180 (n : ℕ) : ℤ :=
  (A107180.P7734283384518982754.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2500 terms. -/
def A107180.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107309.P11158848255490810356

`A001704(p?[A000040(n+1)+2])-3`
-/

namespace A107309.P11158848255490810356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001704 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat - 3

end

end A107309.P11158848255490810356

noncomputable section

/-- A107309: Concatenation of twin primes in reverse order.

Offset 0, canonical program `A107309.P11158848255490810356`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 408 terms. -/
def A107309 (n : ℕ) : ℤ :=
  A107309.P11158848255490810356.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 408 terms. -/
def A107309.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107579.P17257510932600595643

`∩[A061237(n+1), A062340(n+1)]`
-/

namespace A107579.P17257510932600595643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A107579.P17257510932600595643

noncomputable section

/-- A107579: Primes with digit sum 10.

Offset 1, canonical program `A107579.P17257510932600595643`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. -/
def A107579 (n : ℕ) : ℤ :=
  (A107579.P17257510932600595643.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. -/
def A107579.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107746.P1622423099978561203

`comp[A107747(1+n)-1]+1`
-/

namespace A107746.P1622423099978561203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107747 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A107746.P1622423099978561203

noncomputable section

/-- A107746: Numbers k such that the least prime factor of 6*k+1 > the least prime factor of 6*k-1, A107744(k) > A107745(k).

Offset 1, canonical program `A107746.P1622423099978561203`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107746 (n : ℕ) : ℤ :=
  (A107746.P1622423099978561203.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A107746.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A107946.P13683536467666203313

`A107947(A065033(A006257(n)))`
-/

namespace A107946.P13683536467666203313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107947 (A065033 (A006257 n).toNat).toNat

end

end A107946.P13683536467666203313

noncomputable section

/-- A107946: Start with S(0)={1}, then S(k+1) equals the concatenation of S(k) with the partial sums of S(k); the limit gives this sequence.

Offset 1, canonical program `A107946.P13683536467666203313`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. -/
def A107946 (n : ℕ) : ℤ :=
  A107946.P13683536467666203313.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. -/
def A107946.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108165.P8918085192420622400

`a(n-1)+A108173(n+2)-A108173(n+1)` with `a(0)=2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A108165.P8918085192420622400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + A108173 (n + 2) - A108173 (n + 1)

end

end A108165.P8918085192420622400

noncomputable section

/-- A108165: a(n) = a(n-1) + A108173(n+1) - A108173(n).

Offset 1, canonical program `A108165.P8918085192420622400`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A108173, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A108165 (n : ℕ) : ℤ :=
  A108165.P8918085192420622400.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A108173, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A108165.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A108171.P16742436017878732227

`Δ[A108173(1+n)]`
-/

namespace A108171.P16742436017878732227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108173 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108171.P16742436017878732227

noncomputable section

/-- A108171: Tribonacci version of A076662 using the positive real Pisot root of x^3 - x^2 - x - 1.

Offset 0, canonical program `A108171.P16742436017878732227`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A108171 (n : ℕ) : ℤ :=
  A108171.P16742436017878732227.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A108171.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108269.P11596501751048516182

`2*A036554(n+1)`
-/

namespace A108269.P11596501751048516182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A036554 (n + 1)

end

end A108269.P11596501751048516182

noncomputable section

/-- A108269: Numbers of the form (2*m - 1)*4^k where m >= 1, k >= 1.

Offset 1, canonical program `A108269.P11596501751048516182`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036554, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A108269 (n : ℕ) : ℤ :=
  A108269.P11596501751048516182.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036554, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A108269.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A108477.P8694166920122474992

`A297191(comp[comp[∑[n]]+n])`
-/

namespace A108477.P8694166920122474992
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297191 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A108477.P8694166920122474992

noncomputable section

/-- A108477: A symmetric number triangle based on 2^n.

Offset 0, canonical program `A108477.P8694166920122474992`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. -/
def A108477 (n : ℕ) : ℤ :=
  A108477.P8694166920122474992.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. -/
def A108477.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108617.P14334216948877724348

`A136431(A061579(n))+A136431(n)`
-/

namespace A108617.P14334216948877724348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136431 (A061579 n).toNat + A136431 n

end

end A108617.P14334216948877724348

noncomputable section

/-- A108617: Triangle read by rows: T(n,k) = T(n-1,k-1) + T(n-1,k) for 0 < k < n, T(n,0) = T(n,n) = n-th Fibonacci number.

Offset 0, canonical program `A108617.P14334216948877724348`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A108617 (n : ℕ) : ℤ :=
  A108617.P14334216948877724348.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A108617.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108906.P8516043697297774057

`Δ[A006899(n+1)]`
-/

namespace A108906.P8516043697297774057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108906.P8516043697297774057

noncomputable section

/-- A108906: First differences of A006899.

Offset 1, canonical program `A108906.P8516043697297774057`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 541 terms. -/
def A108906 (n : ℕ) : ℤ :=
  A108906.P8516043697297774057.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 541 terms. -/
def A108906.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109078.P16028684749500413641

`A201635(A101881(n))`
-/

namespace A109078.P16028684749500413641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201635 (A101881 n).toNat

end

end A109078.P16028684749500413641

noncomputable section

/-- A109078: Number of symmetric Dyck paths of semilength n and having no hills (i.e., no peaks at level 1).

Offset 0, canonical program `A109078.P16028684749500413641`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 200 terms. -/
def A109078 (n : ℕ) : ℤ :=
  A109078.P16028684749500413641.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 200 terms. -/
def A109078.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109181.P10536304723542597617

`A003132(A052034(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A109181.P10536304723542597617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A052034 (n + 1)).toNat

end

end A109181.P10536304723542597617

noncomputable section

/-- A109181: a(n) = A003132(A052034(n)).

Offset 1, canonical program `A109181.P10536304723542597617`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003132, A052034, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A109181 (n : ℕ) : ℤ :=
  A109181.P10536304723542597617.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003132, A052034, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A109181.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A110012.P15595406748227932341

`A158799(n)-A188297(n+1)`
-/

namespace A110012.P15595406748227932341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158799 n - A188297 (n + 1)

end

end A110012.P15595406748227932341

noncomputable section

/-- A110012: a(n) = n - F(F(n)) where F(x)=floor(sqrt(2)*floor(x/sqrt(2))).

Offset 1, canonical program `A110012.P15595406748227932341`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110012 (n : ℕ) : ℤ :=
  A110012.P15595406748227932341.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A110012.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110110.P13743105257907173601

`∑[A247630(n)]`
-/

namespace A110110.P13743105257907173601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247630 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110110.P13743105257907173601

noncomputable section

/-- A110110: Number of symmetric Schroeder paths of length 2n (A Schroeder path of length 2n is a lattice path from (0,0) to (2n,0) consisting of U=(1,1), D=(1,-1) and H=(2,0) steps and never going below the x-axis).

Offset 0, canonical program `A110110.P13743105257907173601`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 265 terms. -/
def A110110 (n : ℕ) : ℤ :=
  A110110.P13743105257907173601.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 265 terms. -/
def A110110.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110170.P3237918373336212845

`A277919(C(2*n+1, 2)+n)`
-/

namespace A110170.P3237918373336212845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277919 (Nat.choose (2 * n + 1) 2 + n)

end

end A110170.P3237918373336212845

noncomputable section

/-- A110170: First differences of the central Delannoy numbers (A001850).

Offset 0, canonical program `A110170.P3237918373336212845`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A277919, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A110170 (n : ℕ) : ℤ :=
  A110170.P3237918373336212845.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A277919, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A110170.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A110606.P3509663332256867404

`eq[2, A001222(A007094(n+1))]+1`
-/

namespace A110606.P3509663332256867404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007094 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A110606.P3509663332256867404

noncomputable section

/-- A110606: Numbers n whose base 8 representations, interpreted as base 10 integers, are semiprimes.

Offset 1, canonical program `A110606.P3509663332256867404`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2446 terms. -/
def A110606 (n : ℕ) : ℤ :=
  (A110606.P3509663332256867404.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2446 terms. -/
def A110606.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110607.P8308537065448000621

`eq[2, ∑{e}[A007095(n), #]]`
-/

namespace A110607.P8308537065448000621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A110607.P8308537065448000621

noncomputable section

/-- A110607: Numbers n whose base 9 representations, interpreted as base 10 integers, are semiprimes.

Offset 1, canonical program `A110607.P8308537065448000621`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2413 terms. -/
def A110607 (n : ℕ) : ℤ :=
  (A110607.P8308537065448000621.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2413 terms. -/
def A110607.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080646.P13693422437597070673

`A080703(2*(n+1))/2`
-/

namespace A080646.P13693422437597070673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080703 (2 * (n + 1)) : ℚ) / 2

end

end A080646.P13693422437597070673

noncomputable section

/-- A080646: a(1) = 3; for n>1, a(n) is taken to be the smallest integer greater than a(n-1) which is consistent with the condition "if n is a member of the sequence then a(n) is divisible by 4".

Offset 1, canonical program `A080646.P13693422437597070673`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A080646 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A080646.P13693422437597070673.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A080646.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084087.P13918312771316048777

`eq[1, abs(A084091(n))]`
-/

namespace A084087.P13918312771316048777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A084091 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A084087.P13918312771316048777

noncomputable section

/-- A084087: Numbers k not divisible by 3 such that the exponent of the highest power of 2 dividing k is even.

Offset 1, canonical program `A084087.P13918312771316048777`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084087 (n : ℕ) : ℤ :=
  (A084087.P13918312771316048777.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084087.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084090.P17348984621324137681

`eq[0, A084091(n)]`
-/

namespace A084090.P17348984621324137681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084091 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A084090.P17348984621324137681

noncomputable section

/-- A084090: Numbers k such that k is divisible by 3 or the exponent of the highest power of 2 dividing k is odd. Complement of A084087.

Offset 1, canonical program `A084090.P17348984621324137681`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084090 (n : ℕ) : ℤ :=
  (A084090.P17348984621324137681.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084090.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084500.P2704930021858228601

`fp[A084505(n)+1]`
-/

namespace A084500.P2704930021858228601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084505 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A084500.P2704930021858228601

noncomputable section

/-- A084500: a(0)=0, after which each n occurs A084506(n) times.

Offset 0, canonical program `A084500.P2704930021858228601`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084500 (n : ℕ) : ℤ :=
  (A084500.P2704930021858228601.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A084500.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A084558.P8374569854218058976

`A090529(n+1)-1`
-/

namespace A084558.P8374569854218058976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090529 (n + 1) - 1

end

end A084558.P8374569854218058976

noncomputable section

/-- A084558: a(0) = 0; for n >= 1: a(n) = largest m such that n >= m!.

Offset 0, canonical program `A084558.P8374569854218058976`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A090529, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A084558 (n : ℕ) : ℤ :=
  A084558.P8374569854218058976.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A090529, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A084558.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A087688.P5495407506411150870

`∑{d}[1+n, A114811(#)]`
-/

namespace A087688.P5495407506411150870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A114811 d

end

end A087688.P5495407506411150870

noncomputable section

/-- A087688: a(n) = number of solutions to x^3 - x == 0 (mod n).

Offset 1, canonical program `A087688.P5495407506411150870`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087688 (n : ℕ) : ℤ :=
  A087688.P5495407506411150870.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A087688.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088918.P13892330051359016113

`C(A279372(1+n), 2)`
-/

namespace A088918.P13892330051359016113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A279372 (1 + n)).toNat 2

end

end A088918.P13892330051359016113

noncomputable section

/-- A088918: Number of representations of n as sum of two squares of distinct primes.

Offset 1, canonical program `A088918.P13892330051359016113`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. -/
def A088918 (n : ℕ) : ℤ :=
  (A088918.P13892330051359016113.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. -/
def A088918.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090737.P10847885528079715946

`A290453(A007401(n+1))`
-/

namespace A090737.P10847885528079715946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290453 (A007401 (n + 1)).toNat

end

end A090737.P10847885528079715946

noncomputable section

/-- A090737: Triangle of Eulerian numbers modulo 3.

Offset 1, canonical program `A090737.P10847885528079715946`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9860 terms. -/
def A090737 (n : ℕ) : ℤ :=
  A090737.P10847885528079715946.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9860 terms. -/
def A090737.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A090894.P5043155219363739056

`A091995(n+1)-1`
-/

namespace A090894.P5043155219363739056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091995 (n + 1) - 1

end

end A090894.P5043155219363739056

noncomputable section

/-- A090894: Numbers in n-th downward diagonal of triangle T : 0; 1, 2; 3, 4, 5; 6, 7, 8, 9; ...

Offset 0, canonical program `A090894.P5043155219363739056`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091995, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A090894 (n : ℕ) : ℤ :=
  A090894.P5043155219363739056.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091995, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A090894.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A095080.P7709350697235318281

`∪[A095082(n+1), A095281(n+1)]`
-/

namespace A095080.P7709350697235318281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095082 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A095080.P7709350697235318281

noncomputable section

/-- A095080: Fibeven primes, i.e., primes p whose Zeckendorf-expansion A014417(p) ends with zero.

Offset 1, canonical program `A095080.P7709350697235318281`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A095080 (n : ℕ) : ℤ :=
  (A095080.P7709350697235318281.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A095080.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A095691.P1004978988256556663

`∏{e}[n+1, A230774(#²+1)]`
-/

namespace A095691.P1004978988256556663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A230774 (Nat.factorization (f1 n) p ^ 2 + 1)

end

end A095691.P1004978988256556663

noncomputable section

/-- A095691: Multiplicative with a(p^e) = A000720(e)+1.

Offset 1, canonical program `A095691.P1004978988256556663`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A095691 (n : ℕ) : ℤ :=
  A095691.P1004978988256556663.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A095691.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A101603.P8622180864976214950

`(A112475(n)+A008288(n))/2`
-/

namespace A101603.P8622180864976214950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112475 n + A008288 n : ℚ) / 2

end

end A101603.P8622180864976214950

noncomputable section

/-- A101603: Riordan array (1/(1-x^2), x(1+x)/(1-x)).

Offset 0, canonical program `A101603.P8622180864976214950`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101603 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A101603.P8622180864976214950.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A101603.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A105131.P10156080793421485626

`∩[A158231(2*n+1), A133870(n+2)]`
-/

namespace A105131.P10156080793421485626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158231 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133870 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105131.P10156080793421485626

noncomputable section

/-- A105131: Primes of the form 512n+257.

Offset 1, canonical program `A105131.P10156080793421485626`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 633 terms. -/
def A105131 (n : ℕ) : ℤ :=
  (A105131.P10156080793421485626.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 633 terms. -/
def A105131.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106104.P9737292907009489359

`p?[A284065(n+1)]`
-/

namespace A106104.P9737292907009489359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284065 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A106104.P9737292907009489359

noncomputable section

/-- A106104: Primes with minimal digit = 4.

Offset 1, canonical program `A106104.P9737292907009489359`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 669 terms. -/
def A106104 (n : ℕ) : ℤ :=
  A106104.P9737292907009489359.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 669 terms. -/
def A106104.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A106105.P11111167386212144028

`p?[A284066(n+1)]`
-/

namespace A106105.P11111167386212144028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A106105.P11111167386212144028

noncomputable section

/-- A106105: Primes with minimal digit = 5.

Offset 1, canonical program `A106105.P11111167386212144028`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 724 terms. -/
def A106105 (n : ℕ) : ℤ :=
  A106105.P11111167386212144028.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 724 terms. -/
def A106105.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A110240.P11302623122308525512

`A269160(a(n-1))` with `a(0)=1`
-/

namespace A110240.P11302623122308525512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A269160 (a (n - 1)).toNat

end

end A110240.P11302623122308525512

noncomputable section

/-- A110240: Decimal form of binary integer produced by the ON cells at n-th generation following Wolfram's Rule 30 cellular automaton starting from a single ON-cell represented as 1.

Offset 0, canonical program `A110240.P11302623122308525512`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A269160, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A110240 (n : ℕ) : ℤ :=
  A110240.P11302623122308525512.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A269160, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A110240.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A076934.P8649763762299317029

`(n+1)/A055881(n+1)!`
-/

namespace A076934.P8649763762299317029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Nat.factorial (A055881 (n + 1)).toNat : ℚ)

end

end A076934.P8649763762299317029

noncomputable section

/-- A076934: Smallest integer of the form n/k!.

Offset 1, canonical program `A076934.P8649763762299317029`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076934 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A076934.P8649763762299317029.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076934.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A077067.P10029377516240445440

`A049097(n+1)+1`
-/

namespace A077067.P10029377516240445440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049097 (n + 1) + 1

end

end A077067.P10029377516240445440

noncomputable section

/-- A077067: Squarefree numbers of the form prime + 1.

Offset 1, canonical program `A077067.P10029377516240445440`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A049097, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077067 (n : ℕ) : ℤ :=
  A077067.P10029377516240445440.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A049097, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077067.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A079636.P9723229985810336634

`ceil(2/Δ[sqrt(A001749(n+1))])`
-/

namespace A079636.P9723229985810336634
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001749 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / (f1 (n + 1) - f1 n)⌉

end

end A079636.P9723229985810336634

noncomputable section

/-- A079636: Smallest number whose reciprocal fits in the square-root gap of consecutive primes.

Offset 1, canonical program `A079636.P9723229985810336634`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079636 (n : ℕ) : ℤ :=
  A079636.P9723229985810336634.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079636.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080542.P9634742044237708567

`A038572(A038572(n+2)+A004526(n+1))`
-/

namespace A080542.P9634742044237708567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A038572 (n + 2) + A004526 (n + 1)).toNat

end

end A080542.P9634742044237708567

noncomputable section

/-- A080542: In binary representation: keep the first digit and rotate right the others.

Offset 1, canonical program `A080542.P9634742044237708567`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A080542 (n : ℕ) : ℤ :=
  A080542.P9634742044237708567.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A080542.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083900.P8267360639211876912

`A083899(n+1)+A083892(n+1)`
-/

namespace A083900.P8267360639211876912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083899 (n + 1) + A083892 (n + 1)

end

end A083900.P8267360639211876912

noncomputable section

/-- A083900: Number of divisors of n with largest digit <= 5 (base 10).

Offset 1, canonical program `A083900.P8267360639211876912`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A083892, A083899, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A083900 (n : ℕ) : ℤ :=
  A083900.P8267360639211876912.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A083892, A083899, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A083900.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A083911.P4930570540995765095

`A001876((n+1)/2^val(n+1, 2))`
-/

namespace A083911.P4930570540995765095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001876 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A083911.P4930570540995765095

noncomputable section

/-- A083911: Number of divisors of n that are congruent to 1 modulo 10.

Offset 1, canonical program `A083911.P4930570540995765095`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083911 (n : ℕ) : ℤ :=
  A083911.P4930570540995765095.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083911.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A083912.P10595039226711258511

`A001876(∑[n]%(n+1))`
-/

namespace A083912.P10595039226711258511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001876 ((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1))

end

end A083912.P10595039226711258511

noncomputable section

/-- A083912: Number of divisors of n that are congruent to 2 modulo 10.

Offset 1, canonical program `A083912.P10595039226711258511`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083912 (n : ℕ) : ℤ :=
  A083912.P10595039226711258511.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A083912.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A088534.P9574496654145161148

`round(A002324(1-A057427(n)+n)/2)`
-/

namespace A088534.P9574496654145161148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A002324 (1 - A057427 n + (n : ℤ)).toNat : ℚ) / 2)

end

end A088534.P9574496654145161148

noncomputable section

/-- A088534: Number of representations of n by the quadratic form x^2 + xy + y^2 with 0 <= x <= y.

Offset 0, canonical program `A088534.P9574496654145161148`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088534 (n : ℕ) : ℤ :=
  A088534.P9574496654145161148.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A088534.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089523.P7576486393653174238

`∩[A049097(n+1), A062304(n+1)]`
-/

namespace A089523.P7576486393653174238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049097 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062304 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A089523.P7576486393653174238

noncomputable section

/-- A089523: Primes p such that mu(p+1) = 1; that is, p+1 is squarefree and has an even number of distinct prime factors, where mu is the Moebius function.

Offset 1, canonical program `A089523.P7576486393653174238`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5010 terms. -/
def A089523 (n : ℕ) : ℤ :=
  (A089523.P7576486393653174238.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5010 terms. -/
def A089523.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A089807.P3156789895362518730

`A000122(n)-3*A033684(n)`
-/

namespace A089807.P3156789895362518730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n - 3 * A033684 n

end

end A089807.P3156789895362518730

noncomputable section

/-- A089807: Expansion of Jacobi theta function (3theta_3(q^9)-theta_3(q))/2.

Offset 0, canonical program `A089807.P3156789895362518730`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089807 (n : ℕ) : ℤ :=
  A089807.P3156789895362518730.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A089807.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A093829.P14089070398035005194

`A112848(A038502(n+1))`
-/

namespace A093829.P14089070398035005194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112848 (A038502 (n + 1)).toNat

end

end A093829.P14089070398035005194

noncomputable section

/-- A093829: Expansion of q * psi(q^3)^3 / psi(q) in powers of q where psi() is a Ramanujan theta function.

Offset 1, canonical program `A093829.P14089070398035005194`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093829 (n : ℕ) : ℤ :=
  A093829.P14089070398035005194.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A093829.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A096936.P4269923552205250814

`A002324(n+1)*A010684(n)`
-/

namespace A096936.P4269923552205250814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002324 (n + 1) * A010684 n

end

end A096936.P4269923552205250814

noncomputable section

/-- A096936: Half of number of integer solutions to the equation x^2 + 3y^2 = n.

Offset 1, canonical program `A096936.P4269923552205250814`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096936 (n : ℕ) : ℤ :=
  A096936.P4269923552205250814.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A096936.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A104261.P6514449015023123147

`A007605(n+1)-A104260(n+1)`
-/

namespace A104261.P6514449015023123147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007605 (n + 1) - A104260 (n + 1)

end

end A104261.P6514449015023123147

noncomputable section

/-- A104261: Sum of even digits (0,2,4,6,8) of n-th prime.

Offset 1, canonical program `A104261.P6514449015023123147`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A104260, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A104261 (n : ℕ) : ℤ :=
  A104261.P6514449015023123147.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A104260, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A104261.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A108172.P15433218810507831366

`filter[A344872(n+1), A187074(#)]`
-/

namespace A108172.P15433218810507831366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A187074 (f1 j).toNat = 1) n)

end

end A108172.P15433218810507831366

noncomputable section

/-- A108172: Semiprimes p*q where p is a prime of the form 6n+1 (A002476) and q is a prime of the form 6n-1 (A007528).

Offset 1, canonical program `A108172.P15433218810507831366`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7329 terms. -/
def A108172 (n : ℕ) : ℤ :=
  A108172.P15433218810507831366.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7329 terms. -/
def A108172.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A109194.P14607615481129183684

`A275289(3+n)+A055218(n)`
-/

namespace A109194.P14607615481129183684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275289 (3 + n) + A055218 n

end

end A109194.P14607615481129183684

noncomputable section

/-- A109194: Number of returns to the x-axis (i.e., d or u steps hitting the x-axis) in all Grand Motzkin paths of length n. (A Grand Motzkin path of length n is a path in the half-plane x>=0, starting at (0,0), ending at (n,0) and consisting of steps u=(1,1), d=(1,-1) and h=(1,0).).

Offset 2, canonical program `A109194.P14607615481129183684`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. -/
def A109194 (n : ℕ) : ℤ :=
  A109194.P14607615481129183684.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. -/
def A109194.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A076775.P4195404613136305979

`gcd(n+1, A007088(n+1))`
-/

namespace A076775.P4195404613136305979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A007088 (n + 1))

end

end A076775.P4195404613136305979

noncomputable section

/-- A076775: Greatest common divisor of n and the binary representation of n interpreted decimally.

Offset 1, canonical program `A076775.P4195404613136305979`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076775 (n : ℕ) : ℤ :=
  (A076775.P4195404613136305979.a (n - 1) : ℤ)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A076775.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A077805.P13856533132863508726

`A020639(A007088(n+1))`
-/

namespace A077805.P13856533132863508726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A007088 (n + 1)).toNat

end

end A077805.P13856533132863508726

noncomputable section

/-- A077805: Smallest prime factor of numbers containing in their decimal representation only the digits 0 and 1.

Offset 1, canonical program `A077805.P13856533132863508726`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077805 (n : ℕ) : ℤ :=
  A077805.P13856533132863508726.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077805.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A077806.P828100804955235734

`A006530(A007088(n+1))`
-/

namespace A077806.P828100804955235734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A007088 (n + 1)).toNat

end

end A077806.P828100804955235734

noncomputable section

/-- A077806: Greatest prime factor of numbers containing in their decimal representation only the digits 0 and 1.

Offset 1, canonical program `A077806.P828100804955235734`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077806 (n : ℕ) : ℤ :=
  A077806.P828100804955235734.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077806.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A077807.P2572054208741145495

`A001221(A007088(n+1))`
-/

namespace A077807.P2572054208741145495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A007088 (n + 1)).toNat

end

end A077807.P2572054208741145495

noncomputable section

/-- A077807: Number of distinct prime factors of numbers containing in their decimal representation only the digits 0 and 1.

Offset 1, canonical program `A077807.P2572054208741145495`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077807 (n : ℕ) : ℤ :=
  A077807.P2572054208741145495.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077807.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A077808.P6672535155909729965

`A001222(A007088(n+1))`
-/

namespace A077808.P6672535155909729965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007088 (n + 1)).toNat

end

end A077808.P6672535155909729965

noncomputable section

/-- A077808: Number of prime factors of numbers containing in their decimal representation only the digits 0 and 1 (counted with multiplicity).

Offset 1, canonical program `A077808.P6672535155909729965`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077808 (n : ℕ) : ℤ :=
  A077808.P6672535155909729965.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077808.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A077810.P10946061899893420603

`A000203(A007088(n+1))`
-/

namespace A077810.P10946061899893420603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A007088 (n + 1)).toNat

end

end A077810.P10946061899893420603

noncomputable section

/-- A077810: Sum of divisors of numbers containing in their decimal representation only the digits 0 and 1.

Offset 1, canonical program `A077810.P10946061899893420603`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077810 (n : ℕ) : ℤ :=
  A077810.P10946061899893420603.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077810.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A077812.P18266462485263755102

`A007947(A007088(n+1))`
-/

namespace A077812.P18266462485263755102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A007088 (n + 1)).toNat

end

end A077812.P18266462485263755102

noncomputable section

/-- A077812: Squarefree kernel of numbers containing in their decimal representation only the digits 0 and 1.

Offset 1, canonical program `A077812.P18266462485263755102`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077812 (n : ℕ) : ℤ :=
  A077812.P18266462485263755102.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A077812.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A079112.P9511024722204369267

`A007088(eq[1, 1-a(floor(n/2))])` with `a(0)=1, a(1)=1`
-/

namespace A079112.P9511024722204369267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  1 - f2 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A079112.P9511024722204369267

noncomputable section

/-- A079112: Numbers in binary representation with odd length.

Offset 0, canonical program `A079112.P9511024722204369267`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079112 (n : ℕ) : ℤ :=
  A079112.P9511024722204369267.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A079112.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A080224.P15248761020012364030

`∑{d}[n+1, A294937(#)]`
-/

namespace A080224.P15248761020012364030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A294937 d

end

end A080224.P15248761020012364030

noncomputable section

/-- A080224: Number of abundant divisors of n.

Offset 1, canonical program `A080224.P15248761020012364030`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A294937, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A080224 (n : ℕ) : ℤ :=
  A080224.P15248761020012364030.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A294937, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A080224.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A081770.P8847963435303273364

`4*A056911(n+1)`
-/

namespace A081770.P8847963435303273364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A056911 (n + 1)

end

end A081770.P8847963435303273364

noncomputable section

/-- A081770: Numbers twice their squarefree kernel (A007947).

Offset 1, canonical program `A081770.P8847963435303273364`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056911, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A081770 (n : ℕ) : ℤ :=
  A081770.P8847963435303273364.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056911, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A081770.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A086100.P18119511214390715315

`A007088(2^floor(log2(n+1))-1-and(n, -(n+2)))`
-/

namespace A086100.P18119511214390715315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 ((2 ^ Nat.log 2 (n + 1) : ℤ) - 1 - Int.land (n : ℤ) (-(n + 2 : ℤ))).toNat

end

end A086100.P18119511214390715315

noncomputable section

/-- A086100: A086099 in binary.

Offset 0, canonical program `A086100.P18119511214390715315`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086100 (n : ℕ) : ℤ :=
  A086100.P18119511214390715315.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A086100.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A098871.P11206898626946488056

`A000695(n)+1`
-/

namespace A098871.P11206898626946488056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 n + 1

end

end A098871.P11206898626946488056

noncomputable section

/-- A098871: Sums of distinct powers of 4 plus 1.

Offset 0, canonical program `A098871.P11206898626946488056`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A098871 (n : ℕ) : ℤ :=
  A098871.P11206898626946488056.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A098871.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A099820.P9969869862672452089

`A007088(2*n)`
-/

namespace A099820.P9969869862672452089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (2 * n)

end

end A099820.P9969869862672452089

noncomputable section

/-- A099820: Even nonnegative integers in base 2 (bisection of A007088).

Offset 0, canonical program `A099820.P9969869862672452089`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A099820 (n : ℕ) : ℤ :=
  A099820.P9969869862672452089.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A099820.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A099821.P15875521690874164687

`10*A007088(n)+1`
-/

namespace A099821.P15875521690874164687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A007088 n + 1

end

end A099821.P15875521690874164687

noncomputable section

/-- A099821: Odd positive integers in base 2 (bisection of A007088).

Offset 1, canonical program `A099821.P15875521690874164687`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A099821 (n : ℕ) : ℤ :=
  A099821.P15875521690874164687.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A099821.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A103581.P9200771845542336394

`A007088(A102371(n+1))`
-/

namespace A103581.P9200771845542336394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A102371 (n + 1)).toNat

end

end A103581.P9200771845542336394

noncomputable section

/-- A103581: A102371 written in base 2.

Offset 1, canonical program `A103581.P9200771845542336394`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, A102371, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A103581 (n : ℕ) : ℤ :=
  A103581.P9200771845542336394.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, A102371, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A103581.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A104490.P4559893148070478827

`A007088(A104489(n+1))`
-/

namespace A104490.P4559893148070478827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A104489 (n + 1)).toNat

end

end A104490.P4559893148070478827

noncomputable section

/-- A104490: Read central column in Table 3 in reference from right to left.

Offset 1, canonical program `A104490.P4559893148070478827`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104490 (n : ℕ) : ℤ :=
  A104490.P4559893148070478827.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A104490.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A108779.P13179977182298857629

`A001020(A002262(n))*A007088(A130321(n))`
-/

namespace A108779.P13179977182298857629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001020 (A002262 n).toNat * A007088 (A130321 n).toNat

end

end A108779.P13179977182298857629

noncomputable section

/-- A108779: Numbers of the form (10^i)*(11^j), with i, j >= 0.

Offset 1, canonical program `A108779.P13179977182298857629`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 136 terms. -/
def A108779 (n : ℕ) : ℤ :=
  A108779.P13179977182298857629.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 136 terms. -/
def A108779.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A091069.P3313354712061999408

`Δ[xor(n, floor(n/4))]*A318608(n+1)`
-/

namespace A091069.P3313354712061999408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ⌊(n : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A318608 (n + 1)

end

end A091069.P3313354712061999408

noncomputable section

/-- A091069: Moebius mu sequence for real quadratic extension sqrt(2).

Offset 1, canonical program `A091069.P3313354712061999408`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091069 (n : ℕ) : ℤ :=
  A091069.P3313354712061999408.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A091069.provenance : SequenceMachineLib.Provenance := .conjectured

