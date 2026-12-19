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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import SequenceMachineLib.Triangle

/-!
# Canonical definitions

Each definition is given by its canonical program and only uses definitions written before it.
-/

/-! ## A054640.P5644575553481038270

`A000203(A002110(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054640.P5644575553481038270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A002110 n).toNat

end

end A054640.P5644575553481038270

noncomputable section

/-- A054640: a(n) is the sum of the divisors of the n-th primorial: a(n) = A000203(A002110(n)).

Offset 0, canonical program `A054640.P5644575553481038270`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A002110(n))` (program `A054640.P5644575553481038270`, by `A054640.P5644575553481038270.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A054640 (n : ℕ) : ℤ :=
  A054640.P5644575553481038270.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A002110(n))` (program `A054640.P5644575553481038270`, by `A054640.P5644575553481038270.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A054640.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A055244.P11683237438383247767

`A001611(n)-1+a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=1, a(2)=3`

`round` is left out, it is the identity on integers.
-/

namespace A055244.P11683237438383247767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A001611 n - 1 + (a (n - 1) - (-a (n - 2)))

end

end A055244.P11683237438383247767

noncomputable section

/-- A055244: Number of certain stackings of n+1 squares on a double staircase.

Offset 0, canonical program `A055244.P11683237438383247767`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055244 (n : ℕ) : ℤ :=
  A055244.P11683237438383247767.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055244.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A073272.P15073051830064550089

`A000040(n+2)-A073271(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A073272.P15073051830064550089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - A073271 (n + 1)

end

end A073272.P15073051830064550089

noncomputable section

/-- A073272: A000040(n+1) - A073271(n).

Offset 1, canonical program `A073272.P15073051830064550089`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+2)-A073271(n+1)` (program `A073272.P15073051830064550089`, by `A073272.P15073051830064550089.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A073272 (n : ℕ) : ℤ :=
  A073272.P15073051830064550089.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+2)-A073271(n+1)` (program `A073272.P15073051830064550089`, by `A073272.P15073051830064550089.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A073272.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A073274.P9123969946531876833

`A000040(n+2)-A073273(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A073274.P9123969946531876833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - A073273 (n + 1)

end

end A073274.P9123969946531876833

noncomputable section

/-- A073274: a(n) = A000040(n+1) - A073273(n).

Offset 1, canonical program `A073274.P9123969946531876833`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+2)-A073273(n+1)` (program `A073274.P9123969946531876833`, by `A073274.P9123969946531876833.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A073274 (n : ℕ) : ℤ :=
  A073274.P9123969946531876833.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+2)-A073273(n+1)` (program `A073274.P9123969946531876833`, by `A073274.P9123969946531876833.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A073274.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A048881.P16567064232951496228

`A000120(n+1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048881.P16567064232951496228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) - 1

end

end A048881.P16567064232951496228

noncomputable section

/-- A048881: a(n) = A000120(n+1) - 1 = wt(n+1) - 1.

Offset 0, canonical program `A048881.P16567064232951496228`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000120(n+1)-1` (program `A048881.P16567064232951496228`, by `A048881.P16567064232951496228.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A048881 (n : ℕ) : ℤ :=
  A048881.P16567064232951496228.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000120(n+1)-1` (program `A048881.P16567064232951496228`, by `A048881.P16567064232951496228.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A048881.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A049653.P4496289417384089352

`2*(n+2)-A151799(2*(n+2))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A049653.P4496289417384089352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 2) : ℤ) - A151799 (2 * (n + 2))

end

end A049653.P4496289417384089352

noncomputable section

/-- A049653: a(n) = 2*n - prevprime(2*n).

Offset 2, canonical program `A049653.P4496289417384089352`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+2)-A151799(2*(n+2))` (program `A049653.P4496289417384089352`, by `A049653.P4496289417384089352.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A049653 (n : ℕ) : ℤ :=
  A049653.P4496289417384089352.a (n - 2)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+2)-A151799(2*(n+2))` (program `A049653.P4496289417384089352`, by `A049653.P4496289417384089352.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A049653.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A049711.P13725828664549977506

`n+3-A151799(n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A049711.P13725828664549977506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - A151799 (n + 3)

end

end A049711.P13725828664549977506

noncomputable section

/-- A049711: a(n) = n - prevprime(n).

Offset 3, canonical program `A049711.P13725828664549977506`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+3-A151799(n+3)` (program `A049711.P13725828664549977506`, by `A049711.P13725828664549977506.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A049711 (n : ℕ) : ℤ :=
  A049711.P13725828664549977506.a (n - 3)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+3-A151799(n+3)` (program `A049711.P13725828664549977506`, by `A049711.P13725828664549977506.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A049711.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A049716.P2843051135642763340

`2*(n+1)+1-A151799(2*(n+1)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A049716.P2843051135642763340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) + 1 : ℤ) - A151799 (2 * (n + 1) + 1)

end

end A049716.P2843051135642763340

noncomputable section

/-- A049716: a(n) = 2*n + 1 - prevprime(2*n + 1).

Offset 1, canonical program `A049716.P2843051135642763340`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)+1-A151799(2*(n+1)+1)` (program `A049716.P2843051135642763340`, by `A049716.P2843051135642763340.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A049716 (n : ℕ) : ℤ :=
  A049716.P2843051135642763340.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)+1-A151799(2*(n+1)+1)` (program `A049716.P2843051135642763340`, by `A049716.P2843051135642763340.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A049716.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A053585.P14085926889153451594

`A006530(n+1)^val(n+1, A006530(2*(n+1)))`
-/

namespace A053585.P14085926889153451594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) ^ SequenceMachineLib.valuation (n + 1) (A006530 (2 * (n + 1))).toNat

end

end A053585.P14085926889153451594

noncomputable section

/-- A053585: If n = p_1^e_1 * ... * p_k^e_k, p_1 < ... < p_k primes, then a(n) = p_k^e_k.

Offset 1, canonical program `A053585.P14085926889153451594`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071178, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053585 (n : ℕ) : ℤ :=
  A053585.P14085926889153451594.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071178, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053585.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A057335.P1378643245781663048

`A000040(A000120(n))*a(floor(n/2))` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A057335.P1378643245781663048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 (A000120 n).toNat * a ⌊(n : ℚ) / 2⌋.toNat

end

end A057335.P1378643245781663048

noncomputable section

/-- A057335: a(0) = 1, and for n > 0, a(n) = A000040(A000120(n)) * a(floor(n/2)); essentially sequence A055932 generated using A000120, hence sorted by number of factors.

Offset 0, canonical program `A057335.P1378643245781663048`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(A000120(n))*a(floor(n/2))` (program `A057335.P1378643245781663048`, by `A057335.P1378643245781663048.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A057335 (n : ℕ) : ℤ :=
  A057335.P1378643245781663048.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(A000120(n))*a(floor(n/2))` (program `A057335.P1378643245781663048`, by `A057335.P1378643245781663048.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A057335.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A062822.P9758035009921016818

`A000203(A005117(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A062822.P9758035009921016818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A005117 (n + 1)).toNat

end

end A062822.P9758035009921016818

noncomputable section

/-- A062822: Sum of divisors of the squarefree numbers: sigma(A005117(n)).

Offset 1, canonical program `A062822.P9758035009921016818`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A005117(n+1))` (program `A062822.P9758035009921016818`, by `A062822.P9758035009921016818.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A062822 (n : ℕ) : ℤ :=
  A062822.P9758035009921016818.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A005117(n+1))` (program `A062822.P9758035009921016818`, by `A062822.P9758035009921016818.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A062822.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A069088.P13575913781403346381

`∑{d}[n+1, A007913(#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A069088.P13575913781403346381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007913 d

end

end A069088.P13575913781403346381

noncomputable section

/-- A069088: a(n) = Sum_{d|n} core(d) where d are the divisors of n and where core(d) is the squarefree part of d: the smallest number such that d*core(d) is a square.

Offset 1, canonical program `A069088.P13575913781403346381`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A007913(#)]` (program `A069088.P13575913781403346381`, by `A069088.P13575913781403346381.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A069088 (n : ℕ) : ℤ :=
  A069088.P13575913781403346381.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A007913(#)]` (program `A069088.P13575913781403346381`, by `A069088.P13575913781403346381.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A069088.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A070221.P12388385903173557021

`A006530(n+3)-A006530(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A070221.P12388385903173557021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 3) - A006530 (n + 2)

end

end A070221.P12388385903173557021

noncomputable section

/-- A070221: a(n) = gpf(n+1) - gpf(n), where gpf = A006530 (greatest prime factor).

Offset 2, canonical program `A070221.P12388385903173557021`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A006530(n+3)-A006530(n+2)` (program `A070221.P12388385903173557021`, by `A070221.P12388385903173557021.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A070221 (n : ℕ) : ℤ :=
  A070221.P12388385903173557021.a (n - 2)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A006530(n+3)-A006530(n+2)` (program `A070221.P12388385903173557021`, by `A070221.P12388385903173557021.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A070221.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A071166.P5224187019395811307

`n+2-A006530(A000203(n+2))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A071166.P5224187019395811307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A006530 (A000203 (n + 2)).toNat

end

end A071166.P5224187019395811307

noncomputable section

/-- A071166: a(n) = n - A006530(A000203(n)), difference between n and largest prime factor of the sum of its divisors.

Offset 2, canonical program `A071166.P5224187019395811307`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+2-A006530(A000203(n+2))` (program `A071166.P5224187019395811307`, by `A071166.P5224187019395811307.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A071166 (n : ℕ) : ℤ :=
  A071166.P5224187019395811307.a (n - 2)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+2-A006530(A000203(n+2))` (program `A071166.P5224187019395811307`, by `A071166.P5224187019395811307.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A071166.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A072047.P5309175407323094817

`A001221(A005117(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A072047.P5309175407323094817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A005117 (n + 1)).toNat

end

end A072047.P5309175407323094817

noncomputable section

/-- A072047: Number of prime factors of the squarefree numbers: omega(A005117(n)).

Offset 1, canonical program `A072047.P5309175407323094817`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A001221(A005117(n+1))` (program `A072047.P5309175407323094817`, by `A072047.P5309175407323094817.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A072047 (n : ℕ) : ℤ :=
  A072047.P5309175407323094817.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A001221(A005117(n+1))` (program `A072047.P5309175407323094817`, by `A072047.P5309175407323094817.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A072047.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A044432.P5964800957522265017

`2*a(n-1)+A005614(n)` with `a(0)=1`
-/

namespace A044432.P5964800957522265017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A005614 n

end

end A044432.P5964800957522265017

noncomputable section

/-- A044432: a(n) is the number whose base-2 representation is d(0)d(1)...d(n), where d=A005614 (the infinite Fibonacci word).

Offset 0, canonical program `A044432.P5964800957522265017`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A044432 (n : ℕ) : ℤ :=
  A044432.P5964800957522265017.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A044432.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A045819.P6609454256046327521

`2*A045823(n)`
-/

namespace A045819.P6609454256046327521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A045823 n

end

end A045819.P6609454256046327521

noncomputable section

/-- A045819: Theta series of E_8 lattice with respect to midpoint of edge.

Offset 0, canonical program `A045819.P6609454256046327521`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A045819 (n : ℕ) : ℤ :=
  A045819.P6609454256046327521.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A045819.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A045948.P12134323424524739817

`A003418(n+1)/A034386(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A045948.P12134323424524739817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 (n + 1) : ℚ) / (A034386 (n + 1) : ℚ)

end

end A045948.P12134323424524739817

noncomputable section

/-- A045948: a(n) = A003418(n)/A034386(n).

Offset 1, canonical program `A045948.P12134323424524739817`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A045948 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A045948.P12134323424524739817.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A045948.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A046665.P1080562192971006030

`A006530(n+1)-A020639(n+1)`
-/

namespace A046665.P1080562192971006030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - A020639 (n + 1)

end

end A046665.P1080562192971006030

noncomputable section

/-- A046665: Largest prime divisor of n - smallest prime divisor of n (a(1)=0).

Offset 1, canonical program `A046665.P1080562192971006030`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046665 (n : ℕ) : ℤ :=
  A046665.P1080562192971006030.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046665.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A046667.P10821974378571257444

`A046666(n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046667.P10821974378571257444
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046666 (n + 2) : ℚ) / 2

end

end A046667.P10821974378571257444

noncomputable section

/-- A046667: a(n) = A046666(n)/2.

Offset 2, canonical program `A046667.P10821974378571257444`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046667 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A046667.P10821974378571257444.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046667.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A046692.P11257548500229714198

`∑{#}[n, gcd(#+1, n+1)*A007427(gcd(#+1, n+1))]`
-/

namespace A046692.P11257548500229714198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.gcd (k + 1) (n + 1) : ℤ) * A007427 (Nat.gcd (k + 1) (n + 1))

end

end A046692.P11257548500229714198

noncomputable section

/-- A046692: Dirichlet inverse of sigma function (A000203).

Offset 1, canonical program `A046692.P11257548500229714198`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046692 (n : ℕ) : ℤ :=
  A046692.P11257548500229714198.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046692.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A046818.P4833358550115723064

`A000120(3*n+1)`
-/

namespace A046818.P4833358550115723064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (3 * n + 1)

end

end A046818.P4833358550115723064

noncomputable section

/-- A046818: Number of 1's in binary expansion of 3n+1.

Offset 0, canonical program `A046818.P4833358550115723064`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046818 (n : ℕ) : ℤ :=
  A046818.P4833358550115723064.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046818.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A046820.P8521944609786113338

`A000120(5*n)`
-/

namespace A046820.P8521944609786113338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (5 * n)

end

end A046820.P8521944609786113338

noncomputable section

/-- A046820: Number of 1's in binary expansion of 5n.

Offset 0, canonical program `A046820.P8521944609786113338`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046820 (n : ℕ) : ℤ :=
  A046820.P8521944609786113338.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046820.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A046885.P1063669167236759791

`(A046748(n+1)-5^n)/2`
-/

namespace A046885.P1063669167236759791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046748 (n + 1) - (5 ^ n : ℤ) : ℚ) / 2

end

end A046885.P1063669167236759791

noncomputable section

/-- A046885: Row sums of triangle A046658.

Offset 1, canonical program `A046885.P1063669167236759791`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046885 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A046885.P1063669167236759791.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046885.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A046970.P18046929235984925317

`A023900(n+1)*A048250(n+1)`
-/

namespace A046970.P18046929235984925317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023900 (n + 1) * A048250 (n + 1)

end

end A046970.P18046929235984925317

noncomputable section

/-- A046970: Dirichlet inverse of the Jordan function J_2 (A007434).

Offset 1, canonical program `A046970.P18046929235984925317`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046970 (n : ℕ) : ℤ :=
  A046970.P18046929235984925317.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046970.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A048673.P12408119014961415605

`(A003961(n+1)+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048673.P12408119014961415605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003961 (n + 1) + 1 : ℚ) / 2

end

end A048673.P12408119014961415605

noncomputable section

/-- A048673: Permutation of natural numbers: a(n) = (A003961(n)+1) / 2 [where A003961(n) shifts the prime factorization of n one step towards larger primes].

Offset 1, canonical program `A048673.P12408119014961415605`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A048673 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A048673.P12408119014961415605.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A048673.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A049090.P1203215937391654981

`A006450(A006450(n+1))`
-/

namespace A049090.P1203215937391654981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A006450 (n + 1)).toNat

end

end A049090.P1203215937391654981

noncomputable section

/-- A049090: Primes for which A049076 >= 4.

Offset 1, canonical program `A049090.P1203215937391654981`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049090 (n : ℕ) : ℤ :=
  A049090.P1203215937391654981.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049090.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A049236.P12657372269658951537

`A001221(A052147(n+1))`
-/

namespace A049236.P12657372269658951537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A052147 (n + 1)).toNat

end

end A049236.P12657372269658951537

noncomputable section

/-- A049236: a(n) is the number of distinct prime factors of prime(n) + 2.

Offset 1, canonical program `A049236.P12657372269658951537`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049236 (n : ℕ) : ℤ :=
  A049236.P12657372269658951537.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049236.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A049457.P8150701209677912842

`A007913((n+1)²+4*(n+1))`
-/

namespace A049457.P8150701209677912842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 ((n + 1) ^ 2 + 4 * (n + 1))

end

end A049457.P8150701209677912842

noncomputable section

/-- A049457: Least positive integer k such that the number having periodic continued fraction [ 1,m,1,m,1,m,... ] is of form (a+b*sqrt(k))/c, where a,b,c are positive integers.

Offset 1, canonical program `A049457.P8150701209677912842`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049457 (n : ℕ) : ℤ :=
  A049457.P8150701209677912842.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049457.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A049614.P5818696899068743169

`A000142(n)/A034386(n)`
-/

namespace A049614.P5818696899068743169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A034386 n : ℚ)

end

end A049614.P5818696899068743169

noncomputable section

/-- A049614: n! divided by its squarefree kernel.

Offset 0, canonical program `A049614.P5818696899068743169`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049614 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A049614.P5818696899068743169.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049614.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A049847.P18432106637915205916

`(2*(n+2)+1-A151799(2*(n+2)+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A049847.P18432106637915205916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 2) + 1 : ℤ) - A151799 (2 * (n + 2) + 1) : ℚ) / 2

end

end A049847.P18432106637915205916

noncomputable section

/-- A049847: a(n) = (2*n + 1 - prevprime(2*n+1))/2.

Offset 2, canonical program `A049847.P18432106637915205916`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049847 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A049847.P18432106637915205916.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A049847.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A050315.P9779618519270750145

`A000110(A000120(n))`
-/

namespace A050315.P9779618519270750145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A000120 n).toNat

end

end A050315.P9779618519270750145

noncomputable section

/-- A050315: Main diagonal of A050314.

Offset 0, canonical program `A050315.P9779618519270750145`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050315 (n : ℕ) : ℤ :=
  A050315.P9779618519270750145.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050315.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A050476.P4852240921440524385

`A000984(n)+5*A001791(n)`
-/

namespace A050476.P4852240921440524385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + 5 * A001791 n

end

end A050476.P4852240921440524385

noncomputable section

/-- A050476: a(n) = C(n)*(6*n + 1) where C(n) = Catalan numbers (A000108).

Offset 0, canonical program `A050476.P4852240921440524385`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050476 (n : ℕ) : ℤ :=
  A050476.P4852240921440524385.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050476.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A050477.P1271674813469624088

`A000984(n)+6*A001791(n)`
-/

namespace A050477.P1271674813469624088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + 6 * A001791 n

end

end A050477.P1271674813469624088

noncomputable section

/-- A050477: a(n) = C(n)*(7*n + 1) where C(n) = Catalan numbers (A000108).

Offset 0, canonical program `A050477.P1271674813469624088`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050477 (n : ℕ) : ℤ :=
  A050477.P1271674813469624088.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050477.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A050478.P11948312383121739126

`A000984(n)+7*A001791(n)`
-/

namespace A050478.P11948312383121739126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + 7 * A001791 n

end

end A050478.P11948312383121739126

noncomputable section

/-- A050478: a(n) = C(n)*(8*n+1) where C(n) = Catalan numbers (A000108).

Offset 0, canonical program `A050478.P11948312383121739126`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050478 (n : ℕ) : ℤ :=
  A050478.P11948312383121739126.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050478.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A050479.P17354006399765808413

`A000984(n)+8*A001791(n)`
-/

namespace A050479.P17354006399765808413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + 8 * A001791 n

end

end A050479.P17354006399765808413

noncomputable section

/-- A050479: a(n) = C(n)*(9*n + 1) where C(n) = Catalan numbers (A000108).

Offset 0, canonical program `A050479.P17354006399765808413`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050479 (n : ℕ) : ℤ :=
  A050479.P17354006399765808413.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050479.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A050489.P16526552866551306306

`A000984(n)+9*A001791(n)`
-/

namespace A050489.P16526552866551306306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + 9 * A001791 n

end

end A050489.P16526552866551306306

noncomputable section

/-- A050489: a(n) = C(n)*(10*n + 1) where C(n) = Catalan numbers (A000108).

Offset 0, canonical program `A050489.P16526552866551306306`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050489 (n : ℕ) : ℤ :=
  A050489.P16526552866551306306.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050489.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A050493.P3448081831434903334

`A000120(A000217(n))`
-/

namespace A050493.P3448081831434903334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000217 n).toNat

end

end A050493.P3448081831434903334

noncomputable section

/-- A050493: a(n) = sum of binary digits of n-th triangular number.

Offset 0, canonical program `A050493.P3448081831434903334`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050493 (n : ℕ) : ℤ :=
  A050493.P3448081831434903334.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050493.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A051128.P16009406906113116031

`A004736(n+1)^A002260(n+1)`
-/

namespace A051128.P16009406906113116031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) ^ (A002260 (n + 1) : ℤ)

end

end A051128.P16009406906113116031

noncomputable section

/-- A051128: Table T(n,k) = n^k read by upwards antidiagonals (n >= 1, k >= 1).

Offset 1, canonical program `A051128.P16009406906113116031`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051128 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051128.P16009406906113116031.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051128.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A051543.P13545436261029071682

`A025555(n+2)/A025555(n+1)`
-/

namespace A051543.P13545436261029071682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025555 (n + 2) : ℚ) / (A025555 (n + 1) : ℚ)

end

end A051543.P13545436261029071682

noncomputable section

/-- A051543: Quotients of consecutive values of lcm of first n triangular numbers (A000217).

Offset 1, canonical program `A051543.P13545436261029071682`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051543 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051543.P13545436261029071682.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051543.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A051944.P8157116428899209073

`A000984(n)+3*A001791(n)`
-/

namespace A051944.P8157116428899209073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + 3 * A001791 n

end

end A051944.P8157116428899209073

noncomputable section

/-- A051944: a(n) = C(n)*(4*n+1) where C(n) = Catalan numbers (A000108).

Offset 0, canonical program `A051944.P8157116428899209073`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051944 (n : ℕ) : ℤ :=
  A051944.P8157116428899209073.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051944.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A051945.P12563148972350424108

`A000984(n)+4*A001791(n)`
-/

namespace A051945.P12563148972350424108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + 4 * A001791 n

end

end A051945.P12563148972350424108

noncomputable section

/-- A051945: a(n) = C(n)*(5*n+1) where C(n) = Catalan numbers (A000108).

Offset 0, canonical program `A051945.P12563148972350424108`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051945 (n : ℕ) : ℤ :=
  A051945.P12563148972350424108.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051945.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A052126.P1944428405920482243

`(n+1)/A006530(n+1)`
-/

namespace A052126.P1944428405920482243
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A006530 (n + 1) : ℚ)

end

end A052126.P1944428405920482243

noncomputable section

/-- A052126: a(1) = 1; for n>1, a(n)=n/(greatest prime dividing n).

Offset 1, canonical program `A052126.P1944428405920482243`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052126 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A052126.P1944428405920482243.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052126.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A052646.P275097972406057592

`n!*A000071(n+3)`
-/

namespace A052646.P275097972406057592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A000071 (n + 3)

end

end A052646.P275097972406057592

noncomputable section

/-- A052646: E.g.f. 1/((1-x)(1-x-x^2)).

Offset 0, canonical program `A052646.P275097972406057592`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052646 (n : ℕ) : ℤ :=
  A052646.P275097972406057592.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052646.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A052660.P2669648298003677181

`n!*A001611(n+1)`
-/

namespace A052660.P2669648298003677181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A001611 (n + 1)

end

end A052660.P2669648298003677181

noncomputable section

/-- A052660: Expansion of e.g.f. (2-2*x-x^2)/((1-x)*(1-x-x^2)).

Offset 0, canonical program `A052660.P2669648298003677181`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052660 (n : ℕ) : ℤ :=
  A052660.P2669648298003677181.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052660.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A052795.P17977277070724234113

`A000142(n)*A002295(n)`
-/

namespace A052795.P17977277070724234113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A002295 n

end

end A052795.P17977277070724234113

noncomputable section

/-- A052795: a(n) = (6*n)!/(5*n+1)!.

Offset 0, canonical program `A052795.P17977277070724234113`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052795 (n : ℕ) : ℤ :=
  A052795.P17977277070724234113.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052795.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053144.P18068775638831871522

`A002110(n+1)-A005867(n+1)`
-/

namespace A053144.P18068775638831871522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) - A005867 (n + 1)

end

end A053144.P18068775638831871522

noncomputable section

/-- A053144: Cototient of the n-th primorial number.

Offset 1, canonical program `A053144.P18068775638831871522`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053144 (n : ℕ) : ℤ :=
  A053144.P18068775638831871522.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053144.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053164.P6072530198200345480

`A008835(n+1)^(1/4)`
-/

namespace A053164.P6072530198200345480
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A008835 (n + 1) : ℝ) ^ ((1 : ℚ) / 4 : ℝ)

end

end A053164.P6072530198200345480

noncomputable section

/-- A053164: 4th root of largest 4th power dividing n.

Offset 1, canonical program `A053164.P6072530198200345480`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053164 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053164.P6072530198200345480.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053164.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053165.P13091499758417546177

`(n+1)/A008835(n+1)`
-/

namespace A053165.P13091499758417546177
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A008835 (n + 1) : ℚ)

end

end A053165.P13091499758417546177

noncomputable section

/-- A053165: 4th-power-free part of n.

Offset 1, canonical program `A053165.P13091499758417546177`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053165 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053165.P13091499758417546177.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053165.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053167.P8322437054193827478

`((n+1)*A007913(n+1))²/A008835((n+1)*A007913(n+1))`
-/

namespace A053167.P8322437054193827478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1 : ℤ) * A007913 (n + 1)) ^ 2 : ℚ) / (A008835 ((n + 1 : ℤ) * A007913 (n + 1)).toNat : ℚ)

end

end A053167.P8322437054193827478

noncomputable section

/-- A053167: Smallest 4th power divisible by n.

Offset 1, canonical program `A053167.P8322437054193827478`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053167 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053167.P8322437054193827478.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053167.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053838.P12960240221396794079

`A010872(A053735(n))`
-/

namespace A053838.P12960240221396794079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A053735 n).toNat

end

end A053838.P12960240221396794079

noncomputable section

/-- A053838: a(n) = (sum of digits of n written in base 3) modulo 3.

Offset 0, canonical program `A053838.P12960240221396794079`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053838 (n : ℕ) : ℤ :=
  A053838.P12960240221396794079.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053838.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053839.P2067355896077085715

`A010873(A053737(n))`
-/

namespace A053839.P2067355896077085715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A053737 n).toNat

end

end A053839.P2067355896077085715

noncomputable section

/-- A053839: a(n) = (sum of digits of n written in base 4) modulo 4.

Offset 0, canonical program `A053839.P2067355896077085715`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053839 (n : ℕ) : ℤ :=
  A053839.P2067355896077085715.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053839.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053840.P4860895383705530862

`A010874(A053824(n))`
-/

namespace A053840.P4860895383705530862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010874 (A053824 n).toNat

end

end A053840.P4860895383705530862

noncomputable section

/-- A053840: (Sum of digits of n written in base 5) modulo 5.

Offset 0, canonical program `A053840.P4860895383705530862`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053840 (n : ℕ) : ℤ :=
  A053840.P4860895383705530862.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053840.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053841.P1470426052583301090

`A010875(A053827(n))`
-/

namespace A053841.P1470426052583301090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010875 (A053827 n).toNat

end

end A053841.P1470426052583301090

noncomputable section

/-- A053841: (Sum of digits of n written in base 6) modulo 6.

Offset 0, canonical program `A053841.P1470426052583301090`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053841 (n : ℕ) : ℤ :=
  A053841.P1470426052583301090.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053841.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053843.P17953415486736752166

`A010877(A053829(n))`
-/

namespace A053843.P17953415486736752166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010877 (A053829 n).toNat

end

end A053843.P17953415486736752166

noncomputable section

/-- A053843: (Sum of digits of n written in base 8) modulo 8.

Offset 0, canonical program `A053843.P17953415486736752166`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053829, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053843 (n : ℕ) : ℤ :=
  A053843.P17953415486736752166.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053829, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053843.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A053867.P619439304857458615

`A001065(n+1)%2`
-/

namespace A053867.P619439304857458615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001065 (n + 1)) 2

end

end A053867.P619439304857458615

noncomputable section

/-- A053867: Parity of sum of divisors of n less than n.

Offset 1, canonical program `A053867.P619439304857458615`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053867 (n : ℕ) : ℤ :=
  A053867.P619439304857458615.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053867.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A054576.P10557376743388480079

`A032742(A032742(n+1))`
-/

namespace A054576.P10557376743388480079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A032742 (n + 1)).toNat

end

end A054576.P10557376743388480079

noncomputable section

/-- A054576: Largest proper factor of the largest proper factor of n.

Offset 1, canonical program `A054576.P10557376743388480079`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054576 (n : ℕ) : ℤ :=
  A054576.P10557376743388480079.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054576.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A054652.P17368560212762667573

`n!*A002720(n)`
-/

namespace A054652.P17368560212762667573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A002720 n

end

end A054652.P17368560212762667573

noncomputable section

/-- A054652: Number of acyclic orientations of the Hamming graph (K_2) x (K_n).

Offset 0, canonical program `A054652.P17368560212762667573`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054652 (n : ℕ) : ℤ :=
  A054652.P17368560212762667573.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054652.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A054763.P11453275678035021289

`A001223(n+1)%6`
-/

namespace A054763.P11453275678035021289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1)) 6

end

end A054763.P11453275678035021289

noncomputable section

/-- A054763: Residues of consecutive prime differences modulo 6.

Offset 1, canonical program `A054763.P11453275678035021289`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054763 (n : ℕ) : ℤ :=
  A054763.P11453275678035021289.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054763.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A054868.P12564420483956128132

`A000120(A000120(n))`
-/

namespace A054868.P12564420483956128132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000120 n).toNat

end

end A054868.P12564420483956128132

noncomputable section

/-- A054868: Sum of bits of sum of bits of n: a(n) = wt(wt(n)).

Offset 0, canonical program `A054868.P12564420483956128132`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054868 (n : ℕ) : ℤ :=
  A054868.P12564420483956128132.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054868.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A054992.P12592111826039149461

`A046051(2*(n+1))-A046051(n+1)`
-/

namespace A054992.P12592111826039149461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046051 (2 * (n + 1)) - A046051 (n + 1)

end

end A054992.P12592111826039149461

noncomputable section

/-- A054992: Number of prime factors of 2^n + 1 (counted with multiplicity).

Offset 1, canonical program `A054992.P12592111826039149461`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054992 (n : ℕ) : ℤ :=
  A054992.P12592111826039149461.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054992.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055204.P17370574123234970740

`(n+1)!/A055071(n+1)`
-/

namespace A055204.P17370574123234970740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℚ) / (A055071 (n + 1) : ℚ)

end

end A055204.P17370574123234970740

noncomputable section

/-- A055204: Squarefree part of n!: n! divided by its largest square divisor.

Offset 1, canonical program `A055204.P17370574123234970740`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055204 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A055204.P17370574123234970740.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055204.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055229.P14192550897555320768

`gcd(A008833(n+1), A007913(n+1))`
-/

namespace A055229.P14192550897555320768
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008833 (n + 1)) (A007913 (n + 1))

end

end A055229.P14192550897555320768

noncomputable section

/-- A055229: Greatest common divisor of largest square dividing n and squarefree part of n.

Offset 1, canonical program `A055229.P14192550897555320768`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055229 (n : ℕ) : ℤ :=
  (A055229.P14192550897555320768.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055229.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055231.P8962300905713718501

`A007947(n+1)/A071773(n+1)`
-/

namespace A055231.P8962300905713718501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) : ℚ) / (A071773 (n + 1) : ℚ)

end

end A055231.P8962300905713718501

noncomputable section

/-- A055231: Powerfree part of n: product of primes that divide n only once.

Offset 1, canonical program `A055231.P8962300905713718501`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055231 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A055231.P8962300905713718501.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055231.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055396.P17826085050628259744

`A049084(A020639(n+1))`
-/

namespace A055396.P17826085050628259744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A020639 (n + 1)).toNat

end

end A055396.P17826085050628259744

noncomputable section

/-- A055396: Smallest prime dividing n is a(n)-th prime (a(1)=0).

Offset 1, canonical program `A055396.P17826085050628259744`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055396 (n : ℕ) : ℤ :=
  A055396.P17826085050628259744.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055396.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055491.P10975517249915323208

`A007913(n+1)²`
-/

namespace A055491.P10975517249915323208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1) ^ 2

end

end A055491.P10975517249915323208

noncomputable section

/-- A055491: Smallest square divisible by n divided by largest square which divides n.

Offset 1, canonical program `A055491.P10975517249915323208`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055491 (n : ℕ) : ℤ :=
  A055491.P10975517249915323208.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055491.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055669.P6290050088216304237

`24*A055670(n+1)`
-/

namespace A055669.P6290050088216304237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  24 * A055670 (n + 1)

end

end A055669.P6290050088216304237

noncomputable section

/-- A055669: Number of prime Hurwitz quaternions of norm prime(n).

Offset 1, canonical program `A055669.P6290050088216304237`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055669 (n : ℕ) : ℤ :=
  A055669.P6290050088216304237.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055669.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055684.P4777645842216541427

`A023022(n+3)-1`
-/

namespace A055684.P4777645842216541427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (n + 3) - 1

end

end A055684.P4777645842216541427

noncomputable section

/-- A055684: Number of different n-pointed stars.

Offset 3, canonical program `A055684.P4777645842216541427`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055684 (n : ℕ) : ℤ :=
  A055684.P4777645842216541427.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055684.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055772.P17344968557640667669

`sqrt(A055071(n+1))`
-/

namespace A055772.P17344968557640667669
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A055071 (n + 1) : ℝ)

end

end A055772.P17344968557640667669

noncomputable section

/-- A055772: Square root of largest square dividing n!.

Offset 1, canonical program `A055772.P17344968557640667669`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055772 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A055772.P17344968557640667669.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055772.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055980.P11010028541122949967

`floor(A001008(n+1)/A002805(n+1))`
-/

namespace A055980.P11010028541122949967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001008 (n + 1) : ℚ) / (A002805 (n + 1) : ℚ)⌋

end

end A055980.P11010028541122949967

noncomputable section

/-- A055980: a(n) = floor(Sum_{i=1..n} 1/i).

Offset 1, canonical program `A055980.P11010028541122949967`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055980 (n : ℕ) : ℤ :=
  A055980.P11010028541122949967.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055980.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056058.P9205737737520577246

`A007913(A001405(n+1))`
-/

namespace A056058.P9205737737520577246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A001405 (n + 1)).toNat

end

end A056058.P9205737737520577246

noncomputable section

/-- A056058: Squarefree part of the n-th central binomial coefficient.

Offset 1, canonical program `A056058.P9205737737520577246`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056058 (n : ℕ) : ℤ :=
  A056058.P9205737737520577246.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056058.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056175.P9200230780470454519

`A001221(A056057(n+1))`
-/

namespace A056175.P9200230780470454519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A056057 (n + 1)).toNat

end

end A056175.P9200230780470454519

noncomputable section

/-- A056175: Number of nonunitary prime divisors of the central binomial coefficient C(n, floor(n/2)) (A001405).

Offset 1, canonical program `A056175.P9200230780470454519`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056175 (n : ℕ) : ℤ :=
  A056175.P9200230780470454519.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056175.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056528.P4442300986705318360

`A004159(A004159(n+1))`
-/

namespace A056528.P4442300986705318360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 (A004159 (n + 1)).toNat

end

end A056528.P4442300986705318360

noncomputable section

/-- A056528: Sum of digits of square of sum of digits of square.

Offset 1, canonical program `A056528.P4442300986705318360`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056528 (n : ℕ) : ℤ :=
  A056528.P4442300986705318360.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056528.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056565.P10357243078553620225

`29*a(n-1)+a(n-2)+(-1)^n*A001657(n)` with `a(0)=1, a(1)=21`
-/

namespace A056565.P10357243078553620225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  29 * a (n - 1) + a (n - 2) + (-1) ^ n * A001657 n

end

end A056565.P10357243078553620225

noncomputable section

/-- A056565: Fibonomial coefficients.

Offset 0, canonical program `A056565.P10357243078553620225`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056565 (n : ℕ) : ℤ :=
  A056565.P10357243078553620225.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056565.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056566.P12632555178412067870

`47*a(n-1)-a(n-2)+(-1)^n*A001658(n)` with `a(0)=1, a(1)=34`
-/

namespace A056566.P12632555178412067870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 34] fun n a =>
  47 * a (n - 1) - a (n - 2) + (-1) ^ n * A001658 n

end

end A056566.P12632555178412067870

noncomputable section

/-- A056566: Fibonomial coefficients.

Offset 0, canonical program `A056566.P12632555178412067870`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056566 (n : ℕ) : ℤ :=
  A056566.P12632555178412067870.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056566.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056571.P16308411225797373877

`A007598(n)²`
-/

namespace A056571.P16308411225797373877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 n ^ 2

end

end A056571.P16308411225797373877

noncomputable section

/-- A056571: Fourth power of Fibonacci numbers A000045.

Offset 0, canonical program `A056571.P16308411225797373877`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056571 (n : ℕ) : ℤ :=
  A056571.P16308411225797373877.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056571.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056612.P14448878183547563608

`A000142(n+1)/A002805(n+1)`
-/

namespace A056612.P14448878183547563608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) : ℚ) / (A002805 (n + 1) : ℚ)

end

end A056612.P14448878183547563608

noncomputable section

/-- A056612: a(n) = gcd(n!, n!*(1 + 1/2 + 1/3 + ... + 1/n)).

Offset 1, canonical program `A056612.P14448878183547563608`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056612 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056612.P14448878183547563608.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056612.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056670.P13113877994164587281

`A006530(A056057(n+1))`
-/

namespace A056670.P13113877994164587281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A056057 (n + 1)).toNat

end

end A056670.P13113877994164587281

noncomputable section

/-- A056670: Largest non-unitary prime factor of A001405(n) = binomial(n, floor(n/2)), or 1 if no such prime exists.

Offset 1, canonical program `A056670.P13113877994164587281`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056670 (n : ℕ) : ℤ :=
  A056670.P13113877994164587281.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056670.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056790.P5110018989701522880

`A006530(A056788(n+1))`
-/

namespace A056790.P5110018989701522880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A056788 (n + 1)).toNat

end

end A056790.P5110018989701522880

noncomputable section

/-- A056790: Greatest prime factor of n^n + (n+1)^(n+1).

Offset 0, canonical program `A056790.P5110018989701522880`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056790 (n : ℕ) : ℤ :=
  A056790.P5110018989701522880.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056790.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056791.P10588008937732959129

`A000120(n)+A070939(n)`
-/

namespace A056791.P10588008937732959129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + A070939 n

end

end A056791.P10588008937732959129

noncomputable section

/-- A056791: Weight of binary expansion of n + length of binary expansion of n.

Offset 0, canonical program `A056791.P10588008937732959129`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056791 (n : ℕ) : ℤ :=
  A056791.P10588008937732959129.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056791.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056792.P13266386025487519892

`A000120(n)+A070939(n)-1`
-/

namespace A056792.P13266386025487519892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + A070939 n - 1

end

end A056792.P13266386025487519892

noncomputable section

/-- A056792: Minimal number of steps to get from 0 to n by (a) adding 1 or (b) multiplying by 2.

Offset 0, canonical program `A056792.P13266386025487519892`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056792 (n : ℕ) : ℤ :=
  A056792.P13266386025487519892.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056792.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056839.P9485991888657918283

`A007913(A003418(n))`
-/

namespace A056839.P9485991888657918283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A003418 n).toNat

end

end A056839.P9485991888657918283

noncomputable section

/-- A056839: Squarefree part of lcm(1,...,n).

Offset 0, canonical program `A056839.P9485991888657918283`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056839 (n : ℕ) : ℤ :=
  A056839.P9485991888657918283.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056839.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056927.P15198729554865341557

`A000290(n+2)-A053001(n+2)`
-/

namespace A056927.P15198729554865341557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 2) - A053001 (n + 2)

end

end A056927.P15198729554865341557

noncomputable section

/-- A056927: Difference between n^2 and largest prime less than n^2.

Offset 2, canonical program `A056927.P15198729554865341557`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056927 (n : ℕ) : ℤ :=
  A056927.P15198729554865341557.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056927.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057023.P16348844648520426339

`A000265(A006093(n+1))`
-/

namespace A057023.P16348844648520426339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A006093 (n + 1)).toNat

end

end A057023.P16348844648520426339

noncomputable section

/-- A057023: Largest odd factor of (n-th prime-1); k when n-th prime is written as k*2^m+1 [with k odd].

Offset 1, canonical program `A057023.P16348844648520426339`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057023 (n : ℕ) : ℤ :=
  A057023.P16348844648520426339.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057023.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057061.P8781047681454840188

`A004736(A000040(n+1))`
-/

namespace A057061.P8781047681454840188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A000040 (n + 1)).toNat

end

end A057061.P8781047681454840188

noncomputable section

/-- A057061: a(n) = number of the column of (R(i,j)) that contains prime(n), where R(i,j) is the rectangle with antidiagonals 1; 2,3; 4,5,6; ...

Offset 1, canonical program `A057061.P8781047681454840188`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057061 (n : ℕ) : ℤ :=
  A057061.P8781047681454840188.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057061.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057131.P9189334889060454335

`6*A057130(n+1)-1`
-/

namespace A057131.P9189334889060454335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A057130 (n + 1) - 1

end

end A057131.P9189334889060454335

noncomputable section

/-- A057131: One less than six times product of first n primes of form 6k-1.

Offset 1, canonical program `A057131.P9189334889060454335`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057131 (n : ℕ) : ℤ :=
  A057131.P9189334889060454335.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057131.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057212.P15780615681694366480

`1-A057211(n+1)`
-/

namespace A057212.P15780615681694366480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A057211 (n + 1)

end

end A057212.P15780615681694366480

noncomputable section

/-- A057212: n-th run has length n.

Offset 1, canonical program `A057212.P15780615681694366480`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057212 (n : ℕ) : ℤ :=
  A057212.P15780615681694366480.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057212.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057467.P15766535263390806898

`gcd(A001223(n+2), A001223(n+1))`
-/

namespace A057467.P15766535263390806898
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001223 (n + 2)) (A001223 (n + 1))

end

end A057467.P15766535263390806898

noncomputable section

/-- A057467: GCD of n-th and (n+1)-st term in the sequence of first differences between primes, A001223.

Offset 1, canonical program `A057467.P15766535263390806898`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057467 (n : ℕ) : ℤ :=
  (A057467.P15766535263390806898.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057467.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057527.P524985246487583325

`a(n-1)*A055462(n)` with `a(0)=1`
-/

namespace A057527.P524985246487583325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A055462 n

end

end A057527.P524985246487583325

noncomputable section

/-- A057527: 4th level factorials: product of first n superduperfactorials.

Offset 0, canonical program `A057527.P524985246487583325`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057527 (n : ℕ) : ℤ :=
  A057527.P524985246487583325.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057527.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057588.P10863952034039063574

`A002110(n+1)-1`
-/

namespace A057588.P10863952034039063574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) - 1

end

end A057588.P10863952034039063574

noncomputable section

/-- A057588: Kummer numbers: -1 + product of first n consecutive primes.

Offset 1, canonical program `A057588.P10863952034039063574`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057588 (n : ℕ) : ℤ :=
  A057588.P10863952034039063574.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057588.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057627.P17607436213288797797

`n+1-A013928(n+2)`
-/

namespace A057627.P17607436213288797797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A013928 (n + 2)

end

end A057627.P17607436213288797797

noncomputable section

/-- A057627: Number of nonsquarefree numbers not exceeding n.

Offset 1, canonical program `A057627.P17607436213288797797`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057627 (n : ℕ) : ℤ :=
  A057627.P17607436213288797797.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057627.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057723.P9092718560045484766

`A007947(n+1)*A000203(A003557(n+1))`
-/

namespace A057723.P9092718560045484766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) * A000203 (A003557 (n + 1)).toNat

end

end A057723.P9092718560045484766

noncomputable section

/-- A057723: Sum of positive divisors of n that are divisible by every prime that divides n.

Offset 1, canonical program `A057723.P9092718560045484766`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057723 (n : ℕ) : ℤ :=
  A057723.P9092718560045484766.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057723.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057835.P14657973214948545378

`A006880(n+1)-A057834(n+1)`
-/

namespace A057835.P14657973214948545378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - A057834 (n + 1)

end

end A057835.P14657973214948545378

noncomputable section

/-- A057835: Difference between pi(10^n) and the integer nearest to 10^n / log(10^n).

Offset 1, canonical program `A057835.P14657973214948545378`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057835 (n : ℕ) : ℤ :=
  A057835.P14657973214948545378.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057835.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057857.P7925582756686219733

`A005867(n)+n`
-/

namespace A057857.P7925582756686219733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005867 n + (n : ℤ)

end

end A057857.P7925582756686219733

noncomputable section

/-- A057857: Number of residue classes modulo n-th primorial number which contain a prime.

Offset 0, canonical program `A057857.P7925582756686219733`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057857 (n : ℕ) : ℤ :=
  A057857.P7925582756686219733.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057857.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057953.P15661035165603541200

`A046051(3*(n+1))`
-/

namespace A057953.P15661035165603541200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046051 (3 * (n + 1))

end

end A057953.P15661035165603541200

noncomputable section

/-- A057953: Number of prime factors of 8^n - 1 (counted with multiplicity).

Offset 1, canonical program `A057953.P15661035165603541200`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057953 (n : ℕ) : ℤ :=
  A057953.P15661035165603541200.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057953.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057957.P2044955254362379841

`A046051(2*(n+1))`
-/

namespace A057957.P2044955254362379841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046051 (2 * (n + 1))

end

end A057957.P2044955254362379841

noncomputable section

/-- A057957: Number of prime factors of 4^n - 1 (counted with multiplicity).

Offset 1, canonical program `A057957.P2044955254362379841`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057957 (n : ℕ) : ℤ :=
  A057957.P2044955254362379841.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057957.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A058220.P17014344912578400484

`A013603(2^(n+1))`
-/

namespace A058220.P17014344912578400484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013603 (2 ^ (n + 1))

end

end A058220.P17014344912578400484

noncomputable section

/-- A058220: Ultra-useful primes: smallest k such that 2^(2^n) - k is prime.

Offset 1, canonical program `A058220.P17014344912578400484`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A058220 (n : ℕ) : ℤ :=
  A058220.P17014344912578400484.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A058220.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A058250.P7078996756873702717

`gcd(A002110(n), A005867(n))`
-/

namespace A058250.P7078996756873702717
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002110 n) (A005867 n)

end

end A058250.P7078996756873702717

noncomputable section

/-- A058250: GCD of n-th primorial number and its totient.

Offset 0, canonical program `A058250.P7078996756873702717`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A058250 (n : ℕ) : ℤ :=
  (A058250.P7078996756873702717.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A058250.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A058251.P2816861864388605484

`lcm(A002110(n), A005867(n))`
-/

namespace A058251.P2816861864388605484
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002110 n) (A005867 n)

end

end A058251.P2816861864388605484

noncomputable section

/-- A058251: LCM of n-th primorial number and its Euler totient.

Offset 0, canonical program `A058251.P2816861864388605484`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A058251 (n : ℕ) : ℤ :=
  (A058251.P2816861864388605484.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A058251.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A059591.P11025850722583355818

`A007913(n²+1)`
-/

namespace A059591.P11025850722583355818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n ^ 2 + 1)

end

end A059591.P11025850722583355818

noncomputable section

/-- A059591: Squarefree part of n^2+1.

Offset 0, canonical program `A059591.P11025850722583355818`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A059591 (n : ℕ) : ℤ :=
  A059591.P11025850722583355818.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A059591.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A059964.P10418458714738563554

`a(n-A151799(n+1))+a(n+1-A151799(n+1))` with `a(0)=1, a(1)=1`
-/

namespace A059964.P10418458714738563554
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a ((n : ℤ) - A151799 (n + 1)).toNat + a ((n + 1 : ℤ) - A151799 (n + 1)).toNat

end

end A059964.P10418458714738563554

noncomputable section

/-- A059964: a(1) = 1, a(2) = 1, a(n) = a(n-p) + a((n+1)-p), n > 2, where p is the largest prime less than n.

Offset 1, canonical program `A059964.P10418458714738563554`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A059964 (n : ℕ) : ℤ :=
  (A059964.P10418458714738563554.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A059964.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A059974.P9096171126070732992

`a(A151799(n+1)-1)+a(A151799(A151799(n+1))-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A059974.P9096171126070732992
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (A151799 (n + 1) - 1).toNat + a (A151799 (A151799 (n + 1)).toNat - 1).toNat

end

end A059974.P9096171126070732992

noncomputable section

/-- A059974: a(n)=a(p)+a(q) where p and q are the two primes less than n and closest to n; with a(1)=1, a(2)=1, a(3) = 1.

Offset 1, canonical program `A059974.P9096171126070732992`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A059974 (n : ℕ) : ℤ :=
  (A059974.P9096171126070732992.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A059974.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060389.P323680034055948747

`A002110(n-1)*A286624(n)+a(n-3)` with `a(0)=2, a(1)=8, a(2)=38`
-/

namespace A060389.P323680034055948747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 8, 38] fun n a =>
  A002110 (n - 1) * A286624 n + a (n - 3)

end

end A060389.P323680034055948747

noncomputable section

/-- A060389: a(1)=p_1, a(2)=p_1 + p_1*p_2, a(3)=p_1 + p_1*p_2 + p_1*p_2*p_3, ... where p_i is the i-th prime.

Offset 1, canonical program `A060389.P323680034055948747`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060389 (n : ℕ) : ℤ :=
  A060389.P323680034055948747.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060389.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060432.P9064666053418794146

`A000330(A003056(n+1))+(A003056(n+1)+1)*(n+1-A057944(n+1))`
-/

namespace A060432.P9064666053418794146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (A003056 (n + 1)).toNat + (A003056 (n + 1) + 1) * ((n + 1 : ℤ) - A057944 (n + 1))

end

end A060432.P9064666053418794146

noncomputable section

/-- A060432: Partial sums of A002024.

Offset 1, canonical program `A060432.P9064666053418794146`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060432 (n : ℕ) : ℤ :=
  A060432.P9064666053418794146.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060432.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060542.P12410524968826904241

`A006480(n+1)/6`
-/

namespace A060542.P12410524968826904241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006480 (n + 1) : ℚ) / 6

end

end A060542.P12410524968826904241

noncomputable section

/-- A060542: a(n) = (1/6)*multinomial(3*n;n,n,n).

Offset 1, canonical program `A060542.P12410524968826904241`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060542 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A060542.P12410524968826904241.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060542.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060549.P14112489990380296126

`A060546(n+1)-A060548(n+1)`
-/

namespace A060549.P14112489990380296126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 (n + 1) - A060548 (n + 1)

end

end A060549.P14112489990380296126

noncomputable section

/-- A060549: a(n) is the number of distinct patterns (modulo geometric D3-operations) with strict median-reflective (palindrome) symmetry (i.e., having no other symmetry) which can be formed by an equilateral triangular arrangement of closely packed black and white cells satisfying the local matching rule of Pascal's triangle modulo 2, where n is the number of cells in each edge of the arrangement. The matching rule is such that any elementary top-down triangle of three neighboring cells in the arrangement contains either one or three white cells.

Offset 1, canonical program `A060549.P14112489990380296126`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060549 (n : ℕ) : ℤ :=
  A060549.P14112489990380296126.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060549.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060550.P2251018908041164968

`(A060547(n+1)-A060548(n+1))/2`
-/

namespace A060550.P2251018908041164968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060547 (n + 1) - A060548 (n + 1) : ℚ) / 2

end

end A060550.P2251018908041164968

noncomputable section

/-- A060550: a(n) is the number of distinct patterns (modulo geometric D_3-operations) with no other than strict 120-degree rotational symmetry which can be formed by an equilateral triangular arrangement of closely packed black and white cells satisfying the local matching rule of Pascal's triangle modulo 2, where n is the number of cells in each edge of the arrangement.

Offset 1, canonical program `A060550.P2251018908041164968`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060550 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A060550.P2251018908041164968.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060550.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060551.P6924873238948629771

`A000079(n+1)-3*A060546(n+1)-A060547(n+1)+3*A060548(n+1)`
-/

namespace A060551.P6924873238948629771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - 3 * A060546 (n + 1) - A060547 (n + 1) + 3 * A060548 (n + 1)

end

end A060551.P6924873238948629771

noncomputable section

/-- A060551: a(n) is the number of nonsymmetric patterns (no reflective, nor rotational symmetry) which may be formed by an equilateral triangular arrangement of closely packed black and white cells satisfying the local matching rule of Pascal's triangle modulo 2, where n is the number of cells in each edge of the arrangement. The matching rule is such that any elementary top-down triangle of three neighboring cells in the arrangement contains either one or three white cells.

Offset 1, canonical program `A060551.P6924873238948629771`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060551 (n : ℕ) : ℤ :=
  A060551.P6924873238948629771.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060551.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060552.P4431457088495515140

`(A000079(n)-A060547(n+1)/2)/3+A060548(n+1)/2-A060546(n+1)/2`
-/

namespace A060552.P4431457088495515140
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A000079 n : ℚ) - (A060547 (n + 1) : ℚ) / 2) / 3 + (A060548 (n + 1) : ℚ) / 2 - (A060546 (n + 1) : ℚ) / 2

end

end A060552.P4431457088495515140

noncomputable section

/-- A060552: a(n) is the number of distinct (modulo geometric D3-operations) nonsymmetric (no reflective nor rotational symmetry) patterns which can be formed by an equilateral triangular arrangement of closely packed black and white cells satisfying the local matching rule of Pascal's triangle modulo 2, where n is the number of cells in each edge of the arrangement. The matching rule is such that any elementary top-down triangle of three neighboring cells in the arrangement contains either one or three white cells.

Offset 1, canonical program `A060552.P4431457088495515140`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060552 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A060552.P4431457088495515140.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060552.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060681.P11747361826650309872

`n+1-A032742(n+1)`
-/

namespace A060681.P11747361826650309872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A032742 (n + 1)

end

end A060681.P11747361826650309872

noncomputable section

/-- A060681: Largest difference between consecutive divisors of n (ordered by size).

Offset 1, canonical program `A060681.P11747361826650309872`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060681 (n : ℕ) : ℤ :=
  A060681.P11747361826650309872.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060681.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060753.P10668017178475688467

`A002110(n)/gcd(A005867(n), A002110(n))`
-/

namespace A060753.P10668017178475688467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 n : ℚ) / (Int.gcd (A005867 n) (A002110 n) : ℚ)

end

end A060753.P10668017178475688467

noncomputable section

/-- A060753: Denominator of 1*2*4*6*...*(prime(n-1)-1) / (2*3*5*7*...*prime(n-1)).

Offset 1, canonical program `A060753.P10668017178475688467`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060753 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A060753.P10668017178475688467.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060753.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060797.P4035583817382841193

`floor(sqrt(A002110(n)))`
-/

namespace A060797.P4035583817382841193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A002110 n)

end

end A060797.P4035583817382841193

noncomputable section

/-- A060797: Integer part of square root of n-th primorial, A002110(n).

Offset 0, canonical program `A060797.P4035583817382841193`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060797 (n : ℕ) : ℤ :=
  A060797.P4035583817382841193.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060797.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060866.P6702575079618569107

`A000203(n+1)+A037213(n+1)`
-/

namespace A060866.P6702575079618569107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + A037213 (n + 1)

end

end A060866.P6702575079618569107

noncomputable section

/-- A060866: Sum of (d+d') over all unordered pairs (d,d') with d*d' = n.

Offset 1, canonical program `A060866.P6702575079618569107`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060866 (n : ℕ) : ℤ :=
  A060866.P6702575079618569107.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060866.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060881.P16432498397085267069

`A002110(n)+A000040(n+1)`
-/

namespace A060881.P16432498397085267069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n + A000040 (n + 1)

end

end A060881.P16432498397085267069

noncomputable section

/-- A060881: a(n) = primorial(n) + prime(n + 1), where primorial(n) = A002110(n).

Offset 0, canonical program `A060881.P16432498397085267069`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060881 (n : ℕ) : ℤ :=
  A060881.P16432498397085267069.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060881.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061019.P3085281496578978067

`(n+1)*A008836(n+1)`
-/

namespace A061019.P3085281496578978067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A008836 (n + 1)

end

end A061019.P3085281496578978067

noncomputable section

/-- A061019: Negate primes in factorization of n.

Offset 1, canonical program `A061019.P3085281496578978067`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061019 (n : ℕ) : ℤ :=
  A061019.P3085281496578978067.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061019.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061020.P12638060660583157143

`∑{d}[n+1, #*A008683(A007913(#))]`
-/

namespace A061020.P12638060660583157143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A008683 (A007913 d).toNat

end

end A061020.P12638060660583157143

noncomputable section

/-- A061020: Negate primes in factorizations of divisors of n, then sum.

Offset 1, canonical program `A061020.P12638060660583157143`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061020 (n : ℕ) : ℤ :=
  A061020.P12638060660583157143.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061020.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061104.P7332019098736278192

`A051885(n²)`
-/

namespace A061104.P7332019098736278192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051885 (n ^ 2)

end

end A061104.P7332019098736278192

noncomputable section

/-- A061104: Smallest number whose sum of digits is n^2.

Offset 0, canonical program `A061104.P7332019098736278192`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061104 (n : ℕ) : ℤ :=
  A061104.P7332019098736278192.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061104.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061213.P18150382600562520076

`A006472(n+2)+1`
-/

namespace A061213.P18150382600562520076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006472 (n + 2) + 1

end

end A061213.P18150382600562520076

noncomputable section

/-- A061213: a(n) = 1 + product of first n positive triangular numbers (A000217).

Offset 1, canonical program `A061213.P18150382600562520076`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061213 (n : ℕ) : ℤ :=
  A061213.P18150382600562520076.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061213.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061285.P10609956706754571851

`sqrt(A034785(n+2)/2)`
-/

namespace A061285.P10609956706754571851
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A034785 (n + 2) : ℚ) / 2 : ℝ)

end

end A061285.P10609956706754571851

noncomputable section

/-- A061285: a(n) = 2^((prime(n) - 1)/2).

Offset 2, canonical program `A061285.P10609956706754571851`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061285 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A061285.P10609956706754571851.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061285.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061286.P17711368514956108922

`2^A006093(n+1)`
-/

namespace A061286.P17711368514956108922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A006093 (n + 1) : ℤ)

end

end A061286.P17711368514956108922

noncomputable section

/-- A061286: Smallest integer for which the number of divisors is the n-th prime.

Offset 1, canonical program `A061286.P17711368514956108922`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061286 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A061286.P17711368514956108922.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061286.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061319.P10407569909786837890

`A061318(n)/4`
-/

namespace A061319.P10407569909786837890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061318 n : ℚ) / 4

end

end A061319.P10407569909786837890

noncomputable section

/-- A061319: Column 4 of A061315.

Offset 0, canonical program `A061319.P10407569909786837890`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061319 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A061319.P10407569909786837890.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061319.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061357.P8691350643323572907

`A045917(n+1)-A010051(n+1)`
-/

namespace A061357.P8691350643323572907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (n + 1) - A010051 (n + 1)

end

end A061357.P8691350643323572907

noncomputable section

/-- A061357: Number of 0<k<n such that n-k and n+k are both primes.

Offset 1, canonical program `A061357.P8691350643323572907`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061357 (n : ℕ) : ℤ :=
  A061357.P8691350643323572907.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061357.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061398.P14693318756630178419

`A013928(A000040(n+2))-A013928(A000040(n+1))-1`
-/

namespace A061398.P14693318756630178419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (A000040 (n + 2)).toNat - A013928 (A000040 (n + 1)).toNat - 1

end

end A061398.P14693318756630178419

noncomputable section

/-- A061398: Number of squarefree integers between prime(n) and prime(n+1).

Offset 1, canonical program `A061398.P14693318756630178419`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061398 (n : ℕ) : ℤ :=
  A061398.P14693318756630178419.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061398.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061537.P7218639686472403361

`(n+1)^(A034444(n+1)/2)`
-/

namespace A061537.P7218639686472403361
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((A034444 (n + 1) : ℚ) / 2 : ℝ)

end

end A061537.P7218639686472403361

noncomputable section

/-- A061537: Product of the unitary divisors of n: a(n) = Product_{d|n, gcd(d,n/d) = 1} d.

Offset 1, canonical program `A061537.P7218639686472403361`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061537 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A061537.P7218639686472403361.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061537.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061593.P3672767219440793987

`17*A027471(n+3)-126*A000244(n+1)+A025169(n+5)`
-/

namespace A061593.P3672767219440793987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A027471 (n + 3) - 126 * A000244 (n + 1) + A025169 (n + 5)

end

end A061593.P3672767219440793987

noncomputable section

/-- A061593: Number of ways to place 2n nonattacking kings on a 4 X 2n chessboard.

Offset 1, canonical program `A061593.P3672767219440793987`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061593 (n : ℕ) : ℤ :=
  A061593.P3672767219440793987.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061593.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061720.P15207056722546151889

`A002110(n+1)-A002110(n)`
-/

namespace A061720.P15207056722546151889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) - A002110 n

end

end A061720.P15207056722546151889

noncomputable section

/-- A061720: First differences of sequence of primorials.

Offset 0, canonical program `A061720.P15207056722546151889`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061720 (n : ℕ) : ℤ :=
  A061720.P15207056722546151889.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061720.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061885.P4567764245783084005

`n+A057944(n)`
-/

namespace A061885.P4567764245783084005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A057944 n

end

end A061885.P4567764245783084005

noncomputable section

/-- A061885: n + largest triangular number less than or equal to n.

Offset 0, canonical program `A061885.P4567764245783084005`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061885 (n : ℕ) : ℤ :=
  A061885.P4567764245783084005.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061885.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062308.P8241217940045893361

`A006530(A034524(n))`
-/

namespace A062308.P8241217940045893361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A034524 n).toNat

end

end A062308.P8241217940045893361

noncomputable section

/-- A062308: Largest prime factor of 11^n+1 (A034524).

Offset 0, canonical program `A062308.P8241217940045893361`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062308 (n : ℕ) : ℤ :=
  A062308.P8241217940045893361.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062308.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062311.P6532593904507289712

`A061358(n!)`
-/

namespace A062311.P6532593904507289712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (Nat.factorial n)

end

end A062311.P6532593904507289712

noncomputable section

/-- A062311: Number of ways writing n! as a sum of two primes.

Offset 0, canonical program `A062311.P6532593904507289712`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062311 (n : ℕ) : ℤ :=
  A062311.P6532593904507289712.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062311.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062347.P18189863648665289925

`A002110(n)%A000040(1+n)`
-/

namespace A062347.P18189863648665289925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002110 n) (A000040 (1 + n))

end

end A062347.P18189863648665289925

noncomputable section

/-- A062347: a(n) = (product of first n primes) modulo prime(n+1).

Offset 0, canonical program `A062347.P18189863648665289925`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062347 (n : ℕ) : ℤ :=
  A062347.P18189863648665289925.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062347.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062378.P530133715863786862

`A003557(A003557(n+1))`
-/

namespace A062378.P530133715863786862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A003557 (n + 1)).toNat

end

end A062378.P530133715863786862

noncomputable section

/-- A062378: n divided by largest cubefree factor of n.

Offset 1, canonical program `A062378.P530133715863786862`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062378 (n : ℕ) : ℤ :=
  A062378.P530133715863786862.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062378.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062447.P5261838897295069790

`A000040(A002110(n))`
-/

namespace A062447.P5261838897295069790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A002110 n).toNat

end

end A062447.P5261838897295069790

noncomputable section

/-- A062447: a(n) = prime(q(n)), where q(n) = A002110(n).

Offset 0, canonical program `A062447.P5261838897295069790`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062447 (n : ℕ) : ℤ :=
  A062447.P5261838897295069790.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062447.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062503.P11230107813318854754

`A000290(A005117(n+1))`
-/

namespace A062503.P11230107813318854754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A005117 (n + 1)).toNat

end

end A062503.P11230107813318854754

noncomputable section

/-- A062503: Squarefree numbers squared.

Offset 1, canonical program `A062503.P11230107813318854754`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062503 (n : ℕ) : ℤ :=
  A062503.P11230107813318854754.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062503.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062590.P15736737728538598181

`A010051(n+1)*A029835(n+1)`
-/

namespace A062590.P15736737728538598181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A029835 (n + 1)

end

end A062590.P15736737728538598181

noncomputable section

/-- A062590: Variation on A029834: a discrete version of the Mangoldt function. If n is prime then floor(log(prime(n))) else 0.

Offset 1, canonical program `A062590.P15736737728538598181`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062590 (n : ℕ) : ℤ :=
  A062590.P15736737728538598181.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062590.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062610.P4050296161301265459

`∑{#}[floor((n+1)/2)-1, A005171(#+1)*A005171(n+1-(#+1))]`
-/

namespace A062610.P4050296161301265459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A005171 (k + 1) * A005171 (n + 1 - (k + 1))

end

end A062610.P4050296161301265459

noncomputable section

/-- A062610: Number of ways of writing n = c1 + c2 with c1 and c2 nonprimes [=1 or composite].

Offset 1, canonical program `A062610.P4050296161301265459`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062610 (n : ℕ) : ℤ :=
  A062610.P4050296161301265459.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062610.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062731.P15391118010266102110

`A000203(n+1)+A054785(n+1)`
-/

namespace A062731.P15391118010266102110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + A054785 (n + 1)

end

end A062731.P15391118010266102110

noncomputable section

/-- A062731: Sum of divisors of 2*n.

Offset 1, canonical program `A062731.P15391118010266102110`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062731 (n : ℕ) : ℤ :=
  A062731.P15391118010266102110.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062731.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062838.P4769683379412633527

`A005117(n+1)^3`
-/

namespace A062838.P4769683379412633527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1) ^ 3

end

end A062838.P4769683379412633527

noncomputable section

/-- A062838: Cubes of squarefree numbers.

Offset 1, canonical program `A062838.P4769683379412633527`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062838 (n : ℕ) : ℤ :=
  A062838.P4769683379412633527.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062838.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062951.P2019372823293054039

`A023022(A005117(n+3))`
-/

namespace A062951.P2019372823293054039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (A005117 (n + 3)).toNat

end

end A062951.P2019372823293054039

noncomputable section

/-- A062951: a(n) = H(A005117(n)) where H(n) is the half-totient function and A005117(n) are the squarefree numbers.

Offset 3, canonical program `A062951.P2019372823293054039`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062951 (n : ℕ) : ℤ :=
  A062951.P2019372823293054039.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062951.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062956.P3129538147120838096

`(n+2)*A023022(n+3)`
-/

namespace A062956.P3129538147120838096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A023022 (n + 3)

end

end A062956.P3129538147120838096

noncomputable section

/-- A062956: a(n) = h(n^2) - h(n), where h(n) is the half-totient function (A023022).

Offset 3, canonical program `A062956.P3129538147120838096`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062956 (n : ℕ) : ℤ :=
  A062956.P3129538147120838096.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062956.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062963.P9104749185217117533

`A008683(n+2)*A023022(n+2)`
-/

namespace A062963.P9104749185217117533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 2) * A023022 (n + 2)

end

end A062963.P9104749185217117533

noncomputable section

/-- A062963: a(n) = mu(n) * H(n) where H(n) is A023022.

Offset 2, canonical program `A062963.P9104749185217117533`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062963 (n : ℕ) : ℤ :=
  A062963.P9104749185217117533.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062963.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062970.P9271376026130432570

`A001923(n)+1`
-/

namespace A062970.P9271376026130432570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001923 n + 1

end

end A062970.P9271376026130432570

noncomputable section

/-- A062970: a(n) = 1 + Sum_{j=1..n} j^j.

Offset 0, canonical program `A062970.P9271376026130432570`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062970 (n : ℕ) : ℤ :=
  A062970.P9271376026130432570.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062970.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A063474.P1256532106464464767

`A023022(A000051(n+1))`
-/

namespace A063474.P1256532106464464767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (A000051 (n + 1)).toNat

end

end A063474.P1256532106464464767

noncomputable section

/-- A063474: Half totient of 2^n+1.

Offset 1, canonical program `A063474.P1256532106464464767`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A063474 (n : ℕ) : ℤ :=
  A063474.P1256532106464464767.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A063474.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A063787.P13236937262237871159

`A000120(n)+1`
-/

namespace A063787.P13236937262237871159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + 1

end

end A063787.P13236937262237871159

noncomputable section

/-- A063787: a(2^k) = k + 1 and a(2^k + i) = 1 + a(i) for k >= 0 and 0 < i < 2^k.

Offset 1, canonical program `A063787.P13236937262237871159`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A063787 (n : ℕ) : ℤ :=
  A063787.P13236937262237871159.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A063787.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064030.P13053883513226172745

`(n+1)!^(A034444((n+1)!)/2)`
-/

namespace A064030.P13053883513226172745
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℝ) ^ ((A034444 (Nat.factorial (n + 1)) : ℚ) / 2 : ℝ)

end

end A064030.P13053883513226172745

noncomputable section

/-- A064030: Product of unitary divisors of n!.

Offset 1, canonical program `A064030.P13053883513226172745`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064030 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A064030.P13053883513226172745.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064030.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064038.P15280687467531965894

`A026741(A000217(n))`
-/

namespace A064038.P15280687467531965894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A000217 n).toNat

end

end A064038.P15280687467531965894

noncomputable section

/-- A064038: Numerator of average number of swaps needed to bubble sort a string of n distinct letters.

Offset 1, canonical program `A064038.P15280687467531965894`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064038 (n : ℕ) : ℤ :=
  A064038.P15280687467531965894.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064038.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064169.P16990074960060079416

`A001008(n+1)-A002805(n+1)`
-/

namespace A064169.P16990074960060079416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001008 (n + 1) - A002805 (n + 1)

end

end A064169.P16990074960060079416

noncomputable section

/-- A064169: Numerator - denominator in n-th harmonic number, 1 + 1/2 + 1/3 + ... + 1/n.

Offset 1, canonical program `A064169.P16990074960060079416`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064169 (n : ℕ) : ℤ :=
  A064169.P16990074960060079416.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064169.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064382.P16123904375842693300

`2^n*A022915(n+1)`
-/

namespace A064382.P16123904375842693300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A022915 (n + 1)

end

end A064382.P16123904375842693300

noncomputable section

/-- A064382: Number of ways to put numbers 1, 2, ..., n*(n+1)/2 in a triangular array of n rows in such a way that each row is increasing or decreasing.

Offset 1, canonical program `A064382.P16123904375842693300`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064382 (n : ℕ) : ℤ :=
  A064382.P16123904375842693300.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064382.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064464.P4731212445350682202

`ceil(log2(A060692(n+1)))`
-/

namespace A064464.P4731212445350682202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A060692 (n + 1) : ℝ)⌉

end

end A064464.P4731212445350682202

noncomputable section

/-- A064464: Binary order (cf. A029837) of the number of parts if 3^n is partitioned into parts of size 2^n as far as possible and into parts of size 1^n (cf. A060692).

Offset 1, canonical program `A064464.P4731212445350682202`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064464 (n : ℕ) : ℤ :=
  A064464.P4731212445350682202.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064464.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064489.P3294584178431202200

`1+A006880(A000040(n+1)-1)`
-/

namespace A064489.P3294584178431202200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A006880 (A000040 (n + 1) - 1).toNat

end

end A064489.P3294584178431202200

noncomputable section

/-- A064489: a(n) is the smallest number m such that prime(m) has prime(n) decimal digits.

Offset 1, canonical program `A064489.P3294584178431202200`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064489 (n : ℕ) : ℤ :=
  A064489.P3294584178431202200.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064489.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064608.P13779215787646709680

`a(n-1)+A034444(n+1)` with `a(0)=1`
-/

namespace A064608.P13779215787646709680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A034444 (n + 1)

end

end A064608.P13779215787646709680

noncomputable section

/-- A064608: Partial sums of A034444: sum of number of unitary divisors from 1 to n.

Offset 1, canonical program `A064608.P13779215787646709680`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064608 (n : ℕ) : ℤ :=
  A064608.P13779215787646709680.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064608.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064631.P16161069675877379103

`A029837(A064630(n+1)+1)`
-/

namespace A064631.P16161069675877379103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A064630 (n + 1) + 1).toNat

end

end A064631.P16161069675877379103

noncomputable section

/-- A064631: a(n) = ceiling(log_2(A064630(n))).

Offset 1, canonical program `A064631.P16161069675877379103`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064631 (n : ℕ) : ℤ :=
  A064631.P16161069675877379103.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064631.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064723.P6925358408302164439

`A006206(A000040(n+1))`
-/

namespace A064723.P6925358408302164439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006206 (A000040 (n + 1)).toNat

end

end A064723.P6925358408302164439

noncomputable section

/-- A064723: (L(p)-1)/p where L() are the Lucas numbers (A000032) and p runs through the primes.

Offset 1, canonical program `A064723.P6925358408302164439`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064723 (n : ℕ) : ℤ :=
  A064723.P6925358408302164439.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064723.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064801.P16911737620259658980

`A004202(n+1)-1`
-/

namespace A064801.P16911737620259658980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004202 (n + 1) - 1

end

end A064801.P16911737620259658980

noncomputable section

/-- A064801: Take 1, skip 2, take 2, skip 3, take 3, etc.

Offset 1, canonical program `A064801.P16911737620259658980`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064801 (n : ℕ) : ℤ :=
  A064801.P16911737620259658980.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064801.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064911.P2167668198483743961

`A010051(A032742(n+1))`
-/

namespace A064911.P2167668198483743961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A032742 (n + 1)).toNat

end

end A064911.P2167668198483743961

noncomputable section

/-- A064911: If n is semiprime (or 2-almost prime) then 1 else 0.

Offset 1, canonical program `A064911.P2167668198483743961`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064911 (n : ℕ) : ℤ :=
  A064911.P2167668198483743961.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064911.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064920.P1052555696704470539

`(n+2)/A006530(n+2)+A006530(n+2)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A064920.P1052555696704470539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A006530 (n + 2) : ℚ) + (A006530 (n + 2) : ℚ) - 1

end

end A064920.P1052555696704470539

noncomputable section

/-- A064920: a(n) = n/gpf(n) + gpf(n) - 1, where gpf = A006530 = greatest prime factor.

Offset 2, canonical program `A064920.P1052555696704470539`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064920 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A064920.P1052555696704470539.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064920.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065039.P4788194488470715228

`n+A054899(n)`
-/

namespace A065039.P4788194488470715228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A054899 n

end

end A065039.P4788194488470715228

noncomputable section

/-- A065039: If n in base 10 is d_1 d_2 ... d_k then a(n) = d_1 + d_1.d_2 + d_1.d_2.d_3 + ... + d_1. ... .d_k, where the dot means the concatenation operation.

Offset 0, canonical program `A065039.P4788194488470715228`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065039 (n : ℕ) : ℤ :=
  A065039.P4788194488470715228.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065039.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065043.P15027714353296076488

`A007421(n+1)-1`
-/

namespace A065043.P15027714353296076488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007421 (n + 1) - 1

end

end A065043.P15027714353296076488

noncomputable section

/-- A065043: Characteristic function of the numbers with an even number of prime factors (counted with multiplicity): a(n) = 1 if n = A028260(k) for some k then 1 else 0.

Offset 1, canonical program `A065043.P15027714353296076488`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065043 (n : ℕ) : ℤ :=
  A065043.P15027714353296076488.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065043.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065073.P8599182111085404624

`A062028(A000040(n+1))`
-/

namespace A065073.P8599182111085404624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 (A000040 (n + 1)).toNat

end

end A065073.P8599182111085404624

noncomputable section

/-- A065073: a(n) = prime(n) + (sum of digits of prime(n)).

Offset 1, canonical program `A065073.P8599182111085404624`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065073 (n : ℕ) : ℤ :=
  A065073.P8599182111085404624.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065073.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065335.P13783723182241918212

`A007949(n+1)*A065333(n+1)`
-/

namespace A065335.P13783723182241918212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (n + 1) * A065333 (n + 1)

end

end A065335.P13783723182241918212

noncomputable section

/-- A065335: 3-exponents to represent 3-smooth numbers (A065332).

Offset 1, canonical program `A065335.P13783723182241918212`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065335 (n : ℕ) : ℤ :=
  A065335.P13783723182241918212.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065335.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065363.P10338292447349607337

`A053735(2*n)-A053735(n)`
-/

namespace A065363.P10338292447349607337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (2 * n) - A053735 n

end

end A065363.P10338292447349607337

noncomputable section

/-- A065363: Sum of balanced ternary digits in n. Replace 3^k with 1 in balanced ternary expansion of n.

Offset 0, canonical program `A065363.P10338292447349607337`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065363 (n : ℕ) : ℤ :=
  A065363.P10338292447349607337.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065363.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065412.P611516107746542456

`(A005867(n+1)-A000165(n))/96`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A065412.P611516107746542456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005867 (n + 1) - A000165 n : ℚ) / 96

end

end A065412.P611516107746542456

noncomputable section

/-- A065412: a(n) = (A005867(n+1) - A000165(n))/96.

Offset 0, canonical program `A065412.P611516107746542456`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065412 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A065412.P611516107746542456.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065412.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065423.P420877629150630235

`A026741(n+1)-1`
-/

namespace A065423.P420877629150630235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 1) - 1

end

end A065423.P420877629150630235

noncomputable section

/-- A065423: Number of ordered length 2 compositions of n with at least one even summand.

Offset 1, canonical program `A065423.P420877629150630235`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065423 (n : ℕ) : ℤ :=
  A065423.P420877629150630235.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065423.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065424.P15360640815705919714

`1/9*A000245(3*(n+1))`
-/

namespace A065424.P15360640815705919714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 9 * (A000245 (3 * (n + 1)) : ℚ)

end

end A065424.P15360640815705919714

noncomputable section

/-- A065424: Catalan-like formula: a(n) = binomial(6*n, 3*n+1)/(9*n+6).

Offset 1, canonical program `A065424.P15360640815705919714`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065424 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A065424.P15360640815705919714.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065424.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065730.P12344914159723627506

`A048760(A000040(n+1))`
-/

namespace A065730.P12344914159723627506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (A000040 (n + 1)).toNat

end

end A065730.P12344914159723627506

noncomputable section

/-- A065730: Largest square <= n-th prime.

Offset 1, canonical program `A065730.P12344914159723627506`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065730 (n : ℕ) : ℤ :=
  A065730.P12344914159723627506.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065730.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065732.P606433591344290576

`A048760(2^(n+1))`
-/

namespace A065732.P606433591344290576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (2 ^ (n + 1))

end

end A065732.P606433591344290576

noncomputable section

/-- A065732: Largest square <= 2^n.

Offset 1, canonical program `A065732.P606433591344290576`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065732 (n : ℕ) : ℤ :=
  A065732.P606433591344290576.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065732.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065734.P4170492142303936260

`A048760(A000203(n+1))`
-/

namespace A065734.P4170492142303936260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (A000203 (n + 1)).toNat

end

end A065734.P4170492142303936260

noncomputable section

/-- A065734: Largest square <= sigma(n).

Offset 1, canonical program `A065734.P4170492142303936260`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065734 (n : ℕ) : ℤ :=
  A065734.P4170492142303936260.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065734.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065735.P11352999734742994570

`A048760(A002110(n+1))`
-/

namespace A065735.P11352999734742994570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (A002110 (n + 1)).toNat

end

end A065735.P11352999734742994570

noncomputable section

/-- A065735: Largest square <= product of first n primes.

Offset 1, canonical program `A065735.P11352999734742994570`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065735 (n : ℕ) : ℤ :=
  A065735.P11352999734742994570.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065735.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065737.P13959888304798218717

`A048760(C(n+1, 2))`
-/

namespace A065737.P13959888304798218717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (Nat.choose (n + 1) 2)

end

end A065737.P13959888304798218717

noncomputable section

/-- A065737: Largest square <= binomial(n,2).

Offset 1, canonical program `A065737.P13959888304798218717`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065737 (n : ℕ) : ℤ :=
  A065737.P13959888304798218717.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065737.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065738.P10550845341086057778

`A048760(A000984(n))`
-/

namespace A065738.P10550845341086057778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (A000984 n).toNat

end

end A065738.P10550845341086057778

noncomputable section

/-- A065738: Largest square <= binomial(2n,n).

Offset 0, canonical program `A065738.P10550845341086057778`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065738 (n : ℕ) : ℤ :=
  A065738.P10550845341086057778.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065738.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065739.P4915094411017210688

`A048760(A000330(n+1))`
-/

namespace A065739.P4915094411017210688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (A000330 (n + 1)).toNat

end

end A065739.P4915094411017210688

noncomputable section

/-- A065739: Largest square <= sum of first n squares.

Offset 1, canonical program `A065739.P4915094411017210688`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065739 (n : ℕ) : ℤ :=
  A065739.P4915094411017210688.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065739.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065741.P168978404757248362

`A048760(A001157(n+1))`
-/

namespace A065741.P168978404757248362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (A001157 (n + 1)).toNat

end

end A065741.P168978404757248362

noncomputable section

/-- A065741: Largest square <= sum of squares of divisors of n.

Offset 1, canonical program `A065741.P168978404757248362`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065741 (n : ℕ) : ℤ :=
  A065741.P168978404757248362.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065741.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065766.P4585120731458497929

`A065765(n+1)/3`
-/

namespace A065766.P4585120731458497929
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065765 (n + 1) : ℚ) / 3

end

end A065766.P4585120731458497929

noncomputable section

/-- A065766: Sum of divisors of twice a square number, divided by three.

Offset 1, canonical program `A065766.P4585120731458497929`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065766 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A065766.P4585120731458497929.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065766.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065855.P16805213270251966039

`A062298(n+1)-1`
-/

namespace A065855.P16805213270251966039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062298 (n + 1) - 1

end

end A065855.P16805213270251966039

noncomputable section

/-- A065855: Number of composites <= n.

Offset 1, canonical program `A065855.P16805213270251966039`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065855 (n : ℕ) : ℤ :=
  A065855.P16805213270251966039.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065855.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065863.P16865468073834718678

`A000040(n+1)%A062298(n+1)`
-/

namespace A065863.P16865468073834718678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) (A062298 (n + 1))

end

end A065863.P16865468073834718678

noncomputable section

/-- A065863: Remainder when n-th prime is divided by the number of nonprimes not exceeding n.

Offset 1, canonical program `A065863.P16865468073834718678`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065863 (n : ℕ) : ℤ :=
  A065863.P16865468073834718678.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065863.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065864.P2109158428830391663

`(n+1)%A062298(n+1)`
-/

namespace A065864.P2109158428830391663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A062298 (n + 1))

end

end A065864.P2109158428830391663

noncomputable section

/-- A065864: Remainder when n is divided by the number of nonprimes not exceeding n.

Offset 1, canonical program `A065864.P2109158428830391663`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065864 (n : ℕ) : ℤ :=
  A065864.P2109158428830391663.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065864.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065890.P15936493256530540462

`A014689(n+1)-1`
-/

namespace A065890.P15936493256530540462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1) - 1

end

end A065890.P15936493256530540462

noncomputable section

/-- A065890: Number of composites less than the n-th prime.

Offset 1, canonical program `A065890.P15936493256530540462`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065890 (n : ℕ) : ℤ :=
  A065890.P15936493256530540462.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065890.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065892.P2310162947045499830

`(n+1)!-A003604(n+1)-1`
-/

namespace A065892.P2310162947045499830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) - A003604 (n + 1) - 1

end

end A065892.P2310162947045499830

noncomputable section

/-- A065892: Which composite number is n! ?: a(n) = k such that A002808(k) = n!, or 0 if n! is not composite.

Offset 1, canonical program `A065892.P2310162947045499830`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065892 (n : ℕ) : ℤ :=
  A065892.P2310162947045499830.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065892.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065894.P12674390457359744932

`10^n-1-A006880(n)`
-/

namespace A065894.P12674390457359744932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) - 1 - A006880 n

end

end A065894.P12674390457359744932

noncomputable section

/-- A065894: Number of composites <= 10^n.

Offset 0, canonical program `A065894.P12674390457359744932`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065894 (n : ℕ) : ℤ :=
  A065894.P12674390457359744932.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065894.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065895.P12859102474593536539

`(n+1)^(n+1)-A064151(n+1)-1`
-/

namespace A065895.P12859102474593536539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ (n + 1) : ℤ) - A064151 (n + 1) - 1

end

end A065895.P12859102474593536539

noncomputable section

/-- A065895: Which composite number is n^n ?: a(n) = k such that A002808(k) = n^n, or 0 if n^n is not composite.

Offset 1, canonical program `A065895.P12859102474593536539`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065895 (n : ℕ) : ℤ :=
  A065895.P12859102474593536539.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065895.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A066048.P15683228549779351307

`A020639(n+1)*A006530(n+1)`
-/

namespace A066048.P15683228549779351307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A006530 (n + 1)

end

end A066048.P15683228549779351307

noncomputable section

/-- A066048: Product of smallest and greatest prime factors of n.

Offset 1, canonical program `A066048.P15683228549779351307`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A066048 (n : ℕ) : ℤ :=
  A066048.P15683228549779351307.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A066048.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A066838.P8327435795258635139

`A034386(n+1)/A007947(n+1)`
-/

namespace A066838.P8327435795258635139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034386 (n + 1) : ℚ) / (A007947 (n + 1) : ℚ)

end

end A066838.P8327435795258635139

noncomputable section

/-- A066838: Product of primes < n that do not divide n.

Offset 1, canonical program `A066838.P8327435795258635139`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A066838 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A066838.P8327435795258635139.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A066838.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A067076.P14247190955968615804

`A006254(n+1)-2`
-/

namespace A067076.P14247190955968615804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1) - 2

end

end A067076.P14247190955968615804

noncomputable section

/-- A067076: Numbers k such that 2*k + 3 is a prime.

Offset 1, canonical program `A067076.P14247190955968615804`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A067076 (n : ℕ) : ℤ :=
  A067076.P14247190955968615804.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A067076.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A067337.P920219936269645645

`2*T(n,k-1)+A037012(C(row(n)+1, 2)+col(n))` with `a(0)=1`
-/

namespace A067337.P920219936269645645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triLeft a n + A037012 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A067337.P920219936269645645

noncomputable section

/-- A067337: Triangle where T(n,k)=2*T(n,k-1)+C(n-1,k)-C(n-1,k-1) and n>=k>=0.

Offset 0, canonical program `A067337.P920219936269645645`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A067337 (n : ℕ) : ℤ :=
  A067337.P920219936269645645.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A067337.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A067397.P1658473277541325480

`(A053735(n)+A053735(n+1)-A053735(2*n)-1)/2`
-/

namespace A067397.P1658473277541325480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053735 n + A053735 (n + 1) - A053735 (2 * n) - 1 : ℚ) / 2

end

end A067397.P1658473277541325480

noncomputable section

/-- A067397: Maximal power of 3 that divides n-th Catalan number.

Offset 0, canonical program `A067397.P1658473277541325480`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A067397 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A067397.P1658473277541325480.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A067397.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A067552.P17186920303504174424

`A007953(n)²-A004159(n)`
-/

namespace A067552.P17186920303504174424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n ^ 2 - A004159 n

end

end A067552.P17186920303504174424

noncomputable section

/-- A067552: a(n) = SumOfDigits(n)^2 - SumOfDigits(n^2), where SumOfDigits = A007953.

Offset 0, canonical program `A067552.P17186920303504174424`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A067552 (n : ℕ) : ℤ :=
  A067552.P17186920303504174424.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A067552.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A068068.P4574816363977512760

`A034444(2*(n+1))/2`
-/

namespace A068068.P4574816363977512760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034444 (2 * (n + 1)) : ℚ) / 2

end

end A068068.P4574816363977512760

noncomputable section

/-- A068068: Number of odd unitary divisors of n. d is a unitary divisor of n if d divides n and gcd(d,n/d) = 1.

Offset 1, canonical program `A068068.P4574816363977512760`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068068 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A068068.P4574816363977512760.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068068.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A068310.P4092952894517886942

`A007913((n+2)²-1)`
-/

namespace A068310.P4092952894517886942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 ((n + 2) ^ 2 - 1)

end

end A068310.P4092952894517886942

noncomputable section

/-- A068310: n^2 - 1 divided by its largest square divisor.

Offset 2, canonical program `A068310.P4092952894517886942`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068310 (n : ℕ) : ℤ :=
  A068310.P4092952894517886942.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068310.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A068692.P1949542870107613818

`A151799((10^(n+1)-1)/9*8+2)`
-/

namespace A068692.P1949542870107613818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (SequenceMachineLib.roundAway (((10 ^ (n + 1) : ℤ) - 1 : ℚ) / 9 * 8 + 2)).toNat

end

end A068692.P1949542870107613818

noncomputable section

/-- A068692: Largest n-digit prime with all even digits except for the least significant digit.

Offset 1, canonical program `A068692.P1949542870107613818`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068692 (n : ℕ) : ℤ :=
  A068692.P1949542870107613818.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068692.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A068795.P4272193032143847322

`A006530(n+1)^A001222(n+1)`
-/

namespace A068795.P4272193032143847322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006530 (n + 1) : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A068795.P4272193032143847322

noncomputable section

/-- A068795: In prime factorization of n replace all primes with the greatest prime factor of n; a(1)=1.

Offset 1, canonical program `A068795.P4272193032143847322`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068795 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A068795.P4272193032143847322.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068795.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A068976.P11789484871384417333

`∑{d}[n+1, #/A007913(#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A068976.P11789484871384417333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℚ) / (A007913 d : ℚ)

end

end A068976.P11789484871384417333

noncomputable section

/-- A068976: a(n) = Sum_{d | n} d/core(d) where core(x) is the smallest number such that x*core(x) is a square.

Offset 1, canonical program `A068976.P11789484871384417333`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068976 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A068976.P11789484871384417333.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068976.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069110.P17141342125716669975

`A007913(A000045(n+1))`
-/

namespace A069110.P17141342125716669975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A000045 (n + 1)).toNat

end

end A069110.P17141342125716669975

noncomputable section

/-- A069110: Squarefree part of F(n) (the Fibonacci numbers): the smallest number such that a(n)*F(n) is a square.

Offset 1, canonical program `A069110.P17141342125716669975`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069110 (n : ℕ) : ℤ :=
  A069110.P17141342125716669975.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069110.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069111.P12631494153249817284

`A007913(2^n+1)`
-/

namespace A069111.P12631494153249817284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (2 ^ n + 1)

end

end A069111.P12631494153249817284

noncomputable section

/-- A069111: Squarefree part of 2^n+1 : the smallest number such that a(n)*(2^n+1) is a square.

Offset 0, canonical program `A069111.P12631494153249817284`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069111 (n : ℕ) : ℤ :=
  A069111.P12631494153249817284.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069111.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069112.P8105260594896950661

`A007913(2^(n+1)-1)`
-/

namespace A069112.P8105260594896950661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (2 ^ (n + 1) - 1)

end

end A069112.P8105260594896950661

noncomputable section

/-- A069112: Squarefree part of 2^n-1 : the smallest number such that a(n)*(2^n-1) is a square.

Offset 1, canonical program `A069112.P8105260594896950661`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069112 (n : ℕ) : ℤ :=
  A069112.P8105260594896950661.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069112.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069113.P8105437494189770969

`A007913(A000984(n))`
-/

namespace A069113.P8105437494189770969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A000984 n).toNat

end

end A069113.P8105437494189770969

noncomputable section

/-- A069113: Squarefree part of C(2n,n), the central binomial numbers: the smallest number such that a(n)*C(2n,n) is a square.

Offset 0, canonical program `A069113.P8105437494189770969`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069113 (n : ℕ) : ℤ :=
  A069113.P8105437494189770969.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069113.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069114.P11265781668908461192

`A007913(A006093(n+1))`
-/

namespace A069114.P11265781668908461192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A006093 (n + 1)).toNat

end

end A069114.P11265781668908461192

noncomputable section

/-- A069114: Squarefree part of prime(n)-1 : the smallest number such that a(n)*(prime(n)-1) is a square.

Offset 1, canonical program `A069114.P11265781668908461192`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069114 (n : ℕ) : ℤ :=
  A069114.P11265781668908461192.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069114.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069115.P13502381392976731434

`A007913(A008864(n+1))`
-/

namespace A069115.P13502381392976731434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A008864 (n + 1)).toNat

end

end A069115.P13502381392976731434

noncomputable section

/-- A069115: Squarefree part of prime(n)+1 : the smallest number such that a(n)*(prime(n)+1) is a square.

Offset 1, canonical program `A069115.P13502381392976731434`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069115 (n : ℕ) : ℤ :=
  A069115.P13502381392976731434.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069115.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069423.P12813101597163158030

`A069378(n+1)-2*A069403(n+1)`
-/

namespace A069423.P12813101597163158030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069378 (n + 1) - 2 * A069403 (n + 1)

end

end A069423.P12813101597163158030

noncomputable section

/-- A069423: Number of n X 3 binary arrays with a path of adjacent 1's and no path of adjacent 0's from top row to bottom row.

Offset 1, canonical program `A069423.P12813101597163158030`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069423 (n : ℕ) : ℤ :=
  A069423.P12813101597163158030.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069423.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069441.P4592904592668661953

`2^(3*(n+1)-1)-A069378(n+1)+A069403(n+1)`
-/

namespace A069441.P4592904592668661953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((3 * (n + 1) : ℤ) - 1 : ℤ) - (A069378 (n + 1) : ℚ) + (A069403 (n + 1) : ℚ)

end

end A069441.P4592904592668661953

noncomputable section

/-- A069441: Half the number of n X 3 binary arrays with no path of adjacent 1's or adjacent 0's from top row to bottom row.

Offset 1, canonical program `A069441.P4592904592668661953`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069441 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A069441.P4592904592668661953.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069441.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069483.P18068761225960219392

`A006530(A069482(n+1))`
-/

namespace A069483.P18068761225960219392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A069482 (n + 1)).toNat

end

end A069483.P18068761225960219392

noncomputable section

/-- A069483: Largest prime factor of prime(n+1)^2 - prime(n)^2.

Offset 1, canonical program `A069483.P18068761225960219392`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069483 (n : ℕ) : ℤ :=
  A069483.P18068761225960219392.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069483.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069485.P7893629048120254601

`A006530(A069484(n+1))`
-/

namespace A069485.P7893629048120254601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A069484 (n + 1)).toNat

end

end A069485.P7893629048120254601

noncomputable section

/-- A069485: Greatest prime factor of prime(n+1)^2 + prime(n)^2.

Offset 1, canonical program `A069485.P7893629048120254601`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069485 (n : ℕ) : ℤ :=
  A069485.P7893629048120254601.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069485.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069487.P13320891053902283797

`A030078(n+2)*A000040(n+1)-A000040(n+2)*A030078(n+1)`
-/

namespace A069487.P13320891053902283797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030078 (n + 2) * A000040 (n + 1) - A000040 (n + 2) * A030078 (n + 1)

end

end A069487.P13320891053902283797

noncomputable section

/-- A069487: Areas of Pythagorean triangles (A069482, A069484, A069486).

Offset 1, canonical program `A069487.P13320891053902283797`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069487 (n : ℕ) : ℤ :=
  A069487.P13320891053902283797.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069487.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069859.P3070300904514064570

`A006530(n+1)%A020639(n+1)`
-/

namespace A069859.P3070300904514064570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (n + 1)) (A020639 (n + 1))

end

end A069859.P3070300904514064570

noncomputable section

/-- A069859: a(n) = (greatest prime factor of n) modulo (least prime factor of n).

Offset 1, canonical program `A069859.P3070300904514064570`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069859 (n : ℕ) : ℤ :=
  A069859.P3070300904514064570.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069859.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069897.P4691380075408580993

`floor(A006530(n+1)/A020639(n+1))`
-/

namespace A069897.P4691380075408580993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006530 (n + 1) : ℚ) / (A020639 (n + 1) : ℚ)⌋

end

end A069897.P4691380075408580993

noncomputable section

/-- A069897: Integer quotient of the largest and the smallest prime factors of n, with a(1) = 1.

Offset 1, canonical program `A069897.P4691380075408580993`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069897 (n : ℕ) : ℤ :=
  A069897.P4691380075408580993.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069897.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069902.P1945416378932648319

`A006530(A000217(n+1))`
-/

namespace A069902.P1945416378932648319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000217 (n + 1)).toNat

end

end A069902.P1945416378932648319

noncomputable section

/-- A069902: Largest prime factor of n(n+1)/2, the n-th triangular number.

Offset 1, canonical program `A069902.P1945416378932648319`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069902 (n : ℕ) : ℤ :=
  A069902.P1945416378932648319.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069902.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070010.P5053100523494625955

`gcd(A001065(n+1), A001065(n+2))`
-/

namespace A070010.P5053100523494625955
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001065 (n + 1)) (A001065 (n + 2))

end

end A070010.P5053100523494625955

noncomputable section

/-- A070010: GCD of consecutive values of sum-of-proper divisors.

Offset 1, canonical program `A070010.P5053100523494625955`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070010 (n : ℕ) : ℤ :=
  (A070010.P5053100523494625955.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070010.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070031.P4889884996952388328

`2*A000245(n+1)-A000108(n+1)`
-/

namespace A070031.P4889884996952388328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000245 (n + 1) - A000108 (n + 1)

end

end A070031.P4889884996952388328

noncomputable section

/-- A070031: Expansion of (1+x*C)*C^3, where C = (1-sqrt(1-4*x))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A070031.P4889884996952388328`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070031 (n : ℕ) : ℤ :=
  A070031.P4889884996952388328.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070031.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070229.P11682460205273147938

`n+1+A006530(n+1)`
-/

namespace A070229.P11682460205273147938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A006530 (n + 1)

end

end A070229.P11682460205273147938

noncomputable section

/-- A070229: Next m>n such that m is divisible by gpf(n), gpf=A006530 (greatest prime factor).

Offset 1, canonical program `A070229.P11682460205273147938`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070229 (n : ℕ) : ℤ :=
  A070229.P11682460205273147938.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070229.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070314.P16567933884147559497

`A006530(n!+1)-A006530(2^n+1)`
-/

namespace A070314.P16567933884147559497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Nat.factorial n + 1) - A006530 (2 ^ n + 1)

end

end A070314.P16567933884147559497

noncomputable section

/-- A070314: a(n) = P(n!+1)-P(2^n+1) where P(x) is the largest prime factor in x.

Offset 0, canonical program `A070314.P16567933884147559497`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070314 (n : ℕ) : ℤ :=
  A070314.P16567933884147559497.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070314.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070321.P7130479332265893626

`A005117(A013928(n+2))`
-/

namespace A070321.P7130479332265893626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A013928 (n + 2)).toNat

end

end A070321.P7130479332265893626

noncomputable section

/-- A070321: Greatest squarefree number <= n.

Offset 1, canonical program `A070321.P7130479332265893626`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070321 (n : ℕ) : ℤ :=
  A070321.P7130479332265893626.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070321.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070544.P6805736207669432002

`A013928(2*(n+1))-A013928(n+1)-A008966(n+1)`
-/

namespace A070544.P6805736207669432002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (2 * (n + 1)) - A013928 (n + 1) - A008966 (n + 1)

end

end A070544.P6805736207669432002

noncomputable section

/-- A070544: Number of squarefree numbers s such that n < s < 2n.

Offset 1, canonical program `A070544.P6805736207669432002`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070544 (n : ℕ) : ℤ :=
  A070544.P6805736207669432002.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070544.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070554.P17760410811391301141

`A058026(2*n+1)`
-/

namespace A070554.P17760410811391301141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058026 (2 * n + 1)

end

end A070554.P17760410811391301141

noncomputable section

/-- A070554: Number of positive integers, k, where k <= 2n+1 and gcd(k, 2n+1) = gcd(k+1, 2n+1) = 1.

Offset 0, canonical program `A070554.P17760410811391301141`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070554 (n : ℕ) : ℤ :=
  A070554.P17760410811391301141.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070554.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070750.P13196581040963341553

`2-A039702(n+1)`
-/

namespace A070750.P13196581040963341553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A039702 (n + 1)

end

end A070750.P13196581040963341553

noncomputable section

/-- A070750: 0 if n-th prime is even, 1 if n-th prime is == 1 (mod 4), and -1 if n-th prime is == 3 (mod 4).

Offset 1, canonical program `A070750.P13196581040963341553`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070750 (n : ℕ) : ℤ :=
  A070750.P13196581040963341553.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070750.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070821.P9537450184617701470

`floor(A032742(n+1)/A006530(n+1))`
-/

namespace A070821.P9537450184617701470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A032742 (n + 1) : ℚ) / (A006530 (n + 1) : ℚ)⌋

end

end A070821.P9537450184617701470

noncomputable section

/-- A070821: Integer part of n/(lpf(n)*gpf(n)), where lpf = A020639 is the least prime factor and gpf = A006530 the greatest prime factor.

Offset 1, canonical program `A070821.P9537450184617701470`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070821 (n : ℕ) : ℤ :=
  A070821.P9537450184617701470.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070821.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070857.P5345200539959730910

`2*A002057(n)-A000245(n+1)`
-/

namespace A070857.P5345200539959730910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002057 n - A000245 (n + 1)

end

end A070857.P5345200539959730910

noncomputable section

/-- A070857: Expansion of (1+x*C)*C^4, where C = (1-(1-4*x)^(1/2))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A070857.P5345200539959730910`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070857 (n : ℕ) : ℤ :=
  A070857.P5345200539959730910.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070857.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070935.P2056218393040970172

`(n+2)*A032742(n+2)`
-/

namespace A070935.P2056218393040970172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A032742 (n + 2)

end

end A070935.P2056218393040970172

noncomputable section

/-- A070935: Largest proper divisor of n^2.

Offset 2, canonical program `A070935.P2056218393040970172`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070935 (n : ℕ) : ℤ :=
  A070935.P2056218393040970172.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070935.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071190.P6657897633682184868

`A006530(A000203(n+1))`
-/

namespace A071190.P6657897633682184868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000203 (n + 1)).toNat

end

end A071190.P6657897633682184868

noncomputable section

/-- A071190: Greatest prime factor of sum of divisors of n, for n >= 2; a(1) = 1.

Offset 1, canonical program `A071190.P6657897633682184868`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071190 (n : ℕ) : ℤ :=
  A071190.P6657897633682184868.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071190.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071215.P17835193548993946931

`A001221(A001043(n+1))`
-/

namespace A071215.P17835193548993946931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A001043 (n + 1)).toNat

end

end A071215.P17835193548993946931

noncomputable section

/-- A071215: Number of distinct prime factors of sum of 2 successive primes.

Offset 1, canonical program `A071215.P17835193548993946931`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071215 (n : ℕ) : ℤ :=
  A071215.P17835193548993946931.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071215.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071216.P14150095501163198575

`A006530(A001043(n+1))`
-/

namespace A071216.P14150095501163198575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A001043 (n + 1)).toNat

end

end A071216.P14150095501163198575

noncomputable section

/-- A071216: a(n) is the largest prime factor of prime(n) + prime(n+1).

Offset 1, canonical program `A071216.P14150095501163198575`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071216 (n : ℕ) : ℤ :=
  A071216.P14150095501163198575.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071216.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071255.P17108161913792232219

`A005117(a(n-1)+1)` with `a(0)=2`
-/

namespace A071255.P17108161913792232219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A005117 (a (n - 1) + 1).toNat

end

end A071255.P17108161913792232219

noncomputable section

/-- A071255: a(1) = 2, a(n+1) = a(n)-th squarefree number > 1.

Offset 1, canonical program `A071255.P17108161913792232219`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071255 (n : ℕ) : ℤ :=
  A071255.P17108161913792232219.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071255.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071378.P3895163893505551730

`A032742((n+2)^3)`
-/

namespace A071378.P3895163893505551730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 ((n + 2) ^ 3)

end

end A071378.P3895163893505551730

noncomputable section

/-- A071378: Largest proper divisor of n^3.

Offset 2, canonical program `A071378.P3895163893505551730`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071378 (n : ℕ) : ℤ :=
  A071378.P3895163893505551730.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071378.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071542.P16885098736669888413

`1+a(n-A000120(n))` with `a(0)=0`
-/

namespace A071542.P16885098736669888413
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a ((n : ℤ) - A000120 n).toNat

end

end A071542.P16885098736669888413

noncomputable section

/-- A071542: Number of steps to reach 0 starting with n and using the iterated process : x -> x - (number of 1's in binary representation of x).

Offset 0, canonical program `A071542.P16885098736669888413`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071542 (n : ℕ) : ℤ :=
  (A071542.P16885098736669888413.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071542.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071555.P10545301006804963414

`1+A002110(n+3)/6`
-/

namespace A071555.P10545301006804963414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (A002110 (n + 3) : ℚ) / 6

end

end A071555.P10545301006804963414

noncomputable section

/-- A071555: Smallest x > 1 such that x^prime(n) == 1 mod(prime(i)) 3<=i<=n.

Offset 3, canonical program `A071555.P10545301006804963414`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071555 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A071555.P10545301006804963414.a (n - 3))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071555.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071556.P8477878609162426221

`1+A002110(n+4)/30`
-/

namespace A071556.P8477878609162426221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (A002110 (n + 4) : ℚ) / 30

end

end A071556.P8477878609162426221

noncomputable section

/-- A071556: Smallest x > 1 such that x^prime(n) == 1 mod(prime(i)) 4<=i<=n.

Offset 4, canonical program `A071556.P8477878609162426221`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071556 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A071556.P8477878609162426221.a (n - 4))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071556.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071617.P17182786669336089371

`A000312(A006093(n+1))`
-/

namespace A071617.P17182786669336089371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000312 (A006093 (n + 1)).toNat

end

end A071617.P17182786669336089371

noncomputable section

/-- A071617: a(n) = phi(p)^phi(p) where p = prime(n).

Offset 1, canonical program `A071617.P17182786669336089371`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071617 (n : ℕ) : ℤ :=
  A071617.P17182786669336089371.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071617.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071674.P17626301056953081499

`A071673(n)%2`
-/

namespace A071674.P17626301056953081499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071673 n) 2

end

end A071674.P17626301056953081499

noncomputable section

/-- A071674: Sequence A071673 reduced modulo 2.

Offset 0, canonical program `A071674.P17626301056953081499`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071674 (n : ℕ) : ℤ :=
  A071674.P17626301056953081499.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071674.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071682.P9807782394022364356

`ceil(log2(A007097(n)))`
-/

namespace A071682.P9807782394022364356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A007097 n : ℝ)⌉

end

end A071682.P9807782394022364356

noncomputable section

/-- A071682: Least m such that A060207(m) = n.

Offset 2, canonical program `A071682.P9807782394022364356`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071682 (n : ℕ) : ℤ :=
  A071682.P9807782394022364356.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071682.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071762.P10622872981181749292

`A002275(A003056(n))+(1-A010054(n))*10^A025581(n)`
-/

namespace A071762.P10622872981181749292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002275 (A003056 n).toNat : ℚ) + (1 - A010054 n : ℚ) * (10 : ℚ) ^ (A025581 n : ℤ)

end

end A071762.P10622872981181749292

noncomputable section

/-- A071762: Leftmost 1 is converted to a 2, which then propagates one step at a time until it is rightmost; then it changes to a pair of 1's and the process repeats.

Offset 0, canonical program `A071762.P10622872981181749292`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071762 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A071762.P10622872981181749292.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071762.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071811.P5564819025798822458

`A022559(10^n)`
-/

namespace A071811.P5564819025798822458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (10 ^ n)

end

end A071811.P5564819025798822458

noncomputable section

/-- A071811: a(n) = Sum_{k = 1..10^n} number of primes (counted with multiplicity) dividing k (A001222).

Offset 0, canonical program `A071811.P5564819025798822458`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071811 (n : ℕ) : ℤ :=
  A071811.P5564819025798822458.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071811.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071858.P17336919292413007964

`A010872(A000120(n))`
-/

namespace A071858.P17336919292413007964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A000120 n).toNat

end

end A071858.P17336919292413007964

noncomputable section

/-- A071858: (Number of 1's in binary expansion of n) mod 3.

Offset 0, canonical program `A071858.P17336919292413007964`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071858 (n : ℕ) : ℤ :=
  A071858.P17336919292413007964.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071858.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A071910.P12114120493175264682

`A059827(n+1)-A000537(n+1)`
-/

namespace A071910.P12114120493175264682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059827 (n + 1) - A000537 (n + 1)

end

end A071910.P12114120493175264682

noncomputable section

/-- A071910: a(n) = t(n)*t(n+1)*t(n+2), where t() are the triangular numbers.

Offset 0, canonical program `A071910.P12114120493175264682`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071910 (n : ℕ) : ℤ :=
  A071910.P12114120493175264682.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A071910.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072057.P2864237752006151958

`A000203(A072055(n+1))`
-/

namespace A072057.P2864237752006151958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A072055 (n + 1)).toNat

end

end A072057.P2864237752006151958

noncomputable section

/-- A072057: Sum of divisors of 2*prime(n)+1.

Offset 1, canonical program `A072057.P2864237752006151958`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072057 (n : ℕ) : ℤ :=
  A072057.P2864237752006151958.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072057.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072058.P15477409953588563310

`A007947(A072055(n+1))`
-/

namespace A072058.P15477409953588563310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A072055 (n + 1)).toNat

end

end A072058.P15477409953588563310

noncomputable section

/-- A072058: Squarefree kernel of 2*prime(n)+1.

Offset 1, canonical program `A072058.P15477409953588563310`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072058 (n : ℕ) : ℤ :=
  A072058.P15477409953588563310.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072058.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072118.P12861172535850328345

`(2*(n+1))!/A007913((n+1)!)²/(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A072118.P12861172535850328345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * (n + 1)) : ℚ) / (A007913 (Nat.factorial (n + 1)) ^ 2 : ℚ) / (n + 2 : ℚ)

end

end A072118.P12861172535850328345

noncomputable section

/-- A072118: a(n) = (2*n)!/core(n!)^2/(n+1) where core(x) is the squarefree part of x.

Offset 1, canonical program `A072118.P12861172535850328345`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072118 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A072118.P12861172535850328345.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072118.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072203.P10607381814224179151

`1-A002819(n+1)`
-/

namespace A072203.P10607381814224179151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A002819 (n + 1)

end

end A072203.P10607381814224179151

noncomputable section

/-- A072203: (Number of oddly factored numbers <= n) - (number of evenly factored numbers <= n).

Offset 1, canonical program `A072203.P10607381814224179151`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072203 (n : ℕ) : ℤ :=
  A072203.P10607381814224179151.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072203.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072205.P4241057387685092381

`A008837(n+1)+1`
-/

namespace A072205.P4241057387685092381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 1) + 1

end

end A072205.P4241057387685092381

noncomputable section

/-- A072205: a(n) = (p^2 - p + 2)/2 for p = prime(n); number of squares modulo p^2.

Offset 1, canonical program `A072205.P4241057387685092381`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072205 (n : ℕ) : ℤ :=
  A072205.P4241057387685092381.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072205.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072206.P1665309574646380212

`A000125(A006093(n+1))`
-/

namespace A072206.P1665309574646380212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 (A006093 (n + 1)).toNat

end

end A072206.P1665309574646380212

noncomputable section

/-- A072206: Third terms of triple Peano sequence A071988.

Offset 1, canonical program `A072206.P1665309574646380212`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072206 (n : ℕ) : ℤ :=
  A072206.P1665309574646380212.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072206.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072608.P17252208234084094213

`A004648(n+1)%2`
-/

namespace A072608.P17252208234084094213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004648 (n + 1)) 2

end

end A072608.P17252208234084094213

noncomputable section

/-- A072608: Parity of remainder Mod(prime(n),n) = A004648(n).

Offset 1, canonical program `A072608.P17252208234084094213`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072608 (n : ℕ) : ℤ :=
  A072608.P17252208234084094213.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072608.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072638.P14031279018864755668

`A006894(n+1)-1`
-/

namespace A072638.P14031279018864755668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006894 (n + 1) - 1

end

end A072638.P14031279018864755668

noncomputable section

/-- A072638: Number of unary-binary rooted trees of height at most n.

Offset 0, canonical program `A072638.P14031279018864755668`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072638 (n : ℕ) : ℤ :=
  A072638.P14031279018864755668.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072638.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072689.P10418100748501464398

`A048761(n+1)-A048760(n+1)`
-/

namespace A072689.P10418100748501464398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048761 (n + 1) - A048760 (n + 1)

end

end A072689.P10418100748501464398

noncomputable section

/-- A072689: Difference between (least square >= n) and (largest square <= n).

Offset 1, canonical program `A072689.P10418100748501464398`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072689 (n : ℕ) : ℤ :=
  A072689.P10418100748501464398.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072689.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072690.P15726135173610324113

`(n+1-A048760(n+1))*(A048761(n+1)-(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A072690.P15726135173610324113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A048760 (n + 1)) * (A048761 (n + 1) - (n + 1 : ℤ))

end

end A072690.P15726135173610324113

noncomputable section

/-- A072690: a(n) = (n - A048760(n)) * (A048761(n) - n).

Offset 1, canonical program `A072690.P15726135173610324113`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072690 (n : ℕ) : ℤ :=
  A072690.P15726135173610324113.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072690.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072815.P16142886840254368994

`A001065(A016921(n))`
-/

namespace A072815.P16142886840254368994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A016921 n).toNat

end

end A072815.P16142886840254368994

noncomputable section

/-- A072815: Sum of proper divisors of 6n + 1.

Offset 0, canonical program `A072815.P16142886840254368994`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072815 (n : ℕ) : ℤ :=
  A072815.P16142886840254368994.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072815.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A072905.P2770806912493137566

`A007913(n+1)*(A000188(n+1)+1)²`
-/

namespace A072905.P2770806912493137566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1) * (A000188 (n + 1) + 1) ^ 2

end

end A072905.P2770806912493137566

noncomputable section

/-- A072905: a(n) is the least k > n such that k*n is a square.

Offset 1, canonical program `A072905.P2770806912493137566`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072905 (n : ℕ) : ℤ :=
  A072905.P2770806912493137566.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A072905.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A073481.P14382759356375307791

`A020639(A005117(n+1))`
-/

namespace A073481.P14382759356375307791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A005117 (n + 1)).toNat

end

end A073481.P14382759356375307791

noncomputable section

/-- A073481: Least prime factor of the n-th squarefree number.

Offset 1, canonical program `A073481.P14382759356375307791`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073481 (n : ℕ) : ℤ :=
  A073481.P14382759356375307791.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073481.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A073482.P3442386469960361362

`A006530(A005117(n+1))`
-/

namespace A073482.P3442386469960361362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A005117 (n + 1)).toNat

end

end A073482.P3442386469960361362

noncomputable section

/-- A073482: Largest prime factor of the n-th squarefree number.

Offset 1, canonical program `A073482.P3442386469960361362`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073482 (n : ℕ) : ℤ :=
  A073482.P3442386469960361362.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073482.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074249.P5424559262920802764

`A006530(A024075(n+1))`
-/

namespace A074249.P5424559262920802764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A024075 (n + 1)).toNat

end

end A074249.P5424559262920802764

noncomputable section

/-- A074249: a(n) = largest prime factor of 7^n-1.

Offset 1, canonical program `A074249.P5424559262920802764`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074249 (n : ℕ) : ℤ :=
  A074249.P5424559262920802764.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074249.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074265.P15367670436916694011

`A000002(5*(n+1))`
-/

namespace A074265.P15367670436916694011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (5 * (n + 1))

end

end A074265.P15367670436916694011

noncomputable section

/-- A074265: Values of Kolakoski sequence A000002 at positions n = 0 mod 5.

Offset 1, canonical program `A074265.P15367670436916694011`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074265 (n : ℕ) : ℤ :=
  A074265.P15367670436916694011.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074265.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074283.P13789611695152124336

`A063477(n+1)-A000045(n+1)`
-/

namespace A074283.P13789611695152124336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063477 (n + 1) - A000045 (n + 1)

end

end A074283.P13789611695152124336

noncomputable section

/-- A074283: Sum of the aliquot divisors of n-th Fibonacci number.

Offset 1, canonical program `A074283.P13789611695152124336`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074283 (n : ℕ) : ℤ :=
  A074283.P13789611695152124336.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074283.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074292.P4626438801662741758

`A000002(3*(n+1)-2)+A000002(3*(n+1)-1)+A000002(3*(n+1))-3`
-/

namespace A074292.P4626438801662741758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (3 * (n + 1) - 2) + A000002 (3 * (n + 1) - 1) + A000002 (3 * (n + 1)) - 3

end

end A074292.P4626438801662741758

noncomputable section

/-- A074292: Dominant digit in successive groups of 3 from the Kolakoski sequence (A000002).

Offset 1, canonical program `A074292.P4626438801662741758`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074292 (n : ℕ) : ℤ :=
  A074292.P4626438801662741758.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074292.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074320.P9286289642036818430

`A020639(n+1)+A006530(n+1)`
-/

namespace A074320.P9286289642036818430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) + A006530 (n + 1)

end

end A074320.P9286289642036818430

noncomputable section

/-- A074320: a(n) = sum of smallest and largest prime factors of n, for n>1; a(1)=2.

Offset 1, canonical program `A074320.P9286289642036818430`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074320 (n : ℕ) : ℤ :=
  A074320.P9286289642036818430.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074320.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074325.P346685710110645117

`A001223(A000079(n))`
-/

namespace A074325.P346685710110645117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (A000079 n).toNat

end

end A074325.P346685710110645117

noncomputable section

/-- A074325: Difference between (1+2^n)-th and (2^n)-th primes. Also number of terms in blocks of A073798.

Offset 0, canonical program `A074325.P346685710110645117`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074325 (n : ℕ) : ℤ :=
  A074325.P346685710110645117.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074325.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074399.P10499754130236011356

`max(A006530(n+1), A006530(n+2))`
-/

namespace A074399.P10499754130236011356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A006530 (n + 1)) (A006530 (n + 2))

end

end A074399.P10499754130236011356

noncomputable section

/-- A074399: a(n) is the largest prime divisor of n(n+1).

Offset 1, canonical program `A074399.P10499754130236011356`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074399 (n : ℕ) : ℤ :=
  A074399.P10499754130236011356.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074399.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074476.P1190046633127875077

`A006530(A034472(n))`
-/

namespace A074476.P1190046633127875077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A034472 n).toNat

end

end A074476.P1190046633127875077

noncomputable section

/-- A074476: Largest prime factor of 3^n + 1.

Offset 0, canonical program `A074476.P1190046633127875077`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074476 (n : ℕ) : ℤ :=
  A074476.P1190046633127875077.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074476.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074477.P8611732268246268122

`A006530(3^(n+1)-1)`
-/

namespace A074477.P8611732268246268122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (3 ^ (n + 1) - 1)

end

end A074477.P8611732268246268122

noncomputable section

/-- A074477: Largest prime factor of 3^n - 1.

Offset 1, canonical program `A074477.P8611732268246268122`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074477 (n : ℕ) : ℤ :=
  A074477.P8611732268246268122.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074477.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074478.P4885902236053813004

`A006530(A034474(n))`
-/

namespace A074478.P4885902236053813004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A034474 n).toNat

end

end A074478.P4885902236053813004

noncomputable section

/-- A074478: Largest prime factor of 5^n + 1.

Offset 0, canonical program `A074478.P4885902236053813004`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074478 (n : ℕ) : ℤ :=
  A074478.P4885902236053813004.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074478.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A074479.P1372449578538919510

`A006530(A024049(n+1))`
-/

namespace A074479.P1372449578538919510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A024049 (n + 1)).toNat

end

end A074479.P1372449578538919510

noncomputable section

/-- A074479: Largest prime factor of 5^n - 1.

Offset 1, canonical program `A074479.P1372449578538919510`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074479 (n : ℕ) : ℤ :=
  A074479.P1372449578538919510.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A074479.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A075062.P14867312179758516467

`(n+1)*A075059(n+1)+A000217(n)`
-/

namespace A075062.P14867312179758516467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A075059 (n + 1) + A000217 n

end

end A075062.P14867312179758516467

noncomputable section

/-- A075062: Row sums of triangle in A075059.

Offset 1, canonical program `A075062.P14867312179758516467`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075062 (n : ℕ) : ℤ :=
  A075062.P14867312179758516467.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A075062.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A046864.P8515681666187092735

`A051885(A000040(n+1))`
-/

namespace A046864.P8515681666187092735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051885 (A000040 (n + 1)).toNat

end

end A046864.P8515681666187092735

noncomputable section

/-- A046864: Smallest number whose digits sum to n-th prime.

Offset 1, canonical program `A046864.P8515681666187092735`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046864 (n : ℕ) : ℤ :=
  A046864.P8515681666187092735.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A046864.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A048619.P16767299098900104543

`A180000(n+1)/A152271(n)`
-/

namespace A048619.P16767299098900104543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180000 (n + 1) : ℚ) / (A152271 n : ℚ)

end

end A048619.P16767299098900104543

noncomputable section

/-- A048619: a(n) = LCM(binomial(n,0), ..., binomial(n,n)) / binomial(n,floor(n/2)).

Offset 0, canonical program `A048619.P16767299098900104543`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A048619 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A048619.P16767299098900104543.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A048619.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A048671.P10271734858964489763

`A003418(n)/A002944(n+1)`
-/

namespace A048671.P10271734858964489763
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 n : ℚ) / (A002944 (n + 1) : ℚ)

end

end A048671.P10271734858964489763

noncomputable section

/-- A048671: a(n) is the least common multiple of the proper divisors of n.

Offset 1, canonical program `A048671.P10271734858964489763`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A048671 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A048671.P10271734858964489763.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A048671.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A048974.P12620924037349992420

`A065091(n+1)+2`
-/

namespace A048974.P12620924037349992420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) + 2

end

end A048974.P12620924037349992420

noncomputable section

/-- A048974: Odd numbers that are the sum of 2 primes.

Offset 1, canonical program `A048974.P12620924037349992420`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A048974 (n : ℕ) : ℤ :=
  A048974.P12620924037349992420.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A048974.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A050460.P174083124151891616

`(A002131(n+1)+A050469(n+1))/2`
-/

namespace A050460.P174083124151891616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002131 (n + 1) + A050469 (n + 1) : ℚ) / 2

end

end A050460.P174083124151891616

noncomputable section

/-- A050460: a(n) = Sum_{d|n, n/d=1 mod 4} d.

Offset 1, canonical program `A050460.P174083124151891616`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050460 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A050460.P174083124151891616.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A050460.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A051329.P676158539143154078

`A053735(n)%4`
-/

namespace A051329.P676158539143154078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053735 n) 4

end

end A051329.P676158539143154078

noncomputable section

/-- A051329: A generalized Thue-Morse sequence.

Offset 0, canonical program `A051329.P676158539143154078`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051329 (n : ℕ) : ℤ :=
  A051329.P676158539143154078.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A051329.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A052467.P10641110527782431620

`A121497(n+1)-A121497(n)`
-/

namespace A052467.P10641110527782431620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121497 (n + 1) - A121497 n

end

end A052467.P10641110527782431620

noncomputable section

/-- A052467: Binomial transform of {b(n)}, where b(n)=1 for prime n and b(n)=0 otherwise.

Offset 1, canonical program `A052467.P10641110527782431620`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052467 (n : ℕ) : ℤ :=
  A052467.P10641110527782431620.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A052467.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053100.P1162588778811989405

`A008542(n+2)/7`
-/

namespace A053100.P1162588778811989405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008542 (n + 2) : ℚ) / 7

end

end A053100.P1162588778811989405

noncomputable section

/-- A053100: a(n) = ((6*n+7)(!^6))/7, related to A008542 ((6*n+1)(!^6) sextic, or 6-factorials).

Offset 0, canonical program `A053100.P1162588778811989405`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053100 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053100.P1162588778811989405.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053100.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053104.P14473486026490874241

`A045754(n+2)/8`
-/

namespace A053104.P14473486026490874241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045754 (n + 2) : ℚ) / 8

end

end A053104.P14473486026490874241

noncomputable section

/-- A053104: a(n) = ((7*n+8)(!^7))/8, related to A045754 ((7*n+1)(!^7) sept-, or 7-factorials).

Offset 0, canonical program `A053104.P14473486026490874241`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053104 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053104.P14473486026490874241.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053104.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053105.P6373947143947019943

`A034829(n+2)/9`
-/

namespace A053105.P6373947143947019943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034829 (n + 2) : ℚ) / 9

end

end A053105.P6373947143947019943

noncomputable section

/-- A053105: a(n) = ((7*n+9)(!^7))/9(!^7), related to A034829 (((7*n+2)(!^7))/2 sept-, or 7-factorials).

Offset 0, canonical program `A053105.P6373947143947019943`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053105 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053105.P6373947143947019943.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053105.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053114.P11850368687937132245

`A045755(n+2)/9`
-/

namespace A053114.P11850368687937132245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045755 (n + 2) : ℚ) / 9

end

end A053114.P11850368687937132245

noncomputable section

/-- A053114: a(n) = ((8*n+9)(!^8))/9, related to A045755 ((8*n+1)(!^8) octo- or 8-factorials).

Offset 0, canonical program `A053114.P11850368687937132245`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053114 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053114.P11850368687937132245.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053114.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053116.P16293378634969647539

`A045756(n+2)/10`
-/

namespace A053116.P16293378634969647539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045756 (n + 2) : ℚ) / 10

end

end A053116.P16293378634969647539

noncomputable section

/-- A053116: a(n) = ((9*n+10)(!^9))/10, related to A045756 ((9*n+1)(!^9) 9-factorials).

Offset 0, canonical program `A053116.P16293378634969647539`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053116 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053116.P16293378634969647539.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053116.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053601.P7804858873248441211

`A002884(n)/n!`
-/

namespace A053601.P7804858873248441211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002884 n : ℚ) / (Nat.factorial n : ℚ)

end

end A053601.P7804858873248441211

noncomputable section

/-- A053601: Number of bases of an n-dimensional vector space over GF(2).

Offset 0, canonical program `A053601.P7804858873248441211`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053601 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A053601.P7804858873248441211.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053601.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053641.P18322819480823141847

`A006257(A038572(n+1))`
-/

namespace A053641.P18322819480823141847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (A038572 (n + 1)).toNat

end

end A053641.P18322819480823141847

noncomputable section

/-- A053641: Rotate n one binary digit to the right, drop leading zeros, then rotate one binary digit to the left.

Offset 1, canonical program `A053641.P18322819480823141847`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053641 (n : ℕ) : ℤ :=
  A053641.P18322819480823141847.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053641.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A053642.P4587077384101901910

`A038572(A006257(n+1))`
-/

namespace A053642.P4587077384101901910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A006257 (n + 1)).toNat

end

end A053642.P4587077384101901910

noncomputable section

/-- A053642: Rotate n one binary digit to the left, drop leading zeros, then rotate one binary digit to the right.

Offset 1, canonical program `A053642.P4587077384101901910`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053642 (n : ℕ) : ℤ :=
  A053642.P4587077384101901910.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A053642.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A054248.P10611427663173372780

`A123753(n)-n%2`
-/

namespace A054248.P10611427663173372780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123753 n - ((n % 2 : ℕ) : ℤ)

end

end A054248.P10611427663173372780

noncomputable section

/-- A054248: Binary entropy: a(n) = n + min { a(k)+a(n-k) : 1 <= k <= n-1 }.

Offset 1, canonical program `A054248.P10611427663173372780`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054248 (n : ℕ) : ℤ :=
  A054248.P10611427663173372780.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054248.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A054441.P15897159802868765390

`A026671(n)-C(2*n, n)`
-/

namespace A054441.P15897159802868765390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026671 n - (Nat.choose (2 * n) n : ℤ)

end

end A054441.P15897159802868765390

noncomputable section

/-- A054441: Convolution of (shifted) A026671 with A000984 (central binomial coefficients of even order).

Offset 0, canonical program `A054441.P15897159802868765390`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054441 (n : ℕ) : ℤ :=
  A054441.P15897159802868765390.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054441.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A054521.P4283920493715643574

`A063524(A050873(n+1))`
-/

namespace A054521.P4283920493715643574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A050873 (n + 1)).toNat

end

end A054521.P4283920493715643574

noncomputable section

/-- A054521: Triangle read by rows: T(n,k) = 1 if gcd(n, k) = 1, T(n,k) = 0 otherwise (n >= 1, 1 <= k <= n).

Offset 1, canonical program `A054521.P4283920493715643574`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054521 (n : ℕ) : ℤ :=
  A054521.P4283920493715643574.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A054521.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056330.P14973779650105276918

`A056325(n+1)-A056324(n+1)`
-/

namespace A056330.P14973779650105276918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056325 (n + 1) - A056324 (n + 1)

end

end A056330.P14973779650105276918

noncomputable section

/-- A056330: Number of reversible string structures with n beads using exactly six different colors.

Offset 1, canonical program `A056330.P14973779650105276918`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056330 (n : ℕ) : ℤ :=
  A056330.P14973779650105276918.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056330.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056336.P11547497222831665764

`A056331(n+1)-A063524(n+1)`
-/

namespace A056336.P11547497222831665764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056331 (n + 1) - A063524 (n + 1)

end

end A056336.P11547497222831665764

noncomputable section

/-- A056336: Number of primitive (aperiodic) reversible string structures with n beads using exactly two different colors.

Offset 1, canonical program `A056336.P11547497222831665764`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056336 (n : ℕ) : ℤ :=
  A056336.P11547497222831665764.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056336.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A056606.P13726235353481560659

`A007947(A002944(n+1))`
-/

namespace A056606.P13726235353481560659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A002944 (n + 1)).toNat

end

end A056606.P13726235353481560659

noncomputable section

/-- A056606: Squarefree kernel of lcm(binomial(n,0), ..., binomial(n,n)).

Offset 0, canonical program `A056606.P13726235353481560659`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056606 (n : ℕ) : ℤ :=
  A056606.P13726235353481560659.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A056606.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057475.P7840333528783717924

`A057828(A002378(n+1))`
-/

namespace A057475.P7840333528783717924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057828 (A002378 (n + 1)).toNat

end

end A057475.P7840333528783717924

noncomputable section

/-- A057475: Number of k, 1 <= k <= n, such that gcd(n,k) = gcd(n+1,k) = 1.

Offset 1, canonical program `A057475.P7840333528783717924`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057475 (n : ℕ) : ℤ :=
  A057475.P7840333528783717924.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057475.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A057521.P7284310941140114823

`A064549(A003557(n+1))`
-/

namespace A057521.P7284310941140114823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064549 (A003557 (n + 1)).toNat

end

end A057521.P7284310941140114823

noncomputable section

/-- A057521: Powerful part of n: if n = Product_i (pi^ei) then a(n) = Product_{i : ei > 1} (pi^ei); if n = b*c^2*d^3 then a(n) = c^2*d^3 when b is minimized.

Offset 1, canonical program `A057521.P7284310941140114823`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A057521.anchor (n : ℕ) (hn : 1 ≤ n) : A057521 n = ((∏ p ∈ n.primeFactors with 2 ≤ n.factorization p, p ^ n.factorization p : ℕ) : ℤ)` in `Proof.A057.A057521`. -/
def A057521 (n : ℕ) : ℤ :=
  A057521.P7284310941140114823.a (n - 1)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A057521.anchor (n : ℕ) (hn : 1 ≤ n) : A057521 n = ((∏ p ∈ n.primeFactors with 2 ≤ n.factorization p, p ^ n.factorization p : ℕ) : ℤ)` in `Proof.A057.A057521`. -/
def A057521.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A057660.P308819105178745283

`A001157(A000290(n+1))/A065764(n+1)`
-/

namespace A057660.P308819105178745283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001157 (A000290 (n + 1)).toNat : ℚ) / (A065764 (n + 1) : ℚ)

end

end A057660.P308819105178745283

noncomputable section

/-- A057660: a(n) = Sum_{k=1..n} n/gcd(n,k).

Offset 1, canonical program `A057660.P308819105178745283`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057660 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A057660.P308819105178745283.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A057660.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A059435.P3368301534231985512

`2^n*A001003(n)`
-/

namespace A059435.P3368301534231985512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001003 n

end

end A059435.P3368301534231985512

noncomputable section

/-- A059435: Number of lattice paths in plane starting at (0,0) and ending at (n,n) with steps from {(i,j): i+j > 0, i, j >= 0} that never go below the line y = x.

Offset 0, canonical program `A059435.P3368301534231985512`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A059435 (n : ℕ) : ℤ :=
  A059435.P3368301534231985512.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A059435.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060236.P15045569037773550193

`1+A080846(n+1)`
-/

namespace A060236.P15045569037773550193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A080846 (n + 1)

end

end A060236.P15045569037773550193

noncomputable section

/-- A060236: If n mod 3 = 0 then a(n) = a(n/3), otherwise a(n) = n mod 3.

Offset 1, canonical program `A060236.P15045569037773550193`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060236 (n : ℕ) : ℤ :=
  A060236.P15045569037773550193.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060236.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060325.P9919999057588717172

`A054265(n+1)-A065091(n+1)`
-/

namespace A060325.P9919999057588717172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054265 (n + 1) - A065091 (n + 1)

end

end A060325.P9919999057588717172

noncomputable section

/-- A060325: a(n) = n-th prime prime(n) subtracted from sum of all composites between prime(n) and prime(n-1).

Offset 2, canonical program `A060325.P9919999057588717172`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060325 (n : ℕ) : ℤ :=
  A060325.P9919999057588717172.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060325.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060704.P15838284810732561717

`2^(n+1)²-A002884(n+1)`
-/

namespace A060704.P15838284810732561717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) ^ 2 : ℤ) - A002884 (n + 1)

end

end A060704.P15838284810732561717

noncomputable section

/-- A060704: Singular n X n matrices over GF(2).

Offset 1, canonical program `A060704.P15838284810732561717`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060704 (n : ℕ) : ℤ :=
  A060704.P15838284810732561717.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060704.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A060842.P4772576142690345548

`A177454(n+1)/A000040(n+1)`
-/

namespace A060842.P4772576142690345548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A177454 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A060842.P4772576142690345548

noncomputable section

/-- A060842: a(n) = (binomial(2*p,p)-2)/p^2 where p = prime(n).

Offset 1, canonical program `A060842.P4772576142690345548`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060842 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A060842.P4772576142690345548.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A060842.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061354.P2974258783270563027

`A000522(n)/A093101(n)`
-/

namespace A061354.P2974258783270563027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000522 n : ℚ) / (A093101 n : ℚ)

end

end A061354.P2974258783270563027

noncomputable section

/-- A061354: Numerator of Sum_{k=0..n} 1/k!.

Offset 0, canonical program `A061354.P2974258783270563027`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061354 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A061354.P2974258783270563027.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061354.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A061601.P11117984480287527776

`10^A055642(n)-1-n`
-/

namespace A061601.P11117984480287527776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (A055642 n : ℤ) - 1 - (n : ℚ)

end

end A061601.P11117984480287527776

noncomputable section

/-- A061601: 9's complement of n: a(n) = 10^d - 1 - n where d is the number of digits in n. If a is a digit in n replace it with 9 - a.

Offset 0, canonical program `A061601.P11117984480287527776`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061601 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A061601.P11117984480287527776.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A061601.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062785.P8716232642993824825

`A000203(n+1)*A048050(n+1)`
-/

namespace A062785.P8716232642993824825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) * A048050 (n + 1)

end

end A062785.P8716232642993824825

noncomputable section

/-- A062785: a(n) = Chowla's function of n * sigma(n).

Offset 1, canonical program `A062785.P8716232642993824825`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062785 (n : ℕ) : ℤ :=
  A062785.P8716232642993824825.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062785.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062824.P11206584974579503261

`A048050(A005117(n+1))`
-/

namespace A062824.P11206584974579503261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048050 (A005117 (n + 1)).toNat

end

end A062824.P11206584974579503261

noncomputable section

/-- A062824: a(n) = Ch(A005117(n)) where Ch(n) is Chowla's function and A005117(n) are the squarefree numbers.

Offset 1, canonical program `A062824.P11206584974579503261`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062824 (n : ℕ) : ℤ :=
  A062824.P11206584974579503261.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062824.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062875.P9437955210362976688

`5^A102781(n+1)`
-/

namespace A062875.P9437955210362976688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (A102781 (n + 1) : ℤ)

end

end A062875.P9437955210362976688

noncomputable section

/-- A062875: Records in A046112 (or A006339).

Offset 1, canonical program `A062875.P9437955210362976688`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062875 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A062875.P9437955210362976688.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062875.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A062876.P12290400857756145582

`8*A111333(n+1)-4`
-/

namespace A062876.P12290400857756145582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A111333 (n + 1) - 4

end

end A062876.P12290400857756145582

noncomputable section

/-- A062876: Numbers of lattice points corresponding to incrementally largest circle radii in A062875.

Offset 1, canonical program `A062876.P12290400857756145582`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062876 (n : ℕ) : ℤ :=
  A062876.P12290400857756145582.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A062876.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A063956.P10696679261973728554

`A008472(n+1)-A063958(n+1)`
-/

namespace A063956.P10696679261973728554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1) - A063958 (n + 1)

end

end A063956.P10696679261973728554

noncomputable section

/-- A063956: Sum of the unitary prime divisors of n.

Offset 1, canonical program `A063956.P10696679261973728554`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A063956 (n : ℕ) : ℤ :=
  A063956.P10696679261973728554.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A063956.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A064002.P15142336824653210743

`2*A064064(n)-1`
-/

namespace A064002.P15142336824653210743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064064 n - 1

end

end A064002.P15142336824653210743

noncomputable section

/-- A064002: List pairs (i,j) with 1 <= i <= j in colexicographic order: (1,1), (1,2), (2,2), (1,3), (2,3), (3,3), (1,4), ... Let a(1) = 1. Then for n>=2 if the (n-1)-st pair is (i,j) then a(n) = a(i) + a(j) + 1.

Offset 1, canonical program `A064002.P15142336824653210743`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064002 (n : ℕ) : ℤ :=
  A064002.P15142336824653210743.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A064002.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065128.P10641093618533566819

`2^n²*A002884(n)`
-/

namespace A065128.P10641093618533566819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n ^ 2 : ℤ) * A002884 n

end

end A065128.P10641093618533566819

noncomputable section

/-- A065128: Number of invertible n X n matrices mod 4 (i.e., over the ring Z_4).

Offset 0, canonical program `A065128.P10641093618533566819`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065128 (n : ℕ) : ℤ :=
  A065128.P10641093618533566819.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065128.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065332.P6614801584370099490

`A065333(n+1)*(n+1)`
-/

namespace A065332.P6614801584370099490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065333 (n + 1) * (n + 1 : ℤ)

end

end A065332.P6614801584370099490

noncomputable section

/-- A065332: 3-smooth numbers in their natural position, gaps filled with 0.

Offset 1, canonical program `A065332.P6614801584370099490`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065332 (n : ℕ) : ℤ :=
  A065332.P6614801584370099490.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065332.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065959.P2409166480310075694

`A069091(n+1)/A059376(n+1)`
-/

namespace A065959.P2409166480310075694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069091 (n + 1) : ℚ) / (A059376 (n + 1) : ℚ)

end

end A065959.P2409166480310075694

noncomputable section

/-- A065959: a(n) = n^3*Product_{distinct primes p dividing n} (1+1/p^3).

Offset 1, canonical program `A065959.P2409166480310075694`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065959 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A065959.P2409166480310075694.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065959.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A065960.P1911590264306084492

`A069093(n+1)/A059377(n+1)`
-/

namespace A065960.P1911590264306084492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069093 (n + 1) : ℚ) / (A059377 (n + 1) : ℚ)

end

end A065960.P1911590264306084492

noncomputable section

/-- A065960: a(n) = n^4*Product_{distinct primes p dividing n} (1+1/p^4).

Offset 1, canonical program `A065960.P1911590264306084492`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065960 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A065960.P1911590264306084492.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A065960.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A066106.P205978337921741403

`4*A129889(n+1)`
-/

namespace A066106.P205978337921741403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A129889 (n + 1)

end

end A066106.P205978337921741403

noncomputable section

/-- A066106: a(2*n) = (2*n)*(2*n+2); a(2*n+1) = 4*n + 4.

Offset 0, canonical program `A066106.P205978337921741403`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A066106 (n : ℕ) : ℤ :=
  A066106.P205978337921741403.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A066106.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A068901.P8285558021144733875

`A068902(n+1)-A000040(n+1)`
-/

namespace A068901.P8285558021144733875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068902 (n + 1) - A000040 (n + 1)

end

end A068901.P8285558021144733875

noncomputable section

/-- A068901: Least number that when added to the n-th prime gives a multiple of n.

Offset 1, canonical program `A068901.P8285558021144733875`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068901 (n : ℕ) : ℤ :=
  A068901.P8285558021144733875.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A068901.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069879.P15875305375985047542

`2*A071917(n+1)`
-/

namespace A069879.P15875305375985047542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A071917 (n + 1)

end

end A069879.P15875305375985047542

noncomputable section

/-- A069879: Number of pairs {i,j} with i different from j; 1<=i<=n; 1<= j <=n such that i+j is a prime number.

Offset 1, canonical program `A069879.P15875305375985047542`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069879 (n : ℕ) : ℤ :=
  A069879.P15875305375985047542.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069879.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A069924.P1533727129138465007

`A071521(n+1)-A062153(n+1)`
-/

namespace A069924.P1533727129138465007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071521 (n + 1) - A062153 (n + 1)

end

end A069924.P1533727129138465007

noncomputable section

/-- A069924: Number of k, 1<=k<=n, such that phi(k) divides k.

Offset 1, canonical program `A069924.P1533727129138465007`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069924 (n : ℕ) : ℤ :=
  A069924.P1533727129138465007.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A069924.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070106.P12550544921749035355

`A059169(n+1)-A070098(n+1)`
-/

namespace A070106.P12550544921749035355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059169 (n + 1) - A070098 (n + 1)

end

end A070106.P12550544921749035355

noncomputable section

/-- A070106: Number of integer triangles with perimeter n which are obtuse and isosceles.

Offset 1, canonical program `A070106.P12550544921749035355`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070106 (n : ℕ) : ℤ :=
  A070106.P12550544921749035355.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070106.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070563.P11869556616697573668

`A011655(n+1)*A353815(n+1)`
-/

namespace A070563.P11869556616697573668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 (n + 1) * A353815 (n + 1)

end

end A070563.P11869556616697573668

noncomputable section

/-- A070563: a(n) = 0 if 3 divides the Ramanujan number tau(n) (A000594(n)), otherwise 1.

Offset 1, canonical program `A070563.P11869556616697573668`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070563 (n : ℕ) : ℤ :=
  A070563.P11869556616697573668.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070563.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A070610.P5818742011114903418

`A074754(A000203(n+1))`
-/

namespace A070610.P5818742011114903418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074754 (A000203 (n + 1)).toNat

end

end A070610.P5818742011114903418

noncomputable section

/-- A070610: Number of positive integers k such that sigma(k) divides sigma(n).

Offset 1, canonical program `A070610.P5818742011114903418`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070610 (n : ℕ) : ℤ :=
  A070610.P5818742011114903418.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A070610.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A073311.P3389041860886676273

`∑{d}[n+1, A008683(#)*A304575((n+1)/#)]`
-/

namespace A073311.P3389041860886676273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A304575 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A073311.P3389041860886676273

noncomputable section

/-- A073311: Number of squarefree numbers in the reduced residue system of n.

Offset 1, canonical program `A073311.P3389041860886676273`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073311 (n : ℕ) : ℤ :=
  A073311.P3389041860886676273.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073311.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A073882.P10708538489612221498

`A117490(n+1)+A010051(n+1)`
-/

namespace A073882.P10708538489612221498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117490 (n + 1) + A010051 (n + 1)

end

end A073882.P10708538489612221498

noncomputable section

/-- A073882: Number of primes between n and n^2.

Offset 1, canonical program `A073882.P10708538489612221498`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073882 (n : ℕ) : ℤ :=
  A073882.P10708538489612221498.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073882.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A055640.P11694689918486202378

`A055642(n)-A055641(n)`
-/

namespace A055640.P11694689918486202378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n - A055641 n

end

end A055640.P11694689918486202378

noncomputable section

/-- A055640: Number of nonzero digits in decimal expansion of n.

Offset 0, canonical program `A055640.P11694689918486202378`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055640 (n : ℕ) : ℤ :=
  A055640.P11694689918486202378.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A055640.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A073779.P14309526426205803288

`A077267(A000040(n+1))`
-/

namespace A073779.P14309526426205803288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077267 (A000040 (n + 1)).toNat

end

end A073779.P14309526426205803288

noncomputable section

/-- A073779: Number of 0's in base-3 representation of n-th prime.

Offset 1, canonical program `A073779.P14309526426205803288`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073779 (n : ℕ) : ℤ :=
  A073779.P14309526426205803288.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A073779.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A043489.P7351051359913768251

`eq[n, n*A055641(n)]`
-/

namespace A043489.P7351051359913768251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A055641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043489.P7351051359913768251

noncomputable section

/-- A043489: Numbers having one 0 in base 10.

Offset 1, canonical program `A043489.P7351051359913768251`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2359 terms. -/
def A043489 (n : ℕ) : ℤ :=
  (A043489.P7351051359913768251.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2359 terms. -/
def A043489.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043490.P9431805500912801668

`eq[2, A055641(n)]`
-/

namespace A043490.P9431805500912801668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043490.P9431805500912801668

noncomputable section

/-- A043490: Numbers having two 0's in base 10.

Offset 1, canonical program `A043490.P9431805500912801668`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 252 terms. -/
def A043490 (n : ℕ) : ℤ :=
  (A043490.P9431805500912801668.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 252 terms. -/
def A043490.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043548.P6626003684055450292

`A087811(A004277(n)-A055086(n))`
-/

namespace A043548.P6626003684055450292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087811 (A004277 n - A055086 n).toNat

end

end A043548.P6626003684055450292

noncomputable section

/-- A043548: Least separator of first n Egyptian fractions; i.e., least k for which the integers floor(k/m) for m=1,2,...,n are distinct.

Offset 1, canonical program `A043548.P6626003684055450292`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1687 terms. -/
def A043548 (n : ℕ) : ℤ :=
  A043548.P6626003684055450292.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1687 terms. -/
def A043548.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043683.P15879057774830679380

`A043573(1+n)/2`
-/

namespace A043683.P15879057774830679380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A043573 (1 + n) : ℚ) / 2

end

end A043683.P15879057774830679380

noncomputable section

/-- A043683: a(n) = (1/2)*(n-th number whose base-2 representation has exactly 6 runs).

Offset 1, canonical program `A043683.P15879057774830679380`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A043683 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A043683.P15879057774830679380.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A043683.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043733.P8660562527125886499

`∩[2*n, A043721(n+1)]`
-/

namespace A043733.P8660562527125886499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043721 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A043733.P8660562527125886499

noncomputable section

/-- A043733: Numbers whose number of runs in their base-2 representation is congruent to 0 mod 6.

Offset 1, canonical program `A043733.P8660562527125886499`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4898 terms. -/
def A043733 (n : ℕ) : ℤ :=
  (A043733.P8660562527125886499.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4898 terms. -/
def A043733.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043736.P4860904662440002957

`∩[2*n+1, A043721(n+1)]`
-/

namespace A043736.P4860904662440002957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043721 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A043736.P4860904662440002957

noncomputable section

/-- A043736: Numbers whose number of runs in their base-2 representation is congruent to 3 mod 6.

Offset 1, canonical program `A043736.P4860904662440002957`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5102 terms. -/
def A043736 (n : ℕ) : ℤ :=
  (A043736.P4860904662440002957.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5102 terms. -/
def A043736.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043737.P17945671201897897564

`∩[2*n, A043722(n+1)]`
-/

namespace A043737.P17945671201897897564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043722 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A043737.P17945671201897897564

noncomputable section

/-- A043737: Numbers whose number of runs in the base-2 representation is congruent to 4 mod 6.

Offset 1, canonical program `A043737.P17945671201897897564`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4058 terms. -/
def A043737 (n : ℕ) : ℤ :=
  (A043737.P17945671201897897564.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4058 terms. -/
def A043737.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043738.P15142826147108258373

`∩[2*n+1, A043723(n+1)]`
-/

namespace A043738.P15142826147108258373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A043738.P15142826147108258373

noncomputable section

/-- A043738: Numbers whose number of runs in the base-2 representation is congruent to 5 mod 6.

Offset 1, canonical program `A043738.P15142826147108258373`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3957 terms. -/
def A043738 (n : ℕ) : ℤ :=
  (A043738.P15142826147108258373.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3957 terms. -/
def A043738.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A044438.P5204322575316227369

`lt[A023713(n+1), A006288(n)%A023713(n+2)]`
-/

namespace A044438.P5204322575316227369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006288 n) (A023713 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A044438.P5204322575316227369

noncomputable section

/-- A044438: Numbers n such that string 1,2 occurs in the base 3 representation of n but not of n+1.

Offset 1, canonical program `A044438.P5204322575316227369`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 609 terms. -/
def A044438 (n : ℕ) : ℤ :=
  (A044438.P5204322575316227369.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 609 terms. -/
def A044438.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A044975.P9580616891766218747

`A005823(eq[3, A008687(n)])`
-/

namespace A044975.P9580616891766218747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008687 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005823 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A044975.P9580616891766218747

noncomputable section

/-- A044975: Numbers whose base-3 representation contains exactly two 0's and no 1's.

Offset 1, canonical program `A044975.P9580616891766218747`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. -/
def A044975 (n : ℕ) : ℤ :=
  A044975.P9580616891766218747.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. -/
def A044975.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A044980.P4515869477869152908

`A005823(eq[4, A008687(n)])`
-/

namespace A044980.P4515869477869152908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008687 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005823 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A044980.P4515869477869152908

noncomputable section

/-- A044980: Numbers whose base-3 representation contains exactly three 0's and no 1's.

Offset 1, canonical program `A044980.P4515869477869152908`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 718 terms. -/
def A044980 (n : ℕ) : ℤ :=
  A044980.P4515869477869152908.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 718 terms. -/
def A044980.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045066.P6394012223862104434

`A023717(eq[1, A077267(n)])`
-/

namespace A045066.P6394012223862104434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077267 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023717 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A045066.P6394012223862104434

noncomputable section

/-- A045066: Numbers whose base-4 representation contains exactly one 0 and no 3's.

Offset 1, canonical program `A045066.P6394012223862104434`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1843 terms. -/
def A045066 (n : ℕ) : ℤ :=
  A045066.P6394012223862104434.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1843 terms. -/
def A045066.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045086.P7463971190154693710

`A023709(A023692(1+n)+1)`
-/

namespace A045086.P7463971190154693710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023709 (A023692 (1 + n) + 1).toNat

end

end A045086.P7463971190154693710

noncomputable section

/-- A045086: Numbers whose base-4 representation contains no 1's and exactly one 2.

Offset 1, canonical program `A045086.P7463971190154693710`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1152 terms. -/
def A045086 (n : ℕ) : ℤ :=
  A045086.P7463971190154693710.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1152 terms. -/
def A045086.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045090.P6826620149232587945

`A023713(A023692(1+n)+1)`
-/

namespace A045090.P6826620149232587945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023713 (A023692 (1 + n) + 1).toNat

end

end A045090.P6826620149232587945

noncomputable section

/-- A045090: Numbers whose base-4 representation contains exactly one 1 and no 2's.

Offset 1, canonical program `A045090.P6826620149232587945`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1152 terms. -/
def A045090 (n : ℕ) : ℤ :=
  A045090.P6826620149232587945.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1152 terms. -/
def A045090.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045112.P14802096845977315316

`A023709(A023701(1+n)+1)`
-/

namespace A045112.P14802096845977315316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023709 (A023701 (1 + n) + 1).toNat

end

end A045112.P14802096845977315316

noncomputable section

/-- A045112: Numbers whose base-4 representation contains no 1's and exactly three 3's.

Offset 1, canonical program `A045112.P14802096845977315316`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2599 terms. -/
def A045112 (n : ℕ) : ℤ :=
  A045112.P14802096845977315316.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2599 terms. -/
def A045112.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045114.P17777384326411570854

`A023717(A023692(1+n))`
-/

namespace A045114.P17777384326411570854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023717 (A023692 (1 + n)).toNat

end

end A045114.P17777384326411570854

noncomputable section

/-- A045114: Numbers whose base-4 representation contains exactly one 1 and no 3's.

Offset 1, canonical program `A045114.P17777384326411570854`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1152 terms. -/
def A045114 (n : ℕ) : ℤ :=
  A045114.P17777384326411570854.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1152 terms. -/
def A045114.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045124.P1610314079926387521

`A023717(A023694(n+1))`
-/

namespace A045124.P1610314079926387521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023717 (A023694 (n + 1)).toNat

end

end A045124.P1610314079926387521

noncomputable section

/-- A045124: Numbers whose base-4 representation contains exactly three 1's and no 3's.

Offset 1, canonical program `A045124.P1610314079926387521`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2696 terms. -/
def A045124 (n : ℕ) : ℤ :=
  A045124.P1610314079926387521.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2696 terms. -/
def A045124.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045136.P2390540719279720553

`A023713(A023701(1+n)+1)`
-/

namespace A045136.P2390540719279720553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023713 (A023701 (1 + n) + 1).toNat

end

end A045136.P2390540719279720553

noncomputable section

/-- A045136: Numbers whose base-4 representation contains no 2's and exactly three 3's.

Offset 1, canonical program `A045136.P2390540719279720553`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2599 terms. -/
def A045136 (n : ℕ) : ℤ :=
  A045136.P2390540719279720553.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2599 terms. -/
def A045136.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045148.P11579014807159356716

`A023717(A023701(1+n))`
-/

namespace A045148.P11579014807159356716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023717 (A023701 (1 + n)).toNat

end

end A045148.P11579014807159356716

noncomputable section

/-- A045148: Numbers whose base-4 representation contains exactly three 2's and no 3's.

Offset 1, canonical program `A045148.P11579014807159356716`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2599 terms. -/
def A045148 (n : ℕ) : ℤ :=
  A045148.P11579014807159356716.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2599 terms. -/
def A045148.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045655.P11856846088611068955

`∑{d}[n, #*A038199(#)]+1`
-/

namespace A045655.P11856846088611068955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A038199 d + 1

end

end A045655.P11856846088611068955

noncomputable section

/-- A045655: Number of 2n-bead balanced binary strings, rotationally equivalent to reversed complement.

Offset 0, canonical program `A045655.P11856846088611068955`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. -/
def A045655 (n : ℕ) : ℤ :=
  A045655.P11856846088611068955.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. -/
def A045655.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045664.P10163269847227854319

`A000007(n)+n*A027375(n)`
-/

namespace A045664.P10163269847227854319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (n : ℤ) * A027375 n

end

end A045664.P10163269847227854319

noncomputable section

/-- A045664: Number of 2n-bead balanced binary strings of fundamental period 2n, rotationally equivalent to reversed complement.

Offset 0, canonical program `A045664.P10163269847227854319`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. -/
def A045664 (n : ℕ) : ℤ :=
  A045664.P10163269847227854319.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. -/
def A045664.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045702.P12133408421495653447

`record[A007598(row(n))+A141169(n)²]`
-/

namespace A045702.P12133408421495653447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 (SequenceMachineLib.triRow n) + A141169 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A045702.P12133408421495653447

noncomputable section

/-- A045702: Sums of two squares of Fibonacci numbers.

Offset 1, canonical program `A045702.P12133408421495653447`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. -/
def A045702 (n : ℕ) : ℤ :=
  A045702.P12133408421495653447.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. -/
def A045702.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045717.P14974844081395038994

`A034953(n+1)-∑[A000040(n+1)]`
-/

namespace A045717.P14974844081395038994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034953 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A045717.P14974844081395038994

noncomputable section

/-- A045717: For each prime p take the sum of nonprimes < p.

Offset 1, canonical program `A045717.P14974844081395038994`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045717 (n : ℕ) : ℤ :=
  A045717.P14974844081395038994.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045717.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045751.P2664961897306149397

`eq[0, A101264(2*n)]`
-/

namespace A045751.P2664961897306149397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A045751.P2664961897306149397

noncomputable section

/-- A045751: Numbers k such that 4*k + 1 is not prime.

Offset 1, canonical program `A045751.P2664961897306149397`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045751 (n : ℕ) : ℤ :=
  (A045751.P2664961897306149397.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045751.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045752.P3490376513677938941

`eq[0, A101264(2*n+1)]+1`
-/

namespace A045752.P3490376513677938941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A045752.P3490376513677938941

noncomputable section

/-- A045752: 4n-1 is composite.

Offset 1, canonical program `A045752.P3490376513677938941`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045752 (n : ℕ) : ℤ :=
  (A045752.P3490376513677938941.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045752.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045776.P5877182421305232441

`A062028(a(n-1))-a(n-1)%A007953(a(n-1))` with `a(0)=1`
-/

namespace A045776.P5877182421305232441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A062028 (a (n - 1)).toNat - Int.tmod (a (n - 1)) (A007953 (a (n - 1)).toNat)

end

end A045776.P5877182421305232441

noncomputable section

/-- A045776: a(n+1) is smallest multiple of (sum of digits of a(n)) which is > a(n).

Offset 0, canonical program `A045776.P5877182421305232441`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 670 terms. -/
def A045776 (n : ℕ) : ℤ :=
  A045776.P5877182421305232441.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 670 terms. -/
def A045776.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045833.P12838744438603727675

`∑{d}[A091684(n), A102283(#)]`
-/

namespace A045833.P12838744438603727675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091684 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A102283 d

end

end A045833.P12838744438603727675

noncomputable section

/-- A045833: Expansion of eta(q^9)^3 / eta(q^3) in powers of q.

Offset 0, canonical program `A045833.P12838744438603727675`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045833 (n : ℕ) : ℤ :=
  A045833.P12838744438603727675.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045833.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045890.P3522164862785645351

`Δ[Δ[A039919(A028310(n))]]`
-/

namespace A045890.P3522164862785645351
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039919 (A028310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A045890.P3522164862785645351

noncomputable section

/-- A045890: Catafusenes (see reference for precise definition).

Offset 0, canonical program `A045890.P3522164862785645351`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. -/
def A045890 (n : ℕ) : ℤ :=
  A045890.P3522164862785645351.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. -/
def A045890.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045902.P1362283279913711618

`Δ[Δ[A045445(A028310(n))]]`
-/

namespace A045902.P1362283279913711618
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045445 (A028310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A045902.P1362283279913711618

noncomputable section

/-- A045902: Catafusenes (see reference for precise definition).

Offset 0, canonical program `A045902.P1362283279913711618`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. -/
def A045902 (n : ℕ) : ℤ :=
  A045902.P1362283279913711618.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. -/
def A045902.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045919.P1655037688969852453

`∑[A045917(1+n)]`
-/

namespace A045919.P1655037688969852453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A045919.P1655037688969852453

noncomputable section

/-- A045919: Partial sum of Goldbach numbers A045917.

Offset 1, canonical program `A045919.P1655037688969852453`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045919 (n : ℕ) : ℤ :=
  A045919.P1655037688969852453.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045919.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046302.P14230165923865904189

`lcm(A046301(n+1), A090090(n+1))`
-/

namespace A046302.P14230165923865904189
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A046301 (n + 1)) (A090090 (n + 1))

end

end A046302.P14230165923865904189

noncomputable section

/-- A046302: Products of 4 successive primes.

Offset 1, canonical program `A046302.P14230165923865904189`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A046302 (n : ℕ) : ℤ :=
  (A046302.P14230165923865904189.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A046302.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046318.P16238112957922994965

`record[A000265(A014614(n+14))]`
-/

namespace A046318.P16238112957922994965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A014614 (n + 14)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046318.P16238112957922994965

noncomputable section

/-- A046318: Odd numbers divisible by exactly 5 primes (counted with multiplicity).

Offset 1, canonical program `A046318.P16238112957922994965`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1775 terms. -/
def A046318 (n : ℕ) : ℤ :=
  A046318.P16238112957922994965.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1775 terms. -/
def A046318.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046684.P6655960875311446709

`eq[1, A179930(1+n)]+1`
-/

namespace A046684.P6655960875311446709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179930 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046684.P6655960875311446709

noncomputable section

/-- A046684: Numbers k such that k and sum of squares of divisors of k are relatively prime.

Offset 1, canonical program `A046684.P6655960875311446709`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6671 terms. -/
def A046684 (n : ℕ) : ℤ :=
  (A046684.P6655960875311446709.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6671 terms. -/
def A046684.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046704.P5960300289646636336

`p?[A000040(n+1)*A001222(A007605(n+1))]`
-/

namespace A046704.P5960300289646636336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A001222 (A007605 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A046704.P5960300289646636336

noncomputable section

/-- A046704: Additive primes: sum of digits is a prime.

Offset 1, canonical program `A046704.P5960300289646636336`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4086 terms. -/
def A046704 (n : ℕ) : ℤ :=
  A046704.P5960300289646636336.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4086 terms. -/
def A046704.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046954.P694286273819023645

`eq[0, A101264(3*n)]`
-/

namespace A046954.P694286273819023645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A046954.P694286273819023645

noncomputable section

/-- A046954: Numbers k such that 6*k + 1 is nonprime.

Offset 1, canonical program `A046954.P694286273819023645`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A046954 (n : ℕ) : ℤ :=
  (A046954.P694286273819023645.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A046954.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046971.P1759314852335327146

`∏[char[A045716(n+1)-1]+1]`
-/

namespace A046971.P1759314852335327146
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045716 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A046971.P1759314852335327146

noncomputable section

/-- A046971: Maximal value of number of unitary divisors (see A034444) for integers in binary order range of n.

Offset 1, canonical program `A046971.P1759314852335327146`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3129 terms. -/
def A046971 (n : ℕ) : ℤ :=
  (A046971.P1759314852335327146.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3129 terms. -/
def A046971.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047075.P16391672911939574512

`record[A168256(n)-A000108(A025581(n))]`
-/

namespace A047075.P16391672911939574512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168256 n - A000108 (A025581 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A047075.P16391672911939574512

noncomputable section

/-- A047075: All differences C(j)-C(i), j>i, of Catalan numbers A000108.

Offset 0, canonical program `A047075.P16391672911939574512`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9721 terms. -/
def A047075 (n : ℕ) : ℤ :=
  A047075.P16391672911939574512.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9721 terms. -/
def A047075.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047086.P9931684659440086398

`A047083(2*n+1)-A047082(2*n+1)`
-/

namespace A047086.P9931684659440086398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047083 (2 * n + 1) - A047082 (2 * n + 1)

end

end A047086.P9931684659440086398

noncomputable section

/-- A047086: a(n) = T(2*n+1, n), array T as in A047080.

Offset 0, canonical program `A047086.P9931684659440086398`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 189 terms. -/
def A047086 (n : ℕ) : ℤ :=
  A047086.P9931684659440086398.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 189 terms. -/
def A047086.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047171.P3617621157085985974

`A057428(n)+A037952(n)`
-/

namespace A047171.P3617621157085985974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A037952 n

end

end A047171.P3617621157085985974

noncomputable section

/-- A047171: Number of nonempty subsets of {1,2,...,n} in which exactly 1/2 of the elements are <= (n-1)/2.

Offset 0, canonical program `A047171.P3617621157085985974`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. -/
def A047171 (n : ℕ) : ℤ :=
  A047171.P3617621157085985974.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. -/
def A047171.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047750.P12493302567825772526

`∑{#}[n, A047749(#)*A047749(n-#)]`
-/

namespace A047750.P12493302567825772526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A047749 k * A047749 (n - k)

end

end A047750.P12493302567825772526

noncomputable section

/-- A047750: If n mod 2 = 0 then m := n/2 and a(n) = (3*m)!*(5*m+1)/((m+1)!*(2*m+1)!); otherwise m := (n-1)/2, a(n) = 6*(3*m+2)!/(m!*(2*m+3)!).

Offset 0, canonical program `A047750.P12493302567825772526`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 249 terms. -/
def A047750 (n : ℕ) : ℤ :=
  A047750.P12493302567825772526.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 249 terms. -/
def A047750.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047755.P17216177778010743063

`(A001764(n)-A047749(n))/2`
-/

namespace A047755.P17216177778010743063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001764 n - A047749 n : ℚ) / 2

end

end A047755.P17216177778010743063

noncomputable section

/-- A047755: a(n) = A047752(12n+5).

Offset 0, canonical program `A047755.P17216177778010743063`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. -/
def A047755 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A047755.P17216177778010743063.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. -/
def A047755.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047791.P9707445729224729229

`record[(n+1)*A010051(A062028(n+1))]`
-/

namespace A047791.P9707445729224729229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A010051 (A062028 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A047791.P9707445729224729229

noncomputable section

/-- A047791: Numbers n such that n plus digit sum of n (A007953) equals a prime.

Offset 1, canonical program `A047791.P9707445729224729229`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1234 terms. -/
def A047791 (n : ℕ) : ℤ :=
  A047791.P9707445729224729229.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1234 terms. -/
def A047791.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047845.P10472410554983521945

`eq[0, A101264(n)]`
-/

namespace A047845.P10472410554983521945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A047845.P10472410554983521945

noncomputable section

/-- A047845: a(n) = (m-1)/2, where m is the n-th odd nonprime (A014076(n)).

Offset 1, canonical program `A047845.P10472410554983521945`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A047845 (n : ℕ) : ℤ :=
  (A047845.P10472410554983521945.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A047845.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047882.P2941372364781327093

`A047881(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A047882.P2941372364781327093
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047881 n : ℚ) / 2

end

end A047882.P2941372364781327093

noncomputable section

/-- A047882: a(n) = A047881(n) / 2.

Offset 0, canonical program `A047882.P2941372364781327093`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A047881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A047882 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A047882.P2941372364781327093.a n)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A047881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A047882.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A047972.P12401252622405867247

`A049581(A130290(n+1))`
-/

namespace A047972.P12401252622405867247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049581 (A130290 (n + 1)).toNat

end

end A047972.P12401252622405867247

noncomputable section

/-- A047972: Distance of n-th prime to nearest square.

Offset 1, canonical program `A047972.P12401252622405867247`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2262 terms. -/
def A047972 (n : ℕ) : ℤ :=
  A047972.P12401252622405867247.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2262 terms. -/
def A047972.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A048457.P17368363527500543387

`∑{#}[n, C(n, #)*A345071(#+1)]`
-/

namespace A048457.P17368363527500543387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A345071 (k + 1)

end

end A048457.P17368363527500543387

noncomputable section

/-- A048457: Last odd terms from generation 2 onwards.

Offset 1, canonical program `A048457.P17368363527500543387`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. -/
def A048457 (n : ℕ) : ℤ :=
  A048457.P17368363527500543387.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. -/
def A048457.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A048633.P1441411904083909438

`gcd(A001405(n+1), A034386(n+1))`
-/

namespace A048633.P1441411904083909438
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001405 (n + 1)) (A034386 (n + 1))

end

end A048633.P1441411904083909438

noncomputable section

/-- A048633: Largest squarefree number dividing n-th central binomial coefficient C(n,[ n/2 ]).

Offset 1, canonical program `A048633.P1441411904083909438`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. -/
def A048633 (n : ℕ) : ℤ :=
  (A048633.P1441411904083909438.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. -/
def A048633.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A048645.P13153933333519944865

`∑[A232089(abs(1-n))]`
-/

namespace A048645.P13153933333519944865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232089 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048645.P13153933333519944865

noncomputable section

/-- A048645: Integers with one or two 1-bits in their binary expansion.

Offset 1, canonical program `A048645.P13153933333519944865`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A048645 (n : ℕ) : ℤ :=
  A048645.P13153933333519944865.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A048645.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A048733.P10785183318991941354

`A048730(n)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048733.P10785183318991941354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048730 n : ℚ) / 4

end

end A048733.P10785183318991941354

noncomputable section

/-- A048733: a(n) = A048730(n)/4.

Offset 0, canonical program `A048733.P10785183318991941354`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048730, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A048733 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A048733.P10785183318991941354.a n)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048730, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A048733.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A049032.P6256970175047943519

`A000292(A057353(n))*A110655(n)`
-/

namespace A049032.P6256970175047943519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A057353 n).toNat * A110655 n

end

end A049032.P6256970175047943519

noncomputable section

/-- A049032: A049031/2.

Offset 1, canonical program `A049032.P6256970175047943519`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A049032 (n : ℕ) : ℤ :=
  A049032.P6256970175047943519.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A049032.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049195.P7381529559572275784

`lt[A008683(∏{p}[n+1, #-1]*A003557(n+1))², 1]+1`
-/

namespace A049195.P7381529559572275784
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1)) * A003557 (n + 1)).toNat ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A049195.P7381529559572275784

noncomputable section

/-- A049195: Numbers k such that the Euler totient function phi(k) is divisible by a square.

Offset 1, canonical program `A049195.P7381529559572275784`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9256 terms. -/
def A049195 (n : ℕ) : ℤ :=
  (A049195.P7381529559572275784.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9256 terms. -/
def A049195.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049231.P1078354899549931316

`p?[A005117(n+1)+2]`
-/

namespace A049231.P1078354899549931316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A049231.P1078354899549931316

noncomputable section

/-- A049231: Primes p such that p - 2 is squarefree.

Offset 1, canonical program `A049231.P1078354899549931316`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7175 terms. -/
def A049231 (n : ℕ) : ℤ :=
  A049231.P1078354899549931316.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7175 terms. -/
def A049231.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049233.P6371991846237013089

`p?[A005117(n+1)-2]`
-/

namespace A049233.P6371991846237013089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A049233.P6371991846237013089

noncomputable section

/-- A049233: Primes p such that p + 2 is squarefree.

Offset 1, canonical program `A049233.P6371991846237013089`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7192 terms. -/
def A049233 (n : ℕ) : ℤ :=
  A049233.P6371991846237013089.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7192 terms. -/
def A049233.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049343.P4245191771258133539

`eq[∑{digits}[n², #], A004092(n)]`
-/

namespace A049343.P4245191771258133539
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A049343.P4245191771258133539

noncomputable section

/-- A049343: Numbers m such that 2m and m^2 have same digit sum.

Offset 1, canonical program `A049343.P4245191771258133539`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 259 terms. -/
def A049343 (n : ℕ) : ℤ :=
  (A049343.P4245191771258133539.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 259 terms. -/
def A049343.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049445.P7939714702885269085

`lt[lcm(n, A000120(n)), 2*n]`
-/

namespace A049445.P7939714702885269085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A000120 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A049445.P7939714702885269085

noncomputable section

/-- A049445: Numbers k with the property that the number of 1's in binary expansion of k (see A000120) divides k.

Offset 1, canonical program `A049445.P7939714702885269085`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1764 terms. -/
def A049445 (n : ℕ) : ℤ :=
  (A049445.P7939714702885269085.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1764 terms. -/
def A049445.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049491.P3427742740246822641

`p?[A065091(n+2)-A171442(n)]`
-/

namespace A049491.P3427742740246822641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 2) - A171442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A049491.P3427742740246822641

noncomputable section

/-- A049491: Numbers k such that k and k+128 are both prime.

Offset 1, canonical program `A049491.P3427742740246822641`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1250 terms. -/
def A049491 (n : ℕ) : ℤ :=
  A049491.P3427742740246822641.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1250 terms. -/
def A049491.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049563.P8325218319628296000

`gcd(A175217(n+1), A179546(n+1))`
-/

namespace A049563.P8325218319628296000
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A175217 (n + 1)) (A179546 (n + 1))

end

end A049563.P8325218319628296000

noncomputable section

/-- A049563: a(n) = ((prime(n)-1)! + 1) mod (prime(n) + 2).

Offset 1, canonical program `A049563.P8325218319628296000`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A049563 (n : ℕ) : ℤ :=
  (A049563.P8325218319628296000.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A049563.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049579.P9136295119594597063

`lt[2, A001223(n+1)]+1`
-/

namespace A049579.P9136295119594597063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A049579.P9136295119594597063

noncomputable section

/-- A049579: Numbers k such that prime(k)+2 divides (prime(k)-1)!.

Offset 1, canonical program `A049579.P9136295119594597063`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A049579 (n : ℕ) : ℤ :=
  (A049579.P9136295119594597063.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A049579.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049591.P2776477659953961474

`A065091(lt[2, A001223(n+1)])`
-/

namespace A049591.P2776477659953961474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A049591.P2776477659953961474

noncomputable section

/-- A049591: Odd primes p such that p+2 is composite.

Offset 1, canonical program `A049591.P2776477659953961474`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8730 terms. -/
def A049591 (n : ℕ) : ℤ :=
  A049591.P2776477659953961474.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8730 terms. -/
def A049591.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049608.P5595049344824173722

`A035029(n)-A089382(n)`
-/

namespace A049608.P5595049344824173722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035029 n - A089382 n

end

end A049608.P5595049344824173722

noncomputable section

/-- A049608: a(n)=T(n,n+2), array T as in A049600.

Offset 0, canonical program `A049608.P5595049344824173722`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. -/
def A049608 (n : ℕ) : ℤ :=
  A049608.P5595049344824173722.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. -/
def A049608.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049815.P7841907269452352483

`∑[∑{d}[n+1, A332684(#)]+1]`
-/

namespace A049815.P7841907269452352483
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A332684 d + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A049815.P7841907269452352483

noncomputable section

/-- A049815: a(n) = Sum_{k=1..n} T(n,k), array T as in A049805.

Offset 1, canonical program `A049815.P7841907269452352483`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 981 terms. -/
def A049815 (n : ℕ) : ℤ :=
  A049815.P7841907269452352483.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 981 terms. -/
def A049815.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050152.P13672453519824869841

`A035029(n)-A047781(n+1)`
-/

namespace A050152.P13672453519824869841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035029 n - A047781 (n + 1)

end

end A050152.P13672453519824869841

noncomputable section

/-- A050152: a(n) = T(n,n+3), array T as in A050143.

Offset 0, canonical program `A050152.P13672453519824869841`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. -/
def A050152 (n : ℕ) : ℤ :=
  A050152.P13672453519824869841.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. -/
def A050152.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050519.P4559216773871199938

`A032742(A139280(n+1))+27`
-/

namespace A050519.P4559216773871199938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A139280 (n + 1)).toNat + 27

end

end A050519.P4559216773871199938

noncomputable section

/-- A050519: Increments of arithmetic progression of at least 6 terms having the same value of phi in A050518.

Offset 1, canonical program `A050519.P4559216773871199938`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. -/
def A050519 (n : ℕ) : ℤ :=
  A050519.P4559216773871199938.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. -/
def A050519.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050607.P8984009073988029614

`lt[A000999(n), 2]`
-/

namespace A050607.P8984009073988029614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000999 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A050607.P8984009073988029614

noncomputable section

/-- A050607: Numbers k such that base 5 expansion matches (0|1|2)*((0|1)(3|4))?(0|1|2)*.

Offset 1, canonical program `A050607.P8984009073988029614`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2430 terms. -/
def A050607 (n : ℕ) : ℤ :=
  (A050607.P8984009073988029614.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2430 terms. -/
def A050607.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050625.P8966498542950054992

`lt[A055642(n), A051064(n+1)]+1`
-/

namespace A050625.P8966498542950054992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051064 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A050625.P8966498542950054992

noncomputable section

/-- A050625: Divisible by 3^k (where k is digit length of a(n)).

Offset 1, canonical program `A050625.P8966498542950054992`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 158 terms. -/
def A050625 (n : ℕ) : ℤ :=
  (A050625.P8966498542950054992.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 158 terms. -/
def A050625.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050798.P8630715380825418408

`eq[gcd(6, A158478(n)), A193330(n)]`
-/

namespace A050798.P8630715380825418408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A158478 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193330 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A050798.P8630715380825418408

noncomputable section

/-- A050798: Numbers n such that m = n^2 + 1 is expressible as the sum of two nonzero squares in exactly two ways.

Offset 1, canonical program `A050798.P8630715380825418408`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3816 terms. -/
def A050798 (n : ℕ) : ℤ :=
  (A050798.P8630715380825418408.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3816 terms. -/
def A050798.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050803.P14155091074571943170

`lt[0, A025426(n)]^3`
-/

namespace A050803.P14155091074571943170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 3

end

end A050803.P14155091074571943170

noncomputable section

/-- A050803: Cubes expressible as the sum of two nonzero squares in at least one way.

Offset 1, canonical program `A050803.P14155091074571943170`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1427 terms. -/
def A050803 (n : ℕ) : ℤ :=
  (A050803.P14155091074571943170.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1427 terms. -/
def A050803.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051010.P576905988998831256

`A107435(abs(3*n-1-n)-n+1)-A010054(n)`
-/

namespace A051010.P576905988998831256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107435 (|(3 * n : ℤ) - 1 - (n : ℤ)| - (n : ℤ) + 1).toNat - A010054 n

end

end A051010.P576905988998831256

noncomputable section

/-- A051010: Triangle T(m,n) giving of number of steps in the Euclidean algorithm for gcd(m,n) with 0<=m<n.

Offset 1, canonical program `A051010.P576905988998831256`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051010 (n : ℕ) : ℤ :=
  A051010.P576905988998831256.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051010.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051195.P18252155353491620653

`(1+n)*Δ[A129366(n)]`
-/

namespace A051195.P18252155353491620653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129366 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (f1 (n + 1) - f1 n)

end

end A051195.P18252155353491620653

noncomputable section

/-- A051195: T(2n+2,n), array T as in A050186; a count of aperiodic binary words.

Offset 0, canonical program `A051195.P18252155353491620653`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A051195 (n : ℕ) : ℤ :=
  A051195.P18252155353491620653.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A051195.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051276.P61944378441826423

`gcd(12, Δ[A034935(n)])`
-/

namespace A051276.P61944378441826423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034935 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 12 (f1 (n + 1) - f1 n)

end

end A051276.P61944378441826423

noncomputable section

/-- A051276: Nonzero coefficients in one of the 5-adic expansions of sqrt(-1).

Offset 0, canonical program `A051276.P61944378441826423`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A051276 (n : ℕ) : ℤ :=
  (A051276.P61944378441826423.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. -/
def A051276.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051291.P4585347717719125515

`A110236(n+1)+A004148(n)-A051286(n)`
-/

namespace A051291.P4585347717719125515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110236 (n + 1) + (A004148 n - A051286 n)

end

end A051291.P4585347717719125515

noncomputable section

/-- A051291: Whitney number of level n of the lattice of the ideals of the fence of order 2*n + 1.

Offset 0, canonical program `A051291.P4585347717719125515`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. -/
def A051291 (n : ℕ) : ℤ :=
  A051291.P4585347717719125515.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. -/
def A051291.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051350.P17682407915315811179

`∑[∑{digits}[A141468(1+n), #]]`
-/

namespace A051350.P17682407915315811179
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A051350.P17682407915315811179

noncomputable section

/-- A051350: Sum of digit-sums of first n nonprimes.

Offset 0, canonical program `A051350.P17682407915315811179`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051350 (n : ℕ) : ℤ :=
  (A051350.P17682407915315811179.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051350.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051351.P6493723572968094148

`∑[A007605(A000007(n)+n)]-2`
-/

namespace A051351.P6493723572968094148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007605 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A051351.P6493723572968094148

noncomputable section

/-- A051351: a(n) = a(n-1) + sum of digits of n-th prime; a(0) = 0.

Offset 0, canonical program `A051351.P6493723572968094148`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051351 (n : ℕ) : ℤ :=
  A051351.P6493723572968094148.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051351.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051369.P3720303996826784203

`A004159(a(n-1))+a(n-1)` with `a(0)=3`
-/

namespace A051369.P3720303996826784203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A004159 (a (n - 1)).toNat + a (n - 1)

end

end A051369.P3720303996826784203

noncomputable section

/-- A051369: a(n+1) = a(n) + sum of digits of a(n)^2, with a(1) = 3.

Offset 1, canonical program `A051369.P3720303996826784203`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 318 terms. -/
def A051369 (n : ℕ) : ℤ :=
  A051369.P3720303996826784203.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 318 terms. -/
def A051369.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051370.P16333339530751387422

`A004159(a(n-1))+a(n-1)` with `a(0)=8`
-/

namespace A051370.P16333339530751387422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  A004159 (a (n - 1)).toNat + a (n - 1)

end

end A051370.P16333339530751387422

noncomputable section

/-- A051370: a(n+1) = a(n) + sum of digits of a(n)^2, with a(1) = 8.

Offset 1, canonical program `A051370.P16333339530751387422`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 317 terms. -/
def A051370 (n : ℕ) : ℤ :=
  A051370.P16333339530751387422.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 317 terms. -/
def A051370.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051373.P62567746208219066

`A004164(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A051373.P62567746208219066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004164 (a (n - 1)).toNat + a (n - 1)

end

end A051373.P62567746208219066

noncomputable section

/-- A051373: a(n+1) = a(n) + sum of digits of (a(n)^3).

Offset 1, canonical program `A051373.P62567746208219066`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 222 terms. -/
def A051373 (n : ℕ) : ℤ :=
  A051373.P62567746208219066.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 222 terms. -/
def A051373.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051408.P15079108207671988781

`A004164(a(n-1))+a(n-1)` with `a(0)=3`
-/

namespace A051408.P15079108207671988781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A004164 (a (n - 1)).toNat + a (n - 1)

end

end A051408.P15079108207671988781

noncomputable section

/-- A051408: a(n+1) = a(n) + sum of digits of (a(n)^3).

Offset 1, canonical program `A051408.P15079108207671988781`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A051408 (n : ℕ) : ℤ :=
  A051408.P15079108207671988781.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A051408.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051409.P11390321377571457585

`A004164(a(n-1))+a(n-1)` with `a(0)=4`
-/

namespace A051409.P11390321377571457585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A004164 (a (n - 1)).toNat + a (n - 1)

end

end A051409.P11390321377571457585

noncomputable section

/-- A051409: a(n+1) = a(n) + sum of digits of (a(n)^3).

Offset 1, canonical program `A051409.P11390321377571457585`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. -/
def A051409 (n : ℕ) : ℤ :=
  A051409.P11390321377571457585.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. -/
def A051409.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051410.P16283429953950596313

`A004164(a(n-1))+a(n-1)` with `a(0)=6`
-/

namespace A051410.P16283429953950596313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A004164 (a (n - 1)).toNat + a (n - 1)

end

end A051410.P16283429953950596313

noncomputable section

/-- A051410: a(n+1) = a(n) + sum of digits of a(n)^3.

Offset 1, canonical program `A051410.P16283429953950596313`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 208 terms. -/
def A051410 (n : ℕ) : ℤ :=
  A051410.P16283429953950596313.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 208 terms. -/
def A051410.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051411.P15164664904360530703

`A004164(a(n-1))+a(n-1)` with `a(0)=7`
-/

namespace A051411.P15164664904360530703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A004164 (a (n - 1)).toNat + a (n - 1)

end

end A051411.P15164664904360530703

noncomputable section

/-- A051411: a(n+1) = a(n) + sum of digits of a(n)^3.

Offset 1, canonical program `A051411.P15164664904360530703`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. -/
def A051411 (n : ℕ) : ℤ :=
  A051411.P15164664904360530703.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. -/
def A051411.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051412.P8533835990491713621

`A004164(a(n-1))+a(n-1)` with `a(0)=9`
-/

namespace A051412.P8533835990491713621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  A004164 (a (n - 1)).toNat + a (n - 1)

end

end A051412.P8533835990491713621

noncomputable section

/-- A051412: a(n+1) = a(n) + sum of digits of a(n)^3.

Offset 1, canonical program `A051412.P8533835990491713621`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A051412 (n : ℕ) : ℤ :=
  A051412.P8533835990491713621.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A051412.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051433.P4257297967773585722

`A029605(n)/2`
-/

namespace A051433.P4257297967773585722
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029605 n : ℚ) / 2

end

end A051433.P4257297967773585722

noncomputable section

/-- A051433: (Terms in A029605)/2.

Offset 0, canonical program `A051433.P4257297967773585722`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051433 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051433.P4257297967773585722.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051433.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051455.P7397335918574363069

`A029623(n)/2`
-/

namespace A051455.P7397335918574363069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029623 n : ℚ) / 2

end

end A051455.P7397335918574363069

noncomputable section

/-- A051455: (Terms in A029623)/2.

Offset 0, canonical program `A051455.P7397335918574363069`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051455 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051455.P7397335918574363069.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051455.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051467.P14628164805846732801

`A029640(2+n)/2`
-/

namespace A051467.P14628164805846732801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029640 (2 + n) : ℚ) / 2

end

end A051467.P14628164805846732801

noncomputable section

/-- A051467: (Terms in A029640)/2.

Offset 0, canonical program `A051467.P14628164805846732801`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A051467 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051467.P14628164805846732801.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A051467.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051474.P5764131462460255452

`A014450(n+1)/2`
-/

namespace A051474.P5764131462460255452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014450 (n + 1) : ℚ) / 2

end

end A051474.P5764131462460255452

noncomputable section

/-- A051474: (Terms in A014450)/2.

Offset 0, canonical program `A051474.P5764131462460255452`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1752 terms. -/
def A051474 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051474.P5764131462460255452.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1752 terms. -/
def A051474.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051541.P4009717404532660083

`(4*n+5)/gcd(4*n+5, A002944(n+1))`
-/

namespace A051541.P4009717404532660083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * n + 5 : ℚ) / (Int.gcd (4 * n + 5 : ℤ) (A002944 (n + 1)) : ℚ)

end

end A051541.P4009717404532660083

noncomputable section

/-- A051541: Quotients of consecutive values of LCM {1, 5, 9, 13, 17, ..., (4n+1)}.

Offset 1, canonical program `A051541.P4009717404532660083`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 238 terms. -/
def A051541 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051541.P4009717404532660083.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 238 terms. -/
def A051541.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051597.P4383731425265306086

`A014430(n)-A014473(n)`
-/

namespace A051597.P4383731425265306086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014430 n - A014473 n

end

end A051597.P4383731425265306086

noncomputable section

/-- A051597: Rows of triangle formed using Pascal's rule except begin and end n-th row with n+1.

Offset 0, canonical program `A051597.P4383731425265306086`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051597 (n : ℕ) : ℤ :=
  A051597.P4383731425265306086.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A051597.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051803.P17294987635553116970

`eq[1, A051802(A051801(n))]`
-/

namespace A051803.P17294987635553116970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 (A051801 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051803.P17294987635553116970

noncomputable section

/-- A051803: Numbers with nonzero multiplicative digital root 1.

Offset 1, canonical program `A051803.P17294987635553116970`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 275 terms. -/
def A051803 (n : ℕ) : ℤ :=
  (A051803.P17294987635553116970.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 275 terms. -/
def A051803.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051804.P929861666918418574

`eq[2, A051802(n)]`
-/

namespace A051804.P929861666918418574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051804.P929861666918418574

noncomputable section

/-- A051804: Numbers with nonzero multiplicative digital root 2.

Offset 1, canonical program `A051804.P929861666918418574`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2613 terms. -/
def A051804 (n : ℕ) : ℤ :=
  (A051804.P929861666918418574.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2613 terms. -/
def A051804.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051805.P10692238855703908079

`eq[3, A051802(n)]`
-/

namespace A051805.P10692238855703908079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051805.P10692238855703908079

noncomputable section

/-- A051805: Numbers with nonzero multiplicative digital root 3.

Offset 1, canonical program `A051805.P10692238855703908079`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 288 terms. -/
def A051805 (n : ℕ) : ℤ :=
  (A051805.P10692238855703908079.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 288 terms. -/
def A051805.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051806.P3686198131234600742

`eq[4, A051802(n)]`
-/

namespace A051806.P3686198131234600742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051806.P3686198131234600742

noncomputable section

/-- A051806: Numbers with nonzero multiplicative digital root 4.

Offset 1, canonical program `A051806.P3686198131234600742`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 898 terms. -/
def A051806 (n : ℕ) : ℤ :=
  (A051806.P3686198131234600742.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 898 terms. -/
def A051806.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051807.P4293244900954420581

`eq[5, A051802(n)]`
-/

namespace A051807.P4293244900954420581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051807.P4293244900954420581

noncomputable section

/-- A051807: Numbers with nonzero multiplicative digital root 5.

Offset 1, canonical program `A051807.P4293244900954420581`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 488 terms. -/
def A051807 (n : ℕ) : ℤ :=
  (A051807.P4293244900954420581.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 488 terms. -/
def A051807.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051808.P3656897858601393824

`eq[6, A051802(n)]`
-/

namespace A051808.P3656897858601393824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051808.P3656897858601393824

noncomputable section

/-- A051808: Numbers with nonzero multiplicative digital root 6.

Offset 1, canonical program `A051808.P3656897858601393824`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2337 terms. -/
def A051808 (n : ℕ) : ℤ :=
  (A051808.P3656897858601393824.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2337 terms. -/
def A051808.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051809.P8083613344598909675

`eq[7, A051802(n)]`
-/

namespace A051809.P8083613344598909675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051809.P8083613344598909675

noncomputable section

/-- A051809: Numbers with nonzero multiplicative digital root 7.

Offset 1, canonical program `A051809.P8083613344598909675`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 104 terms. -/
def A051809 (n : ℕ) : ℤ :=
  (A051809.P8083613344598909675.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 104 terms. -/
def A051809.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051810.P7616896201699025823

`eq[8, A051802(n)]`
-/

namespace A051810.P7616896201699025823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A051810.P7616896201699025823

noncomputable section

/-- A051810: Numbers with nonzero multiplicative digital root 8.

Offset 1, canonical program `A051810.P7616896201699025823`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2788 terms. -/
def A051810 (n : ℕ) : ℤ :=
  (A051810.P7616896201699025823.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2788 terms. -/
def A051810.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051811.P7186394499949268145

`lt[8, A051802(n)]`
-/

namespace A051811.P7186394499949268145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A051811.P7186394499949268145

noncomputable section

/-- A051811: Numbers with nonzero multiplicative digital root 9.

Offset 1, canonical program `A051811.P7186394499949268145`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A051811 (n : ℕ) : ℤ :=
  (A051811.P7186394499949268145.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A051811.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052005.P16282294393093731712

`runs[A020909(1+n)]`
-/

namespace A052005.P16282294393093731712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020909 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A052005.P16282294393093731712

noncomputable section

/-- A052005: Number of Fibonacci numbers (A000045) with length n in base 2.

Offset 1, canonical program `A052005.P16282294393093731712`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6941 terms. -/
def A052005 (n : ℕ) : ℤ :=
  (A052005.P16282294393093731712.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6941 terms. -/
def A052005.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052702.P6749096985745639656

`Δ[A023431(abs(2-n))]`
-/

namespace A052702.P6749096985745639656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023431 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052702.P6749096985745639656

noncomputable section

/-- A052702: Expansion of (1/2)*(1/x^2 - 1/x)*(1-x-sqrt(1-2*x+x^2-4*x^3)) - x.

Offset 0, canonical program `A052702.P6749096985745639656`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 285 terms. -/
def A052702 (n : ℕ) : ℤ :=
  A052702.P6749096985745639656.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 285 terms. -/
def A052702.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052709.P1366407883328971621

`A025227(n)-a(n-1)` with `a(0)=0`
-/

namespace A052709.P1366407883328971621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A025227 n - a (n - 1)

end

end A052709.P1366407883328971621

noncomputable section

/-- A052709: Expansion of g.f. (1-sqrt(1-4*x-4*x^2))/(2*(1+x)).

Offset 0, canonical program `A052709.P1366407883328971621`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. -/
def A052709 (n : ℕ) : ℤ :=
  A052709.P1366407883328971621.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. -/
def A052709.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052727.P4253546507583998284

`n!*A025227(n)`
-/

namespace A052727.P4253546507583998284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A025227 n

end

end A052727.P4253546507583998284

noncomputable section

/-- A052727: Expansion of e.g.f. 1/2-1/2*(1-4*x-4*x^2)^(1/2).

Offset 0, canonical program `A052727.P4253546507583998284`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025227, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A052727 (n : ℕ) : ℤ :=
  A052727.P4253546507583998284.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025227, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A052727.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A052729.P15970623692899125779

`n!*A052706(n)`
-/

namespace A052729.P15970623692899125779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A052706 n

end

end A052729.P15970623692899125779

noncomputable section

/-- A052729: A simple context-free grammar in a labeled universe: labeled version of A052706.

Offset 0, canonical program `A052729.P15970623692899125779`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052706, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A052729 (n : ℕ) : ℤ :=
  A052729.P15970623692899125779.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052706, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A052729.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A052784.P1848792610995731098

`A052777(abs(1-n))*n`
-/

namespace A052784.P1848792610995731098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052777 |1 - (n : ℤ)|.toNat * (n : ℤ)

end

end A052784.P1848792610995731098

noncomputable section

/-- A052784: Expansion of e.g.f.: x^3*(exp(x)-1)^3.

Offset 0, canonical program `A052784.P1848792610995731098`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 199 terms. -/
def A052784 (n : ℕ) : ℤ :=
  A052784.P1848792610995731098.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 199 terms. -/
def A052784.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052792.P10205593775037269273

`A052776(abs(1-n))*n`
-/

namespace A052792.P10205593775037269273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052776 |1 - (n : ℤ)|.toNat * (n : ℤ)

end

end A052792.P10205593775037269273

noncomputable section

/-- A052792: Expansion of e.g.f.: x^2*(exp(x)-1)^4.

Offset 0, canonical program `A052792.P10205593775037269273`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. -/
def A052792 (n : ℕ) : ℤ :=
  A052792.P10205593775037269273.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. -/
def A052792.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052793.P3570053525797619001

`n*A052769(abs(1-n))`
-/

namespace A052793.P3570053525797619001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A052769 |1 - (n : ℤ)|.toNat

end

end A052793.P3570053525797619001

noncomputable section

/-- A052793: Expansion of e.g.f. x^4*exp(x)^2 - 2*x^4*exp(x) + x^4.

Offset 0, canonical program `A052793.P3570053525797619001`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 304 terms. -/
def A052793 (n : ℕ) : ℤ :=
  A052793.P3570053525797619001.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 304 terms. -/
def A052793.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053210.P11045561161286537736

`2*(a(n-1)+A001223(n))` with `a(0)=2`
-/

namespace A053210.P11045561161286537736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * (a (n - 1) + A001223 n)

end

end A053210.P11045561161286537736

noncomputable section

/-- A053210: Row sums of A051599.

Offset 0, canonical program `A053210.P11045561161286537736`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. -/
def A053210 (n : ℕ) : ℤ :=
  A053210.P11045561161286537736.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. -/
def A053210.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053225.P1720383942302282191

`A053222(A053224(n+1))`
-/

namespace A053225.P1720383942302282191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053222 (A053224 (n + 1)).toNat

end

end A053225.P1720383942302282191

noncomputable section

/-- A053225: First differences of sigma(n) that are positive.

Offset 1, canonical program `A053225.P1720383942302282191`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053224, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053225 (n : ℕ) : ℤ :=
  A053225.P1720383942302282191.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053224, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053225.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A053228.P2496063461288682118

`lt[0, A053223(n+1)]+1`
-/

namespace A053228.P2496063461288682118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053223 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A053228.P2496063461288682118

noncomputable section

/-- A053228: n for which second differences of sigma(n) are positive.

Offset 1, canonical program `A053228.P2496063461288682118`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4851 terms. -/
def A053228 (n : ℕ) : ℤ :=
  (A053228.P2496063461288682118.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4851 terms. -/
def A053228.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053229.P8465332529038904274

`lt[A053223(n+1), 0]+1`
-/

namespace A053229.P8465332529038904274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053223 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A053229.P8465332529038904274

noncomputable section

/-- A053229: Numbers n for which second differences of sigma(n) are negative.

Offset 1, canonical program `A053229.P8465332529038904274`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5147 terms. -/
def A053229 (n : ℕ) : ℤ :=
  (A053229.P8465332529038904274.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5147 terms. -/
def A053229.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053230.P8529302224406390971

`A053224(n+2)-A053224(n+1)`
-/

namespace A053230.P8529302224406390971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053224 (n + 2) - A053224 (n + 1)

end

end A053230.P8529302224406390971

noncomputable section

/-- A053230: First differences between numbers k for which sigma(k) < sigma(k+1).

Offset 1, canonical program `A053230.P8529302224406390971`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053224, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053230 (n : ℕ) : ℤ :=
  A053230.P8529302224406390971.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053224, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053230.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A053241.P8014549990711318361

`eq[2, A053238(1+n)]+1`
-/

namespace A053241.P8014549990711318361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053238 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053241.P8014549990711318361

noncomputable section

/-- A053241: Numbers k such that A053238(k) = 2.

Offset 1, canonical program `A053241.P8014549990711318361`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8492 terms. -/
def A053241 (n : ℕ) : ℤ :=
  (A053241.P8014549990711318361.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8492 terms. -/
def A053241.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053246.P12887110105512609269

`A053222(A028310(n)+1)-1`
-/

namespace A053246.P12887110105512609269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053222 (A028310 n + 1).toNat - 1

end

end A053246.P12887110105512609269

noncomputable section

/-- A053246: First differences of chowla(n).

Offset 1, canonical program `A053246.P12887110105512609269`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053246 (n : ℕ) : ℤ :=
  A053246.P12887110105512609269.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053246.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053336.P2907877663529464855

`10^(n+1)-A035014(n+1)`
-/

namespace A053336.P2907877663529464855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ (n + 1) : ℤ) - A035014 (n + 1)

end

end A053336.P2907877663529464855

noncomputable section

/-- A053336: a(n) contains n digits (either '5' or '6') and is divisible by 2^n.

Offset 1, canonical program `A053336.P2907877663529464855`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A053336 (n : ℕ) : ℤ :=
  A053336.P2907877663529464855.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A053336.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053569.P672169449860306161

`A000203(A007369(n+1))`
-/

namespace A053569.P672169449860306161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A007369 (n + 1)).toNat

end

end A053569.P672169449860306161

noncomputable section

/-- A053569: Sum of divisors of numbers which cannot be sum of divisors of any number.

Offset 1, canonical program `A053569.P672169449860306161`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007369, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053569 (n : ℕ) : ℤ :=
  A053569.P672169449860306161.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007369, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053569.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A053801.P5026300318195477411

`2*A091774(n)-A053800(n)`
-/

namespace A053801.P5026300318195477411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A091774 n - A053800 n

end

end A053801.P5026300318195477411

noncomputable section

/-- A053801: Number of basis partitions of n+36 with Durfee square size 6.

Offset 0, canonical program `A053801.P5026300318195477411`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053801 (n : ℕ) : ℤ :=
  A053801.P5026300318195477411.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053801.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053818.P14105696247088462319

`∑{d}[n+1, A000330(#)*A334657((n+1)/#)]`
-/

namespace A053818.P14105696247088462319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000330 d * A334657 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053818.P14105696247088462319

noncomputable section

/-- A053818: a(n) = Sum_{k=1..n, gcd(n,k) = 1} k^2.

Offset 1, canonical program `A053818.P14105696247088462319`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053818 (n : ℕ) : ℤ :=
  A053818.P14105696247088462319.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053818.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053821.P9529170289535089362

`∑{d}[n+1, A029833(#)]`
-/

namespace A053821.P9529170289535089362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A029833 d

end

end A053821.P9529170289535089362

noncomputable section

/-- A053821: A discrete approximation to log(n): Sum_{ d divides n } A029833(d).

Offset 1, canonical program `A053821.P9529170289535089362`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053821 (n : ℕ) : ℤ :=
  A053821.P9529170289535089362.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053821.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054027.P14691217397559208443

`lt[0, A054024(n+1)]+1`
-/

namespace A054027.P14691217397559208443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054024 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A054027.P14691217397559208443

noncomputable section

/-- A054027: Numbers that do not divide their sum of divisors.

Offset 1, canonical program `A054027.P14691217397559208443`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054027 (n : ℕ) : ℤ :=
  (A054027.P14691217397559208443.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054027.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054057.P652015677288503815

`A054056(1+n)+12`
-/

namespace A054057.P652015677288503815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054056 (1 + n) + 12

end

end A054057.P652015677288503815

noncomputable section

/-- A054057: Numbers of form 41+n^2+n or 41+2*n^2.

Offset 1, canonical program `A054057.P652015677288503815`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054057 (n : ℕ) : ℤ :=
  A054057.P652015677288503815.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054057.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054067.P7097243798565487157

`A019587(n+1)+∑[n]`
-/

namespace A054067.P7097243798565487157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019587 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A054067.P7097243798565487157

noncomputable section

/-- A054067: Position of first appearance of n in A054065.

Offset 1, canonical program `A054067.P7097243798565487157`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054067 (n : ℕ) : ℤ :=
  A054067.P7097243798565487157.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054067.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054084.P17694258563391689400

`A001950(A008619(n))+A027656(n)-A008619(n)`
-/

namespace A054084.P17694258563391689400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A008619 n).toNat + (A027656 n - A008619 n)

end

end A054084.P17694258563391689400

noncomputable section

/-- A054084: Permutation of N: for each k >= 1, let p(k)=least natural number not already an a(i), q(k)=p(k)+k, a(2k-1)=q(k), a(2k)=p(k).

Offset 1, canonical program `A054084.P17694258563391689400`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054084 (n : ℕ) : ℤ :=
  A054084.P17694258563391689400.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054084.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054122.P7130601607095019707

`ceil((n+1)/2*A047891(n+1))`
-/

namespace A054122.P7130601607095019707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / 2 * (A047891 (n + 1) : ℚ)⌉

end

end A054122.P7130601607095019707

noncomputable section

/-- A054122: T(2n,n), array T as in A054120.

Offset 0, canonical program `A054122.P7130601607095019707`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 117 terms. -/
def A054122 (n : ℕ) : ℤ :=
  A054122.P7130601607095019707.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 117 terms. -/
def A054122.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054123.P7607186991573715611

`A052509(n-row(n))`
-/

namespace A054123.P7607186991573715611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052509 (n - SequenceMachineLib.triRow n)

end

end A054123.P7607186991573715611

noncomputable section

/-- A054123: Right Fibonacci row-sum array T(n,k), n >= 0, 0<=k<=n.

Offset 0, canonical program `A054123.P7607186991573715611`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054123 (n : ℕ) : ℤ :=
  A054123.P7607186991573715611.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054123.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054131.P5901265367012074990

`A052509(C(4*n+1, 2)+3*n+1)+A052509(C(4*n+1, 2)+n)`
-/

namespace A054131.P5901265367012074990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052509 (Nat.choose (4 * n + 1) 2 + (3 * n + 1)) + A052509 (Nat.choose (4 * n + 1) 2 + n)

end

end A054131.P5901265367012074990

noncomputable section

/-- A054131: T(2n,n), array T as in A054126.

Offset 0, canonical program `A054131.P5901265367012074990`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052509, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A054131 (n : ℕ) : ℤ :=
  A054131.P5901265367012074990.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052509, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A054131.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A054138.P2542160785684713049

`A035039(n+7)+A011782(n)`
-/

namespace A054138.P2542160785684713049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035039 (n + 7) + A011782 n

end

end A054138.P2542160785684713049

noncomputable section

/-- A054138: T(n,4), array T as in A054134.

Offset 4, canonical program `A054138.P2542160785684713049`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. -/
def A054138 (n : ℕ) : ℤ :=
  A054138.P2542160785684713049.a (n - 4)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. -/
def A054138.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054355.P8371375781684344022

`∑{#}[n, C(n, #)*A000002(#+1)]`
-/

namespace A054355.P8371375781684344022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A000002 (k + 1)

end

end A054355.P8371375781684344022

noncomputable section

/-- A054355: Binomial transform of Kolakoski sequence A000002.

Offset 0, canonical program `A054355.P8371375781684344022`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. -/
def A054355 (n : ℕ) : ℤ :=
  A054355.P8371375781684344022.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. -/
def A054355.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054524.P195545589193709446

`∑{d}[A127093(1+n), A007427(#)]`
-/

namespace A054524.P195545589193709446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127093 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007427 d

end

end A054524.P195545589193709446

noncomputable section

/-- A054524: Triangle T(n,k): T(n,k) = mu(k) if k divides n, T(n,k)=0 otherwise (n >= 1, 1<=k<=n).

Offset 1, canonical program `A054524.P195545589193709446`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054524 (n : ℕ) : ℤ :=
  A054524.P195545589193709446.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054524.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054795.P8527574853343151229

`A054794(n+1)+18`
-/

namespace A054795.P8527574853343151229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054794 (n + 1) + 18

end

end A054795.P8527574853343151229

noncomputable section

/-- A054795: Numbers of form 23+n^2+n or 23+2*n^2.

Offset 1, canonical program `A054795.P8527574853343151229`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054795 (n : ℕ) : ℤ :=
  A054795.P8527574853343151229.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054795.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054843.P5783791251269044681

`A010054(n)+∑{d}[n, #%2]`
-/

namespace A054843.P5783791251269044681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + ((∑ d ∈ Nat.divisors (f1 n), d % 2 : ℕ) : ℤ)

end

end A054843.P5783791251269044681

noncomputable section

/-- A054843: Number of sequences of consecutive nonnegative integers (including sequences of length 1) that sum to n.

Offset 0, canonical program `A054843.P5783791251269044681`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054843 (n : ℕ) : ℤ :=
  A054843.P5783791251269044681.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054843.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054848.P2491255757427976434

`n-A054847(n)`
-/

namespace A054848.P2491255757427976434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A054847 n

end

end A054848.P2491255757427976434

noncomputable section

/-- A054848: n - nearest integer to (nearest integer to n^(2/3))^(3/2).

Offset 0, canonical program `A054848.P2491255757427976434`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054847, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A054848 (n : ℕ) : ℤ :=
  A054848.P2491255757427976434.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054847, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A054848.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A054850.P16333873997554975139

`A057428(n)+A045716(n+1)`
-/

namespace A054850.P16333873997554975139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A045716 (n + 1)

end

end A054850.P16333873997554975139

noncomputable section

/-- A054850: Binary logarithm of n-th primorial, rounded down to an integer.

Offset 1, canonical program `A054850.P16333873997554975139`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054850 (n : ℕ) : ℤ :=
  A054850.P16333873997554975139.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054850.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054973.P11460821789159201527

`∑{d}[n+1, A008683(#)*A074754((n+1)/#)]`
-/

namespace A054973.P11460821789159201527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A074754 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054973.P11460821789159201527

noncomputable section

/-- A054973: Number of numbers whose divisors sum to n.

Offset 1, canonical program `A054973.P11460821789159201527`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054973 (n : ℕ) : ℤ :=
  A054973.P11460821789159201527.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054973.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055025.P1840419419277559172

`∪[A002313(n+1), A087691(n+1)]`
-/

namespace A055025.P1840419419277559172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087691 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055025.P1840419419277559172

noncomputable section

/-- A055025: Norms of Gaussian primes.

Offset 1, canonical program `A055025.P1840419419277559172`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055025 (n : ℕ) : ℤ :=
  (A055025.P1840419419277559172.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055025.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055040.P4027519978801195908

`eq[6, dr(A007913(n+1))]+1`
-/

namespace A055040.P4027519978801195908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A007913 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A055040.P4027519978801195908

noncomputable section

/-- A055040: Numbers of the form 3^(2i+1)*(3*j+2).

Offset 1, canonical program `A055040.P4027519978801195908`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6248 terms. -/
def A055040 (n : ℕ) : ℤ :=
  (A055040.P4027519978801195908.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6248 terms. -/
def A055040.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055050.P173274157798207693

`lt[2, A007913(n+1)%4]+1`
-/

namespace A055050.P173274157798207693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007913 (n + 1)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A055050.P173274157798207693

noncomputable section

/-- A055050: Numbers of the form 4^i*(8*j+3) or 4^i*(8*j+7).

Offset 1, canonical program `A055050.P173274157798207693`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055050 (n : ℕ) : ℤ :=
  (A055050.P173274157798207693.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055050.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055052.P15550031215337894091

`eq[5, and(5, A007913(n+1))]+1`
-/

namespace A055052.P15550031215337894091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 5 (A007913 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A055052.P15550031215337894091

noncomputable section

/-- A055052: Numbers of the form 4^i*(8j+7) or 4^i*(8j+5).

Offset 1, canonical program `A055052.P15550031215337894091`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055052 (n : ℕ) : ℤ :=
  (A055052.P15550031215337894091.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055052.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055208.P10297010048786365053

`∑{digits}[A004736(n+1), #^A002260(n+1)]`
-/

namespace A055208.P10297010048786365053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => (x : ℚ) ^ (A002260 (n + 1) : ℤ)).sum

end

end A055208.P10297010048786365053

noncomputable section

/-- A055208: Table read by ascending antidiagonals: T(n,k) (n >= 1, k >= 1) is the sum of k-th powers of digits of n.

Offset 1, canonical program `A055208.P10297010048786365053`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6432 terms. -/
def A055208 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A055208.P10297010048786365053.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6432 terms. -/
def A055208.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055217.P14417909885086279290

`∑[3^n]-A097861(n+1)`
-/

namespace A055217.P14417909885086279290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A097861 (n + 1)

end

end A055217.P14417909885086279290

noncomputable section

/-- A055217: a(n) = sum of the first n coefficients of (1+x+x^2)^n.

Offset 0, canonical program `A055217.P14417909885086279290`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A055217 (n : ℕ) : ℤ :=
  A055217.P14417909885086279290.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A055217.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055249.P781530578847468700

`A055248(n)+T(n-1,k)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A055249.P781530578847468700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A055248 n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n)

end

end A055249.P781530578847468700

noncomputable section

/-- A055249: Triangle of partial row sums (prs) of triangle A055248 (prs of Pascal's triangle A007318).

Offset 0, canonical program `A055249.P781530578847468700`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055249 (n : ℕ) : ℤ :=
  A055249.P781530578847468700.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055249.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055302.P5463381177564820720

`A131689(A061579(n))*A135278(n)`
-/

namespace A055302.P5463381177564820720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131689 (A061579 n).toNat * A135278 n

end

end A055302.P5463381177564820720

noncomputable section

/-- A055302: Triangle of number of labeled rooted trees with n nodes and k leaves, n >= 1, 1 <= k <= n.

Offset 1, canonical program `A055302.P5463381177564820720`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1725 terms. -/
def A055302 (n : ℕ) : ℤ :=
  A055302.P5463381177564820720.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1725 terms. -/
def A055302.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055321.P773618571713243295

`A055314(C(n+9, 2)+9)`
-/

namespace A055321.P773618571713243295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (Nat.choose (n + 9) 2 + 9)

end

end A055321.P773618571713243295

noncomputable section

/-- A055321: Number of labeled trees with n nodes and 9 leaves.

Offset 10, canonical program `A055321.P773618571713243295`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055314, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055321 (n : ℕ) : ℤ :=
  A055321.P773618571713243295.a (n - 10)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055314, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055321.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A055374.P14899419224268872403

`round(A055372(n)/2*A137688(n))`
-/

namespace A055374.P14899419224268872403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A055372 n : ℚ) / 2 * (A137688 n : ℚ))

end

end A055374.P14899419224268872403

noncomputable section

/-- A055374: Invert transform applied three times to Pascal's triangle A007318.

Offset 0, canonical program `A055374.P14899419224268872403`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6492 terms. -/
def A055374 (n : ℕ) : ℤ :=
  A055374.P14899419224268872403.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6492 terms. -/
def A055374.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055562.P16948608332266635314

`A022441(n)-a(n-1)` with `a(0)=2`
-/

namespace A055562.P16948608332266635314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A022441 n - a (n - 1)

end

end A055562.P16948608332266635314

noncomputable section

/-- A055562: a(n) = least number greater than a(n-1) not the sum of an earlier pair of consecutive terms, a(0) = 2.

Offset 0, canonical program `A055562.P16948608332266635314`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022441, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055562 (n : ℕ) : ℤ :=
  A055562.P16948608332266635314.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022441, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055562.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A055653.P4028281182971921591

`∑{d}[n+1, #*A395496((n+1)/#)]`
-/

namespace A055653.P4028281182971921591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A395496 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A055653.P4028281182971921591

noncomputable section

/-- A055653: Sum of phi(d) [A000010] over all unitary divisors d of n (that is, gcd(d,n/d) = 1).

Offset 1, canonical program `A055653.P4028281182971921591`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055653 (n : ℕ) : ℤ :=
  A055653.P4028281182971921591.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055653.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055783.P3116272067737530295

`p?[A142342(n+1)+7]`
-/

namespace A055783.P3116272067737530295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142342 (n + 1) + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A055783.P3116272067737530295

noncomputable section

/-- A055783: Primes q of form q=10p+7, where p is also prime.

Offset 1, canonical program `A055783.P3116272067737530295`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1620 terms. -/
def A055783 (n : ℕ) : ℤ :=
  A055783.P3116272067737530295.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1620 terms. -/
def A055783.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055834.P8816821777106061828

`ceil(A330793(n)/2)`
-/

namespace A055834.P8816821777106061828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A330793 n : ℚ) / 2⌉

end

end A055834.P8816821777106061828

noncomputable section

/-- A055834: a(n) = T(2n,n), where T is the array in A055830.

Offset 0, canonical program `A055834.P8816821777106061828`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. -/
def A055834 (n : ℕ) : ℤ :=
  A055834.P8816821777106061828.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. -/
def A055834.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055835.P12544012147194711532

`floor(3*A330793(n)/2)`
-/

namespace A055835.P12544012147194711532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A330793 n : ℚ) / 2)⌋

end

end A055835.P12544012147194711532

noncomputable section

/-- A055835: T(2n+1,n), where T is the array in A055830.

Offset 0, canonical program `A055835.P12544012147194711532`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. -/
def A055835 (n : ℕ) : ℤ :=
  A055835.P12544012147194711532.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. -/
def A055835.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055879.P6759021124133317183

`A039658(n)+2-a(n-1)` with `a(0)=1`
-/

namespace A055879.P6759021124133317183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A039658 n + (2 - a (n - 1))

end

end A055879.P6759021124133317183

noncomputable section

/-- A055879: Least nondecreasing sequence with a(1) = 1 and Hankel transform {1,1,1,1,...}.

Offset 1, canonical program `A055879.P6759021124133317183`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 296 terms. -/
def A055879 (n : ℕ) : ℤ :=
  A055879.P6759021124133317183.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 296 terms. -/
def A055879.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056056.P2918247019533722437

`sqrt(A056057(1+n))`
-/

namespace A056056.P2918247019533722437
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056057 (1 + n) : ℝ)

end

end A056056.P2918247019533722437

noncomputable section

/-- A056056: Square root of largest square dividing n-th central binomial coefficient.

Offset 1, canonical program `A056056.P2918247019533722437`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056056 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056056.P2918247019533722437.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056056.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056281.P10680598442068712750

`A056276(n+1)-A056275(n+1)`
-/

namespace A056281.P10680598442068712750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056276 (n + 1) - A056275 (n + 1)

end

end A056281.P10680598442068712750

noncomputable section

/-- A056281: Number of primitive (aperiodic) word structures of length n which contain exactly five different symbols.

Offset 1, canonical program `A056281.P10680598442068712750`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. -/
def A056281 (n : ℕ) : ℤ :=
  A056281.P10680598442068712750.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. -/
def A056281.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056288.P10959423349450089845

`6*A056279(n+1)/(n+1)`
-/

namespace A056288.P10959423349450089845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  6 * ((A056279 (n + 1) : ℚ) / (n + 1 : ℚ))

end

end A056288.P10959423349450089845

noncomputable section

/-- A056288: Number of primitive (period n) n-bead necklaces with exactly three different colored beads.

Offset 1, canonical program `A056288.P10959423349450089845`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. -/
def A056288 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056288.P10959423349450089845.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. -/
def A056288.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056289.P8446985334841541821

`A056269(n+1)/(n+1)`
-/

namespace A056289.P8446985334841541821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056269 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A056289.P8446985334841541821

noncomputable section

/-- A056289: Number of primitive (period n) n-bead necklaces with exactly four different colored beads.

Offset 1, canonical program `A056289.P8446985334841541821`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A056289 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056289.P8446985334841541821.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A056289.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056291.P14578159847861765661

`A056271(n+1)/(n+1)`
-/

namespace A056291.P14578159847861765661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056271 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A056291.P14578159847861765661

noncomputable section

/-- A056291: Number of primitive (period n) n-bead necklaces with exactly six different colored beads.

Offset 1, canonical program `A056291.P14578159847861765661`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. -/
def A056291 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056291.P14578159847861765661.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. -/
def A056291.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056319.P2109455741368262411

`∑{d}[n+1, A008683(#)*A056310((n+1)/#)]`
-/

namespace A056319.P2109455741368262411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A056310 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A056319.P2109455741368262411

noncomputable section

/-- A056319: Number of primitive (aperiodic) reversible strings with n beads using exactly three different colors.

Offset 1, canonical program `A056319.P2109455741368262411`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A056319 (n : ℕ) : ℤ :=
  A056319.P2109455741368262411.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A056319.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056320.P10734550537264793216

`∑{d}[n+1, A008683(#)*A056311((n+1)/#)]`
-/

namespace A056320.P10734550537264793216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A056311 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A056320.P10734550537264793216

noncomputable section

/-- A056320: Number of primitive (aperiodic) reversible strings with n beads using exactly four different colors.

Offset 1, canonical program `A056320.P10734550537264793216`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A056320 (n : ℕ) : ℤ :=
  A056320.P10734550537264793216.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A056320.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056322.P10987569585989631847

`∑{d}[n+1, A056313(#)*A069158((n+1)/#)]`
-/

namespace A056322.P10987569585989631847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A056313 d * A069158 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A056322.P10987569585989631847

noncomputable section

/-- A056322: Number of primitive (aperiodic) reversible strings with n beads using exactly six different colors.

Offset 1, canonical program `A056322.P10987569585989631847`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. -/
def A056322 (n : ℕ) : ℤ :=
  A056322.P10987569585989631847.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. -/
def A056322.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056333.P3348555914057923111

`A056332(n+1)+∑{d}[n+1, A008683(#)*A056328((n+1)/#)]`
-/

namespace A056333.P3348555914057923111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056332 (n + 1) + ∑ d ∈ Nat.divisors (f1 n), A008683 d * A056328 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A056333.P3348555914057923111

noncomputable section

/-- A056333: Number of primitive (aperiodic) reversible string structures with n beads using a maximum of four different colors.

Offset 1, canonical program `A056333.P3348555914057923111`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A056333 (n : ℕ) : ℤ :=
  A056333.P3348555914057923111.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A056333.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056337.P9761899805015618625

`A056332(n+1)-A056331(n+1)`
-/

namespace A056337.P9761899805015618625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056332 (n + 1) - A056331 (n + 1)

end

end A056337.P9761899805015618625

noncomputable section

/-- A056337: Number of primitive (aperiodic) reversible string structures with n beads using exactly three different colors.

Offset 1, canonical program `A056337.P9761899805015618625`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056332, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A056337 (n : ℕ) : ℤ :=
  A056337.P9761899805015618625.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056332, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A056337.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A056467.P13871316549960842707

`∑{d}[n+1, A008683(#)*A056457((n+1)/#)]`
-/

namespace A056467.P13871316549960842707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A056457 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A056467.P13871316549960842707

noncomputable section

/-- A056467: Number of primitive (aperiodic) palindromes using exactly six different symbols.

Offset 1, canonical program `A056467.P13871316549960842707`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056457, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A056467 (n : ℕ) : ℤ :=
  A056467.P13871316549960842707.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056457, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A056467.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A056481.P6036497099892352670

`A056463(A028310(n))/2`
-/

namespace A056481.P6036497099892352670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056463 (A028310 n).toNat : ℚ) / 2

end

end A056481.P6036497099892352670

noncomputable section

/-- A056481: Number of primitive (aperiodic) palindromic structures using exactly two different symbols.

Offset 0, canonical program `A056481.P6036497099892352670`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 665 terms. -/
def A056481 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056481.P6036497099892352670.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 665 terms. -/
def A056481.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056482.P13043741181585035783

`A056464(n+1)/6`
-/

namespace A056482.P13043741181585035783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056464 (n + 1) : ℚ) / 6

end

end A056482.P13043741181585035783

noncomputable section

/-- A056482: Number of primitive (aperiodic) palindromic structures using exactly three different symbols.

Offset 1, canonical program `A056482.P13043741181585035783`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 418 terms. -/
def A056482 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056482.P13043741181585035783.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 418 terms. -/
def A056482.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056492.P10265027870798911962

`(A056457(n+1)+A056457(n+2))/2`
-/

namespace A056492.P10265027870798911962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056457 (n + 1) + A056457 (n + 2) : ℚ) / 2

end

end A056492.P10265027870798911962

noncomputable section

/-- A056492: Number of periodic palindromes using exactly six different symbols.

Offset 1, canonical program `A056492.P10265027870798911962`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 255 terms. -/
def A056492 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056492.P10265027870798911962.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 255 terms. -/
def A056492.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056498.P3414851819367484969

`A056493(1+n)-A000038(n)`
-/

namespace A056498.P3414851819367484969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056493 (1 + n) - A000038 n

end

end A056498.P3414851819367484969

noncomputable section

/-- A056498: Number of primitive (period n) periodic palindromes using exactly two different symbols.

Offset 1, canonical program `A056498.P3414851819367484969`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 663 terms. -/
def A056498 (n : ℕ) : ℤ :=
  A056498.P3414851819367484969.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 663 terms. -/
def A056498.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056556.P11335361665985267770

`∑[A023533(n)]-1`
-/

namespace A056556.P11335361665985267770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023533 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A056556.P11335361665985267770

noncomputable section

/-- A056556: First tetrahedral coordinate; repeat m (m+1)*(m+2)/2 times.

Offset 0, canonical program `A056556.P11335361665985267770`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056556 (n : ℕ) : ℤ :=
  A056556.P11335361665985267770.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056556.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056562.P16284294879331375478

`A101264(n+1)+A101264(A006370(n))`
-/

namespace A056562.P16284294879331375478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (n + 1) + A101264 (A006370 n).toNat

end

end A056562.P16284294879331375478

noncomputable section

/-- A056562: Number of primes which are the difference between two triangular numbers, where the smaller is the n-th triangular number.

Offset 0, canonical program `A056562.P16284294879331375478`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056562 (n : ℕ) : ℤ :=
  A056562.P16284294879331375478.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056562.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056563.P15214927666009346148

`char[A006254(n+1)]+char[A065091(n+1)]`
-/

namespace A056563.P15214927666009346148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A056563.P15214927666009346148

noncomputable section

/-- A056563: Number of primes which are the difference between two triangular numbers, where the larger is the n-th triangular number.

Offset 0, canonical program `A056563.P15214927666009346148`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056563 (n : ℕ) : ℤ :=
  (A056563.P15214927666009346148.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056563.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056835.P10679261030270007209

`lcm(a(n-1), A024619(n))` with `a(0)=1`
-/

namespace A056835.P10679261030270007209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A024619 n)

end

end A056835.P10679261030270007209

noncomputable section

/-- A056835: a(n) = lcm(s(1),...,s(n)) where {s(n)} = A024619 and a(0) = 1.

Offset 0, canonical program `A056835.P10679261030270007209`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 356 terms. -/
def A056835 (n : ℕ) : ℤ :=
  (A056835.P10679261030270007209.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 356 terms. -/
def A056835.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057056.P3364605959562525484

`A057057(n+3)+1-A057055(n+3)`
-/

namespace A057056.P3364605959562525484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057057 (n + 3) + (1 - A057055 (n + 3))

end

end A057056.P3364605959562525484

noncomputable section

/-- A057056: Let R(i,j) be the rectangle with antidiagonals 1; 2,3; 4,5,6; ...; each k is an R(i(k),j(k)) and a(n) = j(C(n,3)).

Offset 3, canonical program `A057056.P3364605959562525484`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057056 (n : ℕ) : ℤ :=
  A057056.P3364605959562525484.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057056.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057536.P3712307123288283069

`∑{digits}[2*n, A008624(#+1)]`
-/

namespace A057536.P3712307123288283069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A008624 (x + 1)).sum

end

end A057536.P3712307123288283069

noncomputable section

/-- A057536: Minimal number of coins needed to pay n Euro-cents using the Euro currency.

Offset 0, canonical program `A057536.P3712307123288283069`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057536 (n : ℕ) : ℤ :=
  A057536.P3712307123288283069.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057536.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057541.P12411612141850877214

`∩[A056020(n+1), A057540(n+1)]`
-/

namespace A057541.P12411612141850877214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A057541.P12411612141850877214

noncomputable section

/-- A057541: Birthday set of order 9: i.e., numbers congruent to +- 1 modulo 2, 3, 4, 5, 6, 7, 8 and 9.

Offset 1, canonical program `A057541.P12411612141850877214`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. -/
def A057541 (n : ℕ) : ℤ :=
  (A057541.P12411612141850877214.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. -/
def A057541.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057555.P16292502493182197962

`A057554(1+n)+1`
-/

namespace A057555.P16292502493182197962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057554 (1 + n) + 1

end

end A057555.P16292502493182197962

noncomputable section

/-- A057555: Lexicographic ordering of N x N, where N = {1,2,3...}.

Offset 1, canonical program `A057555.P16292502493182197962`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057555 (n : ℕ) : ℤ :=
  A057555.P16292502493182197962.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057555.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057930.P16046467597682874684

`A057929(1+n)+A057929(n)`
-/

namespace A057930.P16046467597682874684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057929 (1 + n) + A057929 n

end

end A057930.P16046467597682874684

noncomputable section

/-- A057930: Sequence b(n) mentioned in A057929.

Offset 1, canonical program `A057930.P16046467597682874684`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A057930 (n : ℕ) : ℤ :=
  A057930.P16046467597682874684.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A057930.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058032.P11153405242111799727

`fp[A045716(n+1)]`
-/

namespace A058032.P11153405242111799727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045716 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A058032.P11153405242111799727

noncomputable section

/-- A058032: Largest m such that 2^n / primorial(m) >= 1.

Offset 0, canonical program `A058032.P11153405242111799727`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A058032 (n : ℕ) : ℤ :=
  (A058032.P11153405242111799727.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A058032.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058186.P13779469765456657561

`A007091(A058185(n+1))`
-/

namespace A058186.P13779469765456657561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 (A058185 (n + 1)).toNat

end

end A058186.P13779469765456657561

noncomputable section

/-- A058186: Numbers (written in base 5) which appear the same when written in base 5 and base 10/2.

Offset 1, canonical program `A058186.P13779469765456657561`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, A058185, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A058186 (n : ℕ) : ℤ :=
  A058186.P13779469765456657561.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, A058185, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A058186.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A058188.P9072146060356888764

`A000720(A000040(n+1)+A000006(n+1))-(n+1)`
-/

namespace A058188.P9072146060356888764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A000040 (n + 1) + A000006 (n + 1)).toNat - (n + 1 : ℤ)

end

end A058188.P9072146060356888764

noncomputable section

/-- A058188: Number of primes between prime(n) and prime(n) + sqrt(prime(n)), where prime(n) is the n-th prime.

Offset 1, canonical program `A058188.P9072146060356888764`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9563 terms. -/
def A058188 (n : ℕ) : ℤ :=
  A058188.P9072146060356888764.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9563 terms. -/
def A058188.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058254.P3014103695995548683

`lcm(a(n-1), A006093(n))` with `a(0)=1`
-/

namespace A058254.P3014103695995548683
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A006093 n)

end

end A058254.P3014103695995548683

noncomputable section

/-- A058254: a(n) = lcm{prime(i)-1, i=1..n}.

Offset 0, canonical program `A058254.P3014103695995548683`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A058254 (n : ℕ) : ℤ :=
  (A058254.P3014103695995548683.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A058254.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058369.P43549229018123999

`eq[A004159(n), A007953(n)]`
-/

namespace A058369.P43549229018123999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A058369.P43549229018123999

noncomputable section

/-- A058369: Numbers k such that k and k^2 have same digit sum.

Offset 1, canonical program `A058369.P43549229018123999`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 244 terms. -/
def A058369 (n : ℕ) : ℤ :=
  (A058369.P43549229018123999.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 244 terms. -/
def A058369.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058397.P876850625683205160

`∑{#}[n, A026820(C(n+1, 2)+#+1)]`
-/

namespace A058397.P876850625683205160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A026820 (Nat.choose (n + 1) 2 + (k + 1))

end

end A058397.P876850625683205160

noncomputable section

/-- A058397: Row sums of partition triangle A026820.

Offset 1, canonical program `A058397.P876850625683205160`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A026820, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A058397 (n : ℕ) : ℤ :=
  A058397.P876850625683205160.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A026820, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A058397.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A058400.P7562273213706600953

`A026820(∑[char[∑[n]]]²-n)`
-/

namespace A058400.P7562273213706600953
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026820 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A058400.P7562273213706600953

noncomputable section

/-- A058400: Triangle of partial row sums of partition triangle A058398.

Offset 1, canonical program `A058400.P7562273213706600953`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A058400 (n : ℕ) : ℤ :=
  A058400.P7562273213706600953.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A058400.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058541.P10676030891438900090

`A033885(a(n-1))` with `a(0)=1`
-/

namespace A058541.P10676030891438900090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A033885 (a (n - 1)).toNat

end

end A058541.P10676030891438900090

noncomputable section

/-- A058541: Trajectory of 1 under map that sends x to 3x - sigma(x).

Offset 0, canonical program `A058541.P10676030891438900090`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A058541 (n : ℕ) : ℤ :=
  A058541.P10676030891438900090.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A058541.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059012.P2131754101373158283

`xor(1, A059011(1+n))`
-/

namespace A059012.P2131754101373158283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A059011 (1 + n))

end

end A059012.P2131754101373158283

noncomputable section

/-- A059012: Numbers that have an even number of 0's and 1's in their binary expansion.

Offset 1, canonical program `A059012.P2131754101373158283`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059012 (n : ℕ) : ℤ :=
  A059012.P2131754101373158283.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059012.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059014.P4528114423909590722

`xor(1, A059013(1+n))`
-/

namespace A059014.P4528114423909590722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A059013 (1 + n))

end

end A059014.P4528114423909590722

noncomputable section

/-- A059014: Numbers that have an even number of 0's and an odd number of 1's in binary expansion.

Offset 1, canonical program `A059014.P4528114423909590722`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059014 (n : ℕ) : ℤ :=
  A059014.P4528114423909590722.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059014.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059131.P15079196428124471253

`A059129(A002264(n))+(n%3)%2`
-/

namespace A059131.P15079196428124471253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059129 (A002264 n).toNat + ((n % 3 % 2 : ℕ) : ℤ)

end

end A059131.P15079196428124471253

noncomputable section

/-- A059131: A hierarchical sequence (W3{2,2}* - see A059126).

Offset 0, canonical program `A059131.P15079196428124471253`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059131 (n : ℕ) : ℤ :=
  A059131.P15079196428124471253.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059131.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059278.P6251914347001839645

`∑{#}[n, C(n, #)*A128750(#)]`
-/

namespace A059278.P6251914347001839645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A128750 k

end

end A059278.P6251914347001839645

noncomputable section

/-- A059278: G.f. is G(x*(1-x)/(1-2*x)) where G(x) is g.f. for Catalan numbers A000108.

Offset 0, canonical program `A059278.P6251914347001839645`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. -/
def A059278 (n : ℕ) : ℤ :=
  A059278.P6251914347001839645.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. -/
def A059278.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059279.P8072392269663271667

`∑{#}[n, C(n, #)*A105864(#)]`
-/

namespace A059279.P8072392269663271667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A105864 k

end

end A059279.P8072392269663271667

noncomputable section

/-- A059279: G.f. is ((1-x)/(1-2*x)) * G(x*(1-x)/(1-2*x)) where G(x) is g.f. for Catalan numbers A000108.

Offset 0, canonical program `A059279.P8072392269663271667`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. -/
def A059279 (n : ℕ) : ℤ :=
  A059279.P8072392269663271667.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. -/
def A059279.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059324.P9355351555036225255

`eq[0, A075743(2*n+1)]`
-/

namespace A059324.P9355351555036225255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075743 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A059324.P9355351555036225255

noncomputable section

/-- A059324: Numbers n such that 6n + 5 is composite.

Offset 1, canonical program `A059324.P9355351555036225255`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059324 (n : ℕ) : ℤ :=
  (A059324.P9355351555036225255.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059324.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059325.P13883216233904633735

`A024898(1+n)-1`
-/

namespace A059325.P13883216233904633735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024898 (1 + n) - 1

end

end A059325.P13883216233904633735

noncomputable section

/-- A059325: Numbers n such that 6n + 5 is prime.

Offset 1, canonical program `A059325.P13883216233904633735`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059325 (n : ℕ) : ℤ :=
  A059325.P13883216233904633735.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059325.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059348.P17500318434418441565

`A208355(n+1)+A208355(n)`
-/

namespace A059348.P17500318434418441565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 (n + 1) + A208355 n

end

end A059348.P17500318434418441565

noncomputable section

/-- A059348: Third diagonal of array in A059347.

Offset 2, canonical program `A059348.P17500318434418441565`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. -/
def A059348 (n : ℕ) : ℤ :=
  A059348.P17500318434418441565.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. -/
def A059348.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059390.P13164336586418841727

`comp[A131411(1+n)]+1`
-/

namespace A059390.P13164336586418841727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131411 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A059390.P13164336586418841727

noncomputable section

/-- A059390: Numbers that are not the sum of two nonzero Fibonacci numbers.

Offset 1, canonical program `A059390.P13164336586418841727`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059390 (n : ℕ) : ℤ :=
  (A059390.P13164336586418841727.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059390.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059413.P1689537449278519884

`A038199(n+1)+2*a(n-1)` with `a(0)=2`
-/

namespace A059413.P1689537449278519884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A038199 (n + 1) + 2 * a (n - 1)

end

end A059413.P1689537449278519884

noncomputable section

/-- A059413: Number of distinct languages accepted by unary DFA's with n states.

Offset 1, canonical program `A059413.P1689537449278519884`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 323 terms. -/
def A059413 (n : ℕ) : ℤ :=
  A059413.P1689537449278519884.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 323 terms. -/
def A059413.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059581.P17730618558655217201

`A059571(n+1)-abs(A002321(n+1))`
-/

namespace A059581.P17730618558655217201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059571 (n + 1) - |A002321 (n + 1)|

end

end A059581.P17730618558655217201

noncomputable section

/-- A059581: From Von Sterneck's conjecture: floor(sqrt(n)) - 2*|Mertens's function A002321(n)|.

Offset 1, canonical program `A059581.P17730618558655217201`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059581 (n : ℕ) : ℤ :=
  A059581.P17730618558655217201.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059581.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059607.P3847494882020721496

`T(A004736(n+1)-1, col(n+1)-2)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A059607.P3847494882020721496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (A004736 (n + 1) - 1) ((SequenceMachineLib.triCol (n + 1) : ℤ) - 2) + SequenceMachineLib.triUpLeft a n

end

end A059607.P3847494882020721496

noncomputable section

/-- A059607: As an upper right triangle, number of distinct partitions of n where the highest part is k (0<=k<=n).

Offset 0, canonical program `A059607.P3847494882020721496`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059607 (n : ℕ) : ℤ :=
  (A059607.P3847494882020721496.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059607.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059616.P15840929490615819020

`A051712(A028310(n))*A106609(n)`
-/

namespace A059616.P15840929490615819020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051712 (A028310 n).toNat * A106609 n

end

end A059616.P15840929490615819020

noncomputable section

/-- A059616: Numerator of n*(n-1)/(8*(2*n+1)).

Offset 0, canonical program `A059616.P15840929490615819020`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059616 (n : ℕ) : ℤ :=
  A059616.P15840929490615819020.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059616.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059708.P17038311625249914196

`eq[0, A374097(n)]`
-/

namespace A059708.P17038311625249914196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374097 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A059708.P17038311625249914196

noncomputable section

/-- A059708: Numbers k such that all digits have same parity.

Offset 1, canonical program `A059708.P17038311625249914196`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1405 terms. -/
def A059708 (n : ℕ) : ℤ :=
  (A059708.P17038311625249914196.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1405 terms. -/
def A059708.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059714.P16536608506160703509

`(A049027(n+1)+A000108(n+1))/2`
-/

namespace A059714.P16536608506160703509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049027 (n + 1) + A000108 (n + 1) : ℚ) / 2

end

end A059714.P16536608506160703509

noncomputable section

/-- A059714: Number of stacked directed animals on the triangular lattice.

Offset 1, canonical program `A059714.P16536608506160703509`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 154 terms. -/
def A059714 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A059714.P16536608506160703509.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 154 terms. -/
def A059714.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059738.P9436271163013709727

`∑{#}[n, C(n, #)*A054341(#)]`
-/

namespace A059738.P9436271163013709727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A054341 k

end

end A059738.P9436271163013709727

noncomputable section

/-- A059738: Binomial transform of A054341 and inverse binomial transform of A049027.

Offset 0, canonical program `A059738.P9436271163013709727`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 185 terms. -/
def A059738 (n : ℕ) : ℤ :=
  A059738.P9436271163013709727.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 185 terms. -/
def A059738.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059779.P4415360293391952996

`A058071(n)-A152163(A002024(n+1))`
-/

namespace A059779.P4415360293391952996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058071 n - A152163 (A002024 (n + 1)).toNat

end

end A059779.P4415360293391952996

noncomputable section

/-- A059779: A Lucas triangle: T(m,n), m >= n >= 0.

Offset 0, canonical program `A059779.P4415360293391952996`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059779 (n : ℕ) : ℤ :=
  A059779.P4415360293391952996.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059779.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059781.P16241250364091621738

`val(A027907(n), 2)`
-/

namespace A059781.P16241250364091621738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A027907 n).toNat 2

end

end A059781.P16241250364091621738

noncomputable section

/-- A059781: Triangle T(n,k) giving exponent of power of 2 dividing entry (n,k) of trinomial triangle A027907.

Offset 0, canonical program `A059781.P16241250364091621738`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059781 (n : ℕ) : ℤ :=
  (A059781.P16241250364091621738.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059781.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059782.P5280093142888860747

`val(A027907(n), 3)`
-/

namespace A059782.P5280093142888860747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A027907 n).toNat 3

end

end A059782.P5280093142888860747

noncomputable section

/-- A059782: Triangle T(n,k) giving exponent of power of 3 dividing entry (n,k) of trinomial triangle A027907.

Offset 0, canonical program `A059782.P5280093142888860747`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059782 (n : ℕ) : ℤ :=
  (A059782.P5280093142888860747.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059782.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059990.P6446702954583269723

`∑[2^n]/A060901(2*(n+1))`
-/

namespace A059990.P6446702954583269723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A060901 (2 * (n + 1)) : ℚ)

end

end A059990.P6446702954583269723

noncomputable section

/-- A059990: Number of points of period n under the dual of the map x->2x on Z[1/6].

Offset 1, canonical program `A059990.P6446702954583269723`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A059990 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A059990.P6446702954583269723.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A059990.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060037.P5636579364470323384

`A007606(n+1)²%A027434(n+1)`
-/

namespace A060037.P5636579364470323384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007606 (n + 1) ^ 2) (A027434 (n + 1))

end

end A060037.P5636579364470323384

noncomputable section

/-- A060037: Triangular array T read by rows: T(n,k)=k^2 mod n, for k=1,2,...,[n/2], n=2,3,...

Offset 2, canonical program `A060037.P5636579364470323384`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060037 (n : ℕ) : ℤ :=
  A060037.P5636579364470323384.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060037.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060062.P17787661804392423395

`∑[(1+n)²*A060061(n+1)]`
-/

namespace A060062.P17787661804392423395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) * A060061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060062.P17787661804392423395

noncomputable section

/-- A060062: Fifth column of triangle A060058.

Offset 0, canonical program `A060062.P17787661804392423395`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A060062 (n : ℕ) : ℤ :=
  A060062.P17787661804392423395.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A060062.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060097.P1955645356064434113

`gcd(A137688(n), A159335(A014132(n+1)-1))`
-/

namespace A060097.P1955645356064434113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A137688 n) (A159335 (A014132 (n + 1) - 1).toNat)

end

end A060097.P1955645356064434113

noncomputable section

/-- A060097: Denominator of coefficients of Euler polynomials (rising powers).

Offset 0, canonical program `A060097.P1955645356064434113`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. -/
def A060097 (n : ℕ) : ℤ :=
  (A060097.P1955645356064434113.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. -/
def A060097.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060155.P3988702080630872113

`floor(A051129(n+1)/A004736(n+1))`
-/

namespace A060155.P3988702080630872113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051129 (n + 1) : ℚ) / (A004736 (n + 1) : ℚ)⌋

end

end A060155.P3988702080630872113

noncomputable section

/-- A060155: Table T(n,k) by antidiagonals of floor(n^k/k) [n,k >= 1].

Offset 1, canonical program `A060155.P3988702080630872113`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4579 terms. -/
def A060155 (n : ℕ) : ℤ :=
  A060155.P3988702080630872113.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4579 terms. -/
def A060155.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060191.P13050475962778099044

`∪[A031337(n+1), A031385(n+1)]`
-/

namespace A060191.P13050475962778099044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031337 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060191.P13050475962778099044

noncomputable section

/-- A060191: Union_i p(4i), p(4i+1), where p(k) = k-th prime.

Offset 0, canonical program `A060191.P13050475962778099044`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060191 (n : ℕ) : ℤ :=
  (A060191.P13050475962778099044.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060191.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060199.P5370723851310340854

`Δ[A038098(floor(sqrt(n²+1)))]`
-/

namespace A060199.P5370723851310340854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038098 (Nat.sqrt (n ^ 2 + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060199.P5370723851310340854

noncomputable section

/-- A060199: Number of primes between n^3 and (n+1)^3.

Offset 0, canonical program `A060199.P5370723851310340854`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 529 terms. -/
def A060199 (n : ℕ) : ℤ :=
  A060199.P5370723851310340854.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 529 terms. -/
def A060199.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060267.P5001969045511402061

`A001223(A099801(1+n))`
-/

namespace A060267.P5001969045511402061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (A099801 (1 + n)).toNat

end

end A060267.P5001969045511402061

noncomputable section

/-- A060267: Difference between 2 closest primes surrounding 2n.

Offset 2, canonical program `A060267.P5001969045511402061`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060267 (n : ℕ) : ℤ :=
  A060267.P5001969045511402061.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060267.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060278.P8570760570603780656

`∑{d}[n+1, (#%(n+1))%A023890(#)]`
-/

namespace A060278.P8570760570603780656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod ((d % (n + 1) : ℕ) : ℤ) (A023890 d)

end

end A060278.P8570760570603780656

noncomputable section

/-- A060278: Sum of composite divisors of n less than n.

Offset 1, canonical program `A060278.P8570760570603780656`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060278 (n : ℕ) : ℤ :=
  A060278.P8570760570603780656.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060278.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060586.P12534353226957296192

`A060585(A060583(n))`
-/

namespace A060586.P12534353226957296192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060585 (A060583 n).toNat

end

end A060586.P12534353226957296192

noncomputable section

/-- A060586: Minimum number of moves required to reach position n starting from 0 in Tower of Hanoi (with three pegs: 0,1,2), where with position n written in base 3, xyz means smallest disk is on peg z, second smallest is on peg y, third smallest on peg x, etc. and leading zeros indicate largest disks are all on peg 0.

Offset 0, canonical program `A060586.P12534353226957296192`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060583, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060586 (n : ℕ) : ℤ :=
  A060586.P12534353226957296192.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060583, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060586.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A060587.P10661093906666922830

`fo[A060583(n)]`
-/

namespace A060587.P10661093906666922830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060583 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A060587.P10661093906666922830

noncomputable section

/-- A060587: A ternary code: inverse of A060583.

Offset 0, canonical program `A060587.P10661093906666922830`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6561 terms. -/
def A060587 (n : ℕ) : ℤ :=
  (A060587.P10661093906666922830.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6561 terms. -/
def A060587.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060634.P1496846286509724012

`∪[A006005(n+1), A020695(n)]`
-/

namespace A060634.P1496846286509724012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060634.P1496846286509724012

noncomputable section

/-- A060634: Union of Fibonacci numbers and prime numbers.

Offset 1, canonical program `A060634.P1496846286509724012`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060634 (n : ℕ) : ℤ :=
  (A060634.P1496846286509724012.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060634.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060658.P10391522768157546059

`∩[2*n, A007369(n+1)]`
-/

namespace A060658.P10391522768157546059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060658.P10391522768157546059

noncomputable section

/-- A060658: Even numbers n such that sigma(x) = n has no solution.

Offset 1, canonical program `A060658.P10391522768157546059`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3522 terms. -/
def A060658 (n : ℕ) : ℤ :=
  (A060658.P10391522768157546059.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3522 terms. -/
def A060658.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060756.P11510902172715851838

`fo[A060715(n+1)]+1`
-/

namespace A060756.P11510902172715851838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060715 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A060756.P11510902172715851838

noncomputable section

/-- A060756: a(n) is the smallest number for which exactly n primes are bounded between a(n) and 2a(n) exclusively.

Offset 0, canonical program `A060756.P11510902172715851838`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1943 terms. -/
def A060756 (n : ℕ) : ℤ :=
  (A060756.P11510902172715851838.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1943 terms. -/
def A060756.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060854.P4186796300289775074

`A177939(n+1)/A009963(n)`
-/

namespace A060854.P4186796300289775074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A177939 (n + 1) : ℚ) / (A009963 n : ℚ)

end

end A060854.P4186796300289775074

noncomputable section

/-- A060854: Array T(m,n) read by antidiagonals: T(m,n) (m >= 1, n >= 1) = number of ways to arrange the numbers 1,2,...,m*n in an m X n matrix so that each row and each column is increasing.

Offset 1, canonical program `A060854.P4186796300289775074`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. -/
def A060854 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A060854.P4186796300289775074.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. -/
def A060854.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060954.P1185278210260250434

`A006530(10*n+11)`
-/

namespace A060954.P1185278210260250434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (10 * n + 11)

end

end A060954.P1185278210260250434

noncomputable section

/-- A060954: Largest prime factor of 10*n + 1.

Offset 1, canonical program `A060954.P1185278210260250434`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A060954 (n : ℕ) : ℤ :=
  A060954.P1185278210260250434.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A060954.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060979.P5913686302778209989

`11*eq[A000007(n), A142150(A245627(n))]`
-/

namespace A060979.P5913686302778209989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A245627 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 * SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060979.P5913686302778209989

noncomputable section

/-- A060979: |First digit - second digit + third digit - fourth digit ...| = 11.

Offset 1, canonical program `A060979.P5913686302778209989`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4374 terms. -/
def A060979 (n : ℕ) : ℤ :=
  (A060979.P5913686302778209989.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4374 terms. -/
def A060979.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061009.P3866037910941706690

`A061008(n+1)-2`
-/

namespace A061009.P3866037910941706690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061008 (n + 1) - 2

end

end A061009.P3866037910941706690

noncomputable section

/-- A061009: a(n) = -2 + Sum_{j=1..n} (-(n-1)!) mod n.

Offset 1, canonical program `A061009.P3866037910941706690`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A061008, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061009 (n : ℕ) : ℤ :=
  A061009.P3866037910941706690.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A061008, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061009.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A061217.P7488373959668691550

`∑[A055641(1+n)]`
-/

namespace A061217.P7488373959668691550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061217.P7488373959668691550

noncomputable section

/-- A061217: Number of zeros in the concatenation n(n-1)(n-2)(n-3)...321.

Offset 1, canonical program `A061217.P7488373959668691550`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061217 (n : ℕ) : ℤ :=
  A061217.P7488373959668691550.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061217.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061376.P1276602125877968792

`A105221(n+1)+A105221(A028310(A105221(n+1)))`
-/

namespace A061376.P1276602125877968792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105221 (n + 1) + A105221 (A028310 (A105221 (n + 1)).toNat).toNat

end

end A061376.P1276602125877968792

noncomputable section

/-- A061376: a(n) = f(n) + f(f(n)) where f(n) = 0 if n <= 1 or a prime, otherwise f(n) = sum of distinct primes dividing n.

Offset 1, canonical program `A061376.P1276602125877968792`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061376 (n : ℕ) : ℤ :=
  A061376.P1276602125877968792.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061376.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061439.P14979859112829597070

`A018005(2+n)-1`
-/

namespace A061439.P14979859112829597070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (2 + n) - 1

end

end A061439.P14979859112829597070

noncomputable section

/-- A061439: Largest number whose cube has n digits.

Offset 1, canonical program `A061439.P14979859112829597070`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 300 terms. -/
def A061439 (n : ℕ) : ℤ :=
  A061439.P14979859112829597070.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 300 terms. -/
def A061439.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061471.P7279720619341012991

`eq[0, A000038(n)+n%10-a(floor(n/10))]` with `a(0)=2`
-/

namespace A061471.P7279720619341012991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A000038 n + ((n % 10 : ℕ) : ℤ) - f2 ⌊(n : ℚ) / 10⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061471.P7279720619341012991

noncomputable section

/-- A061471: First (leftmost) digit - second digit + third digit - fourth digit .... = 2.

Offset 1, canonical program `A061471.P7279720619341012991`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 667 terms. -/
def A061471 (n : ℕ) : ℤ :=
  (A061471.P7279720619341012991.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 667 terms. -/
def A061471.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061473.P12784798883308001340

`eq[0, A000038(n)+n%10-a(floor(n/10))]` with `a(0)=4`
-/

namespace A061473.P12784798883308001340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A000038 n + ((n % 10 : ℕ) : ℤ) - f2 ⌊(n : ℚ) / 10⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061473.P12784798883308001340

noncomputable section

/-- A061473: First (leftmost) digit - second digit + third digit - fourth digit .... = 4.

Offset 1, canonical program `A061473.P12784798883308001340`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 595 terms. -/
def A061473 (n : ℕ) : ℤ :=
  (A061473.P12784798883308001340.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 595 terms. -/
def A061473.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061474.P6394223303749271842

`eq[0, A000038(n)+n%10-a(floor(n/10))]` with `a(0)=5`
-/

namespace A061474.P6394223303749271842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f2 =>
  A000038 n + ((n % 10 : ℕ) : ℤ) - f2 ⌊(n : ℚ) / 10⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061474.P6394223303749271842

noncomputable section

/-- A061474: First (leftmost) digit - second digit + third digit - fourth digit .... = 5.

Offset 1, canonical program `A061474.P6394223303749271842`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 541 terms. -/
def A061474 (n : ℕ) : ℤ :=
  (A061474.P6394223303749271842.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 541 terms. -/
def A061474.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061475.P655871579169783819

`eq[0, A000038(n)+n%10-a(floor(n/10))]` with `a(0)=6`
-/

namespace A061475.P655871579169783819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f2 =>
  A000038 n + ((n % 10 : ℕ) : ℤ) - f2 ⌊(n : ℚ) / 10⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061475.P655871579169783819

noncomputable section

/-- A061475: First (leftmost) digit - second digit + third digit - fourth digit .... = 6.

Offset 1, canonical program `A061475.P655871579169783819`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 479 terms. -/
def A061475 (n : ℕ) : ℤ :=
  (A061475.P655871579169783819.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 479 terms. -/
def A061475.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061476.P279424405032594170

`eq[0, A000038(n)+n%10-a(floor(n/10))]` with `a(0)=7`
-/

namespace A061476.P279424405032594170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f2 =>
  A000038 n + ((n % 10 : ℕ) : ℤ) - f2 ⌊(n : ℚ) / 10⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061476.P279424405032594170

noncomputable section

/-- A061476: First (leftmost) digit - second digit + third digit - fourth digit .... = 7.

Offset 1, canonical program `A061476.P279424405032594170`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 412 terms. -/
def A061476 (n : ℕ) : ℤ :=
  (A061476.P279424405032594170.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 412 terms. -/
def A061476.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061477.P4513353281043858727

`eq[0, A000038(n)+n%10-a(floor(n/10))]` with `a(0)=8`
-/

namespace A061477.P4513353281043858727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f2 =>
  A000038 n + ((n % 10 : ℕ) : ℤ) - f2 ⌊(n : ℚ) / 10⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061477.P4513353281043858727

noncomputable section

/-- A061477: First (leftmost) digit - second digit + third digit - fourth digit .... = 8.

Offset 1, canonical program `A061477.P4513353281043858727`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 343 terms. -/
def A061477 (n : ℕ) : ℤ :=
  (A061477.P4513353281043858727.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 343 terms. -/
def A061477.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061717.P5958032997698956367

`A326299(1+n)+A043545(n)`
-/

namespace A061717.P5958032997698956367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326299 (1 + n) + A043545 n

end

end A061717.P5958032997698956367

noncomputable section

/-- A061717: Binary order of n^n.

Offset 1, canonical program `A061717.P5958032997698956367`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061717 (n : ℕ) : ℤ :=
  A061717.P5958032997698956367.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061717.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061819.P9298517690584947382

`A007090(3*n)`
-/

namespace A061819.P9298517690584947382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (3 * n)

end

end A061819.P9298517690584947382

noncomputable section

/-- A061819: Multiples of 3 containing only digits 0,1,2,3.

Offset 1, canonical program `A061819.P9298517690584947382`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061819 (n : ℕ) : ℤ :=
  A061819.P9298517690584947382.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061819.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A061820.P108177523319273664

`∩[A007091(n), A008586(n)]`
-/

namespace A061820.P108177523319273664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061820.P108177523319273664

noncomputable section

/-- A061820: Multiples of 4 containing only digits 0,...,4.

Offset 0, canonical program `A061820.P108177523319273664`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 800 terms. -/
def A061820 (n : ℕ) : ℤ :=
  (A061820.P108177523319273664.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 800 terms. -/
def A061820.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061837.P5567670417075928045

`lt[2, A296955(n+2)-2]`
-/

namespace A061837.P5567670417075928045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296955 (n + 2) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061837.P5567670417075928045

noncomputable section

/-- A061837: Numbers k such that (k+2)^2 | k!.

Offset 1, canonical program `A061837.P5567670417075928045`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061837 (n : ℕ) : ℤ :=
  (A061837.P5567670417075928045.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061837.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061900.P12456520991291842810

`C(1+∑[runs[A078771(1+n)]], 2)`
-/

namespace A061900.P12456520991291842810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078771 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + ∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A061900.P12456520991291842810

noncomputable section

/-- A061900: Triangular numbers that are not squarefree.

Offset 1, canonical program `A061900.P12456520991291842810`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061900 (n : ℕ) : ℤ :=
  (A061900.P12456520991291842810.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061900.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062172.P4489819024102910936

`A009998(n)%A004736(n+1)`
-/

namespace A062172.P4489819024102910936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A009998 n) (A004736 (n + 1))

end

end A062172.P4489819024102910936

noncomputable section

/-- A062172: Table T(n,k) by antidiagonals of n^(k-1) mod k [n,k > 0].

Offset 1, canonical program `A062172.P4489819024102910936`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4675 terms. -/
def A062172 (n : ℕ) : ℤ :=
  A062172.P4489819024102910936.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4675 terms. -/
def A062172.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062337.P4010670014355010102

`p?[A052221(n+1)]`
-/

namespace A062337.P4010670014355010102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A062337.P4010670014355010102

noncomputable section

/-- A062337: Primes whose sum of digits is 7.

Offset 1, canonical program `A062337.P4010670014355010102`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. -/
def A062337 (n : ℕ) : ℤ :=
  A062337.P4010670014355010102.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. -/
def A062337.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062338.P8695219899618334486

`A000040(lt[A007605(n+1)%4, 1]+1)`
-/

namespace A062338.P8695219899618334486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007605 (n + 1)) 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A062338.P8695219899618334486

noncomputable section

/-- A062338: Primes whose sum of digits is a multiple of 4.

Offset 1, canonical program `A062338.P8695219899618334486`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2462 terms. -/
def A062338 (n : ℕ) : ℤ :=
  A062338.P8695219899618334486.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2462 terms. -/
def A062338.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062344.P9027567334916144000

`A034870(A063656(n))`
-/

namespace A062344.P9027567334916144000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034870 (A063656 n).toNat

end

end A062344.P9027567334916144000

noncomputable section

/-- A062344: Triangle of binomial(2*n, k) with n >= k.

Offset 0, canonical program `A062344.P9027567334916144000`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062344 (n : ℕ) : ℤ :=
  A062344.P9027567334916144000.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062344.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062562.P16887642206633692389

`∑[∑{d}[n, A055615(n)/#]]`
-/

namespace A062562.P16887642206633692389
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (A055615 n : ℚ) / (d : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A062562.P16887642206633692389

noncomputable section

/-- A062562: a(n) = Sum_{k=1..n} mu(k)*sigma(k).

Offset 0, canonical program `A062562.P16887642206633692389`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062562 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A062562.P16887642206633692389.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062562.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062627.P16947834308808858695

`A000108(n)*A054527(A034856(n+1))`
-/

namespace A062627.P16947834308808858695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A054527 (A034856 (n + 1)).toNat

end

end A062627.P16947834308808858695

noncomputable section

/-- A062627: a(n) = mu(n) * Catalan(n).

Offset 0, canonical program `A062627.P16947834308808858695`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. -/
def A062627 (n : ℕ) : ℤ :=
  A062627.P16947834308808858695.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. -/
def A062627.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062692.P12181960848858303464

`a(n-1)+A038199(n+1)/(n+1)` with `a(0)=2`
-/

namespace A062692.P12181960848858303464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (A038199 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A062692.P12181960848858303464

noncomputable section

/-- A062692: Number of irreducible polynomials over F_2 of degree at most n.

Offset 1, canonical program `A062692.P12181960848858303464`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A062692 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A062692.P12181960848858303464.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A062692.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062737.P15537786315737208090

`(p?[A001749(n+1)-1]+1)/4`
-/

namespace A062737.P15537786315737208090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001749 (n + 1) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1 : ℚ) / 4

end

end A062737.P15537786315737208090

noncomputable section

/-- A062737: Primes p such that 4p-1 is also prime.

Offset 1, canonical program `A062737.P15537786315737208090`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2127 terms. -/
def A062737 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A062737.P15537786315737208090.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2127 terms. -/
def A062737.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062759.P12008267209011574230

`A007947(n+1)^A051904(n+1)`
-/

namespace A062759.P12008267209011574230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) : ℚ) ^ (A051904 (n + 1) : ℤ)

end

end A062759.P12008267209011574230

noncomputable section

/-- A062759: Largest power of squarefree kernel of n (= A007947) which divides n.

Offset 1, canonical program `A062759.P12008267209011574230`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051904, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A062759 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A062759.P12008267209011574230.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051904, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A062759.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A062820.P16941635737703796795

`∑[A062007(1+n)]`
-/

namespace A062820.P16941635737703796795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062007 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A062820.P16941635737703796795

noncomputable section

/-- A062820: Sum_{k=1..n} p(k)*mu(k).

Offset 1, canonical program `A062820.P16941635737703796795`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062820 (n : ℕ) : ℤ :=
  A062820.P16941635737703796795.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062820.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062836.P109274199651695140

`floor(A024450(n+1)/∑[A006093(n+1)])`
-/

namespace A062836.P109274199651695140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A024450 (n + 1) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)⌋

end

end A062836.P109274199651695140

noncomputable section

/-- A062836: Floor[ Sum_{k=1..n,p(k)^2} / Sum_{k=1..n,p(k)-1} ].

Offset 1, canonical program `A062836.P109274199651695140`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062836 (n : ℕ) : ℤ :=
  A062836.P109274199651695140.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062836.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062941.P13715714431049639666

`A000007(n)+Δ[A018005(n+1)]`
-/

namespace A062941.P13715714431049639666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A062941.P13715714431049639666

noncomputable section

/-- A062941: Number of n-digit cubes (0 is included as a single-digit number).

Offset 1, canonical program `A062941.P13715714431049639666`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 300 terms. -/
def A062941 (n : ℕ) : ℤ :=
  A062941.P13715714431049639666.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 300 terms. -/
def A062941.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062984.P9111632731463951526

`A002321(abs(1-A048050(n+1))+1)`
-/

namespace A062984.P9111632731463951526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002321 (|1 - A048050 (n + 1)| + 1).toNat

end

end A062984.P9111632731463951526

noncomputable section

/-- A062984: a(n) = M(C(n)), where M(n) is Mertens's function (A002321) and C(n) is Chowla's function (A048050).

Offset 1, canonical program `A062984.P9111632731463951526`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3959 terms. -/
def A062984 (n : ℕ) : ℤ :=
  A062984.P9111632731463951526.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3959 terms. -/
def A062984.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063095.P14469741695097852107

`fp[fp[A001223(n+1)]]`
-/

namespace A063095.P14469741695097852107
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A063095.P14469741695097852107

noncomputable section

/-- A063095: Record prime gap among first n+1 primes.

Offset 1, canonical program `A063095.P14469741695097852107`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063095 (n : ℕ) : ℤ :=
  (A063095.P14469741695097852107.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063095.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063368.P10121699038043785177

`A063328(n+2)+A063352(n+2)-A063304(n+2)`
-/

namespace A063368.P10121699038043785177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063328 (n + 2) + (A063352 (n + 2) - A063304 (n + 2))

end

end A063368.P10121699038043785177

noncomputable section

/-- A063368: Dimension of the space of weight n cuspidal newforms for Gamma_1( 95 ).

Offset 2, canonical program `A063368.P10121699038043785177`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063368 (n : ℕ) : ℤ :=
  A063368.P10121699038043785177.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063368.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063452.P14687915122549968710

`or(2, A062304(1+n)-1)`
-/

namespace A063452.P14687915122549968710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A062304 (1 + n) - 1)

end

end A063452.P14687915122549968710

noncomputable section

/-- A063452: Numbers k such that k - mu(k) is prime.

Offset 1, canonical program `A063452.P14687915122549968710`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063452 (n : ℕ) : ℤ :=
  A063452.P14687915122549968710.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063452.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063479.P3402868684958619055

`eq[A034444(n+1)², A034444(n+2)]+1`
-/

namespace A063479.P3402868684958619055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A063479.P3402868684958619055

noncomputable section

/-- A063479: Numbers k such that omega(k+1) = 2*omega(k), where omega is the number of distinct prime factors.

Offset 1, canonical program `A063479.P3402868684958619055`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 769 terms. -/
def A063479 (n : ℕ) : ℤ :=
  (A063479.P3402868684958619055.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 769 terms. -/
def A063479.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063531.P3268237155309024633

`eq[1, A007913(A000203(n+1)+1)]+1`
-/

namespace A063531.P3268237155309024633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A000203 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A063531.P3268237155309024633

noncomputable section

/-- A063531: Numbers k such that sigma(k) + 1 is a square.

Offset 1, canonical program `A063531.P3268237155309024633`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 795 terms. -/
def A063531 (n : ℕ) : ℤ :=
  (A063531.P3268237155309024633.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 795 terms. -/
def A063531.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063534.P17795295830584222676

`xor(A001748(n+1), A063524(n))`
-/

namespace A063534.P17795295830584222676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A001748 (n + 1)) (A063524 n)

end

end A063534.P17795295830584222676

noncomputable section

/-- A063534: Numbers k such that C(k) = H(k) + d(k), where C(k) is Chowla's function A048050, H(k) is the half-totient function A023022 and d(k) is the number of divisors function A000005.

Offset 1, canonical program `A063534.P17795295830584222676`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063534 (n : ℕ) : ℤ :=
  A063534.P17795295830584222676.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063534.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063538.P13239145947067511465

`lt[n, A006530(n+2)²]+2`
-/

namespace A063538.P13239145947067511465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A063538.P13239145947067511465

noncomputable section

/-- A063538: Numbers k that are not sqrt(k-1)-smooth: largest prime factor of k (A006530(k)) >= sqrt(k).

Offset 1, canonical program `A063538.P13239145947067511465`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063538 (n : ℕ) : ℤ :=
  (A063538.P13239145947067511465.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063538.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063549.P7589968571707021775

`A057977(1+n)`
-/

namespace A063549.P7589968571707021775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057977 (1 + n)

end

end A063549.P7589968571707021775

noncomputable section

/-- A063549: Smallest number of crossing-free matchings on n points in the plane.

Offset 1, canonical program `A063549.P7589968571707021775`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A063549 (n : ℕ) : ℤ :=
  A063549.P7589968571707021775.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A063549.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063575.P9049596217745510975

`fo[A027870(2*n)]`
-/

namespace A063575.P9049596217745510975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027870 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A063575.P9049596217745510975

noncomputable section

/-- A063575: Smallest k such that 4^k has exactly n 0's in its decimal representation.

Offset 0, canonical program `A063575.P9049596217745510975`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 629 terms. -/
def A063575 (n : ℕ) : ℤ :=
  (A063575.P9049596217745510975.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 629 terms. -/
def A063575.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063880.P5681857792840883182

`record[lcm(4, lcm(27, A005117(n+1)))]`
-/

namespace A063880.P5681857792840883182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (Int.lcm 27 (A005117 (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063880.P5681857792840883182

noncomputable section

/-- A063880: Numbers k such that sigma(k) = 2*usigma(k).

Offset 1, canonical program `A063880.P5681857792840883182`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063880 (n : ℕ) : ℤ :=
  (A063880.P5681857792840883182.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063880.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063910.P3796173184105421740

`p?[2*A005099(n+1)+3]`
-/

namespace A063910.P3796173184105421740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005099 (n + 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063910.P3796173184105421740

noncomputable section

/-- A063910: Primes p such that 2*p - 7 is also prime.

Offset 1, canonical program `A063910.P3796173184105421740`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1545 terms. -/
def A063910 (n : ℕ) : ℤ :=
  A063910.P3796173184105421740.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1545 terms. -/
def A063910.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063912.P3574652520992359286

`p?[A001281(A001223(n+1))+a(n-1)]` with `a(0)=7`
-/

namespace A063912.P3574652520992359286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  A001281 (A001223 (n + 1)).toNat + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A063912.P3574652520992359286

noncomputable section

/-- A063912: Primes p such that 2*p - 11 is also prime.

Offset 1, canonical program `A063912.P3574652520992359286`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6017 terms. -/
def A063912 (n : ℕ) : ℤ :=
  A063912.P3574652520992359286.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6017 terms. -/
def A063912.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063930.P17082922277373076399

`A063929(n+1)+A057105(n+1)`
-/

namespace A063930.P17082922277373076399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063929 (n + 1) + A057105 (n + 1)

end

end A063930.P17082922277373076399

noncomputable section

/-- A063930: Radius of B-excircle of Pythagorean triangle with a=(n+1)^2-m^2, b=2*(n+1)*m and c=(n+1)^2+m^2.

Offset 1, canonical program `A063930.P17082922277373076399`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063930 (n : ℕ) : ℤ :=
  A063930.P17082922277373076399.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063930.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064009.P12108905506998327831

`∑[A006094(n+1)-A001248(n+1)]`
-/

namespace A064009.P12108905506998327831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1) - A001248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064009.P12108905506998327831

noncomputable section

/-- A064009: a(n) = Sum_{k=1..n} d(k)*prime(k), where d(k) = A001223.

Offset 1, canonical program `A064009.P12108905506998327831`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064009 (n : ℕ) : ℤ :=
  A064009.P12108905506998327831.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064009.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064148.P16794264450961538406

`eq[1, A127440(n+1)+1]+1`
-/

namespace A064148.P16794264450961538406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127440 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A064148.P16794264450961538406

noncomputable section

/-- A064148: Numbers k such that mu(k) = mu(k+1), where mu is the Möbius function (A008683).

Offset 1, canonical program `A064148.P16794264450961538406`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5384 terms. -/
def A064148 (n : ℕ) : ℤ :=
  (A064148.P16794264450961538406.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5384 terms. -/
def A064148.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064150.P222219124651733771

`eq[0, (n+1)%A053735(n+1)]+1`
-/

namespace A064150.P222219124651733771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A053735 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A064150.P222219124651733771

noncomputable section

/-- A064150: Numbers divisible by the sum of their ternary digits.

Offset 1, canonical program `A064150.P222219124651733771`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2247 terms. -/
def A064150 (n : ℕ) : ℤ :=
  (A064150.P222219124651733771.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2247 terms. -/
def A064150.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064167.P14781237366373313309

`A001008(1+n)*A002805(n+1)`
-/

namespace A064167.P14781237366373313309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001008 (1 + n) * A002805 (n + 1)

end

end A064167.P14781237366373313309

noncomputable section

/-- A064167: Product of numerator and denominator of the n-th harmonic number, 1 + 1/2 + 1/3 +...+ 1/n.

Offset 1, canonical program `A064167.P14781237366373313309`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A064167 (n : ℕ) : ℤ :=
  A064167.P14781237366373313309.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. -/
def A064167.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064168.P16026541195674488063

`A002805(1+n)+A001008(n+1)`
-/

namespace A064168.P16026541195674488063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002805 (1 + n) + A001008 (n + 1)

end

end A064168.P16026541195674488063

noncomputable section

/-- A064168: Sum of numerator and denominator in n-th harmonic number, 1 + 1/2 + 1/3 +...+ 1/n.

Offset 1, canonical program `A064168.P16026541195674488063`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A064168 (n : ℕ) : ℤ :=
  A064168.P16026541195674488063.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A064168.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064306.P10514764993973728359

`A151374(n)-a(n-1)` with `a(0)=1`
-/

namespace A064306.P10514764993973728359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A151374 n - a (n - 1)

end

end A064306.P10514764993973728359

noncomputable section

/-- A064306: Convolution of A052701 (Catalan numbers multiplied by powers of 2) with powers of -1.

Offset 0, canonical program `A064306.P10514764993973728359`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. -/
def A064306 (n : ℕ) : ℤ :=
  A064306.P10514764993973728359.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. -/
def A064306.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064336.P6002386482324036473

`A151799(A000040(n)+a(n-1))` with `a(0)=2`
-/

namespace A064336.P6002386482324036473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A151799 (A000040 n + a (n - 1)).toNat

end

end A064336.P6002386482324036473

noncomputable section

/-- A064336: Maximal prime numbers with increasing prime differences.

Offset 1, canonical program `A064336.P6002386482324036473`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 192 terms. -/
def A064336 (n : ℕ) : ℤ :=
  A064336.P6002386482324036473.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 192 terms. -/
def A064336.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064399.P18127450818113564184

`lt[A004159(n), A007953(n)]`
-/

namespace A064399.P18127450818113564184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064399.P18127450818113564184

noncomputable section

/-- A064399: Numbers k whose sum of digits exceeds the sum of the digits of k^2.

Offset 1, canonical program `A064399.P18127450818113564184`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 280 terms. -/
def A064399 (n : ℕ) : ℤ :=
  (A064399.P18127450818113564184.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 280 terms. -/
def A064399.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064438.P12984857444962612531

`eq[0, (n+1)%A053737(n+1)]+1`
-/

namespace A064438.P12984857444962612531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A053737 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A064438.P12984857444962612531

noncomputable section

/-- A064438: Numbers which are divisible by the sum of their quaternary digits.

Offset 1, canonical program `A064438.P12984857444962612531`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1958 terms. -/
def A064438 (n : ℕ) : ℤ :=
  (A064438.P12984857444962612531.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1958 terms. -/
def A064438.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064466.P13132782915619239599

`∪[or(1, 3*n), A215848(n+1)]+5`
-/

namespace A064466.P13132782915619239599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n + 5

end

end A064466.P13132782915619239599

noncomputable section

/-- A064466: a(0) = 6 and a(n) = Min { m > a(n-1) | both a(n-1) - p and m - p are prime for some prime p } for n > 0.

Offset 0, canonical program `A064466.P13132782915619239599`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064466 (n : ℕ) : ℤ :=
  (A064466.P13132782915619239599.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064466.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064481.P10197412616744415937

`eq[0, (n+1)%A053824(n+1)]+1`
-/

namespace A064481.P10197412616744415937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A053824 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A064481.P10197412616744415937

noncomputable section

/-- A064481: Numbers which are divisible by the sum of their base-5 digits.

Offset 1, canonical program `A064481.P10197412616744415937`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2086 terms. -/
def A064481 (n : ℕ) : ℤ :=
  (A064481.P10197412616744415937.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2086 terms. -/
def A064481.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064528.P6641944518489254211

`comp[A064520(n+1)]`
-/

namespace A064528.P6641944518489254211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064520 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A064528.P6641944518489254211

noncomputable section

/-- A064528: Positive numbers that do not appear in A064520.

Offset 1, canonical program `A064528.P6641944518489254211`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2330 terms. -/
def A064528 (n : ℕ) : ℤ :=
  (A064528.P6641944518489254211.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2330 terms. -/
def A064528.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064601.P8364478113806926581

`A000720(A036234(∑[∑{e}[n+1, #]!%2]))`
-/

namespace A064601.P8364478113806926581
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A036234 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A064601.P8364478113806926581

noncomputable section

/-- A064601: a(n) = # { p | A064558(k) = p prime and k <= n}.

Offset 1, canonical program `A064601.P8364478113806926581`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064601 (n : ℕ) : ℤ :=
  A064601.P8364478113806926581.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064601.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064670.P6294794018354747296

`A166350(n+1)²*A060074(n)`
-/

namespace A064670.P6294794018354747296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166350 (n + 1) ^ 2 * A060074 n

end

end A064670.P6294794018354747296

noncomputable section

/-- A064670: Triangle T(n,k) (1 <= k <= n) where the first column (T(n,1)) is the sequence of secant numbers A000364.

Offset 1, canonical program `A064670.P6294794018354747296`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 781 terms. -/
def A064670 (n : ℕ) : ℤ :=
  A064670.P6294794018354747296.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 781 terms. -/
def A064670.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064693.P14262218597709513042

`A064692(n)+1`
-/

namespace A064693.P14262218597709513042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064692 n + 1

end

end A064693.P14262218597709513042

noncomputable section

/-- A064693: Number of connected components remaining when decimal expansion of the number n is cut from a piece of paper.

Offset 0, canonical program `A064693.P14262218597709513042`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064693 (n : ℕ) : ℤ :=
  A064693.P14262218597709513042.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064693.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064789.P9104811540179186593

`A057944(n)+abs(A056951(n+1))`
-/

namespace A064789.P9104811540179186593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057944 n + |A056951 (n + 1)|

end

end A064789.P9104811540179186593

noncomputable section

/-- A064789: Inverse permutation to A057028.

Offset 1, canonical program `A064789.P9104811540179186593`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064789 (n : ℕ) : ℤ :=
  A064789.P9104811540179186593.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064789.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064919.P18090816911043323283

`(A005171(n+2)+1)*n+2`
-/

namespace A064919.P18090816911043323283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005171 (n + 2) + 1) * (n : ℤ) + 2

end

end A064919.P18090816911043323283

noncomputable section

/-- A064919: a(n) = Min { k | A064916(k) = n }.

Offset 2, canonical program `A064919.P18090816911043323283`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064919 (n : ℕ) : ℤ :=
  A064919.P18090816911043323283.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064919.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065090.P10945810781782978673

`max(A141468(n+1), n+1)`
-/

namespace A065090.P10945810781782978673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A141468 (n + 1)) (n + 1 : ℤ)

end

end A065090.P10945810781782978673

noncomputable section

/-- A065090: Natural numbers which are not odd primes: composites plus 1 and 2.

Offset 1, canonical program `A065090.P10945810781782978673`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065090 (n : ℕ) : ℤ :=
  A065090.P10945810781782978673.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065090.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065103.P2718440150372070482

`∑{d}[n+1, A035179(#)*A059377((n+1)/#)]`
-/

namespace A065103.P2718440150372070482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035179 d * A059377 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A065103.P2718440150372070482

noncomputable section

/-- A065103: A level 11 weight 5 form.

Offset 1, canonical program `A065103.P2718440150372070482`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065103 (n : ℕ) : ℤ :=
  A065103.P2718440150372070482.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065103.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065126.P10729274958824931530

`eq[3, A065803((1+n)²)]+1`
-/

namespace A065126.P10729274958824931530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065803 ((1 + n) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A065126.P10729274958824931530

noncomputable section

/-- A065126: Numbers n for which sigma_2(n^2) == 3 (mod 10).

Offset 1, canonical program `A065126.P10729274958824931530`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A065126 (n : ℕ) : ℤ :=
  (A065126.P10729274958824931530.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A065126.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065178.P1159598168978168199

`A185171(n+1)-A059966(n+1)`
-/

namespace A065178.P1159598168978168199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185171 (n + 1) - A059966 (n + 1)

end

end A065178.P1159598168978168199

noncomputable section

/-- A065178: Number of site swap patterns with 2 balls and exact period n.

Offset 1, canonical program `A065178.P1159598168978168199`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 214 terms. -/
def A065178 (n : ℕ) : ℤ :=
  A065178.P1159598168978168199.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 214 terms. -/
def A065178.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065179.P17614267103241940702

`A295521(1+n)+A059966(n+1)`
-/

namespace A065179.P17614267103241940702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295521 (1 + n) + A059966 (n + 1)

end

end A065179.P17614267103241940702

noncomputable section

/-- A065179: Number of site swap patterns with 3 balls and exact period n.

Offset 1, canonical program `A065179.P17614267103241940702`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A065179 (n : ℕ) : ℤ :=
  A065179.P17614267103241940702.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A065179.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065305.P17511355957917991678

`A001281(A116366(1+n))`
-/

namespace A065305.P17511355957917991678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A116366 (1 + n)).toNat

end

end A065305.P17511355957917991678

noncomputable section

/-- A065305: Triangular array giving means of two odd primes: T(n,k) = (n-th prime + k-th prime)/2, n >= k >= 2.

Offset 2, canonical program `A065305.P17511355957917991678`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7875 terms. -/
def A065305 (n : ℕ) : ℤ :=
  A065305.P17511355957917991678.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7875 terms. -/
def A065305.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065311.P1367471257667376923

`A065994(3+n)`
-/

namespace A065311.P1367471257667376923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065994 (3 + n)

end

end A065311.P1367471257667376923

noncomputable section

/-- A065311: Primes which occur exactly twice in the sequence of a(n) = prime(n) - prime(n - pi(n)) = A065308(n).

Offset 1, canonical program `A065311.P1367471257667376923`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. -/
def A065311 (n : ℕ) : ℤ :=
  A065311.P1367471257667376923.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. -/
def A065311.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065342.P7066442280058543086

`A037126(1+n)+A005145(n+1)`
-/

namespace A065342.P7066442280058543086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037126 (1 + n) + A005145 (n + 1)

end

end A065342.P7066442280058543086

noncomputable section

/-- A065342: Triangle of sum of two primes: prime(n)+prime(k) with n >= k >= 1.

Offset 1, canonical program `A065342.P7066442280058543086`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065342 (n : ℕ) : ℤ :=
  A065342.P7066442280058543086.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065342.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065491.P13819116155051835770

`A059966(1+n)-A060280(n+1)`
-/

namespace A065491.P13819116155051835770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059966 (1 + n) - A060280 (n + 1)

end

end A065491.P13819116155051835770

noncomputable section

/-- A065491: Exponents in expansion of constant A065479 as a product zeta(n)^(-a(n)).

Offset 0, canonical program `A065491.P13819116155051835770`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 340 terms. -/
def A065491 (n : ℕ) : ℤ :=
  A065491.P13819116155051835770.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 340 terms. -/
def A065491.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065515.P15129427044826637405

`A025528(n+1)+1`
-/

namespace A065515.P15129427044826637405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (n + 1) + 1

end

end A065515.P15129427044826637405

noncomputable section

/-- A065515: Number of prime powers <= n.

Offset 1, canonical program `A065515.P15129427044826637405`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A065515 (n : ℕ) : ℤ :=
  A065515.P15129427044826637405.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A065515.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A065713.P2914558267731047984

`A001370(2*n)`
-/

namespace A065713.P2914558267731047984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001370 (2 * n)

end

end A065713.P2914558267731047984

noncomputable section

/-- A065713: Sum of digits of 4^n.

Offset 0, canonical program `A065713.P2914558267731047984`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A065713 (n : ℕ) : ℤ :=
  A065713.P2914558267731047984.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A065713.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065714.P2804291034299227177

`∑{digits}[A000079(n), A115346(A000045(#))%2]`
-/

namespace A065714.P2804291034299227177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => Int.tmod (A115346 (A000045 x).toNat) 2).sum

end

end A065714.P2804291034299227177

noncomputable section

/-- A065714: Number of 3's in decimal expansion of 2^n.

Offset 0, canonical program `A065714.P2804291034299227177`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. -/
def A065714 (n : ℕ) : ℤ :=
  A065714.P2804291034299227177.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. -/
def A065714.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065816.P6014750472889023508

`1+eq[0, A065796(n+1)]`
-/

namespace A065816.P6014750472889023508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065796 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A065816.P6014750472889023508

noncomputable section

/-- A065816: Numbers k such that the alternating sum of digits of k^2 is 0.

Offset 1, canonical program `A065816.P6014750472889023508`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 482 terms. -/
def A065816 (n : ℕ) : ℤ :=
  (A065816.P6014750472889023508.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 482 terms. -/
def A065816.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065943.P13508666771004961413

`A065931(comp[∑[n]])`
-/

namespace A065943.P13508666771004961413
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065931 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A065943.P13508666771004961413

noncomputable section

/-- A065943: Triangle of coefficients of Bessel polynomials {y_n(x)}''.

Offset 2, canonical program `A065943.P13508666771004961413`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1768 terms. -/
def A065943 (n : ℕ) : ℤ :=
  A065943.P13508666771004961413.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1768 terms. -/
def A065943.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066004.P14525788820147274037

`A001370(3*n)`
-/

namespace A066004.P14525788820147274037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001370 (3 * n)

end

end A066004.P14525788820147274037

noncomputable section

/-- A066004: Sum of digits of 8^n.

Offset 0, canonical program `A066004.P14525788820147274037`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3334 terms. -/
def A066004 (n : ℕ) : ℤ :=
  A066004.P14525788820147274037.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3334 terms. -/
def A066004.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066169.P16801772389171406171

`A103517(n)-A033558(n+1)`
-/

namespace A066169.P16801772389171406171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n - A033558 (n + 1)

end

end A066169.P16801772389171406171

noncomputable section

/-- A066169: Least k such that phi(k) >= n.

Offset 1, canonical program `A066169.P16801772389171406171`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066169 (n : ℕ) : ℤ :=
  A066169.P16801772389171406171.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066169.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066190.P14350641075084876655

`2*A053813(n+1)`
-/

namespace A066190.P14350641075084876655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053813 (n + 1)

end

end A066190.P14350641075084876655

noncomputable section

/-- A066190: Numbers k such that the sum of the even aliquot parts of k divides k.

Offset 1, canonical program `A066190.P14350641075084876655`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053813, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A066190 (n : ℕ) : ℤ :=
  A066190.P14350641075084876655.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053813, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A066190.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A066324.P4406262514538240262

`A061356(n+2)*A166350(n+1)`
-/

namespace A066324.P4406262514538240262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061356 (n + 2) * A166350 (n + 1)

end

end A066324.P4406262514538240262

noncomputable section

/-- A066324: Number of endofunctions on n labeled points constructed from k rooted trees.

Offset 1, canonical program `A066324.P4406262514538240262`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1653 terms. -/
def A066324 (n : ℕ) : ℤ :=
  A066324.P4406262514538240262.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1653 terms. -/
def A066324.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066344.P7210307204516309196

`lt[n, n*A008952(n+1)]`
-/

namespace A066344.P7210307204516309196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A008952 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A066344.P7210307204516309196

noncomputable section

/-- A066344: Beatty sequence for log_5(10).

Offset 1, canonical program `A066344.P7210307204516309196`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066344 (n : ℕ) : ℤ :=
  (A066344.P7210307204516309196.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066344.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066513.P13292651458917012293

`eq[A093667(n+2), A093667(n+1)]+3`
-/

namespace A066513.P13292651458917012293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093667 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093667 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 3

end

end A066513.P13292651458917012293

noncomputable section

/-- A066513: Numbers n such that f(n) = f(n-1) - f(n-2) where f is the prime gap function given by f(m) = prime(m+1) - prime(m) and prime(m) denotes the m-th prime.

Offset 1, canonical program `A066513.P13292651458917012293`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 590 terms. -/
def A066513 (n : ℕ) : ℤ :=
  (A066513.P13292651458917012293.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 590 terms. -/
def A066513.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066560.P2608043460305824476

`A061397(abs(1-n)+2)+n+1`
-/

namespace A066560.P2608043460305824476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (|1 - (n : ℤ)| + 2).toNat + (n + 1 : ℤ)

end

end A066560.P2608043460305824476

noncomputable section

/-- A066560: Smallest composite number divisible by n.

Offset 1, canonical program `A066560.P2608043460305824476`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066560 (n : ℕ) : ℤ :=
  A066560.P2608043460305824476.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066560.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066566.P279150373663098236

`eq[1, A053186(A066568(n))+1]`
-/

namespace A066566.P279150373663098236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A066568 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066566.P279150373663098236

noncomputable section

/-- A066566: Numbers that when decremented by the sum of their digits produce a square.

Offset 1, canonical program `A066566.P279150373663098236`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 310 terms. -/
def A066566 (n : ℕ) : ℤ :=
  (A066566.P279150373663098236.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 310 terms. -/
def A066566.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066574.P16661029262308852363

`lcm(A002944(A032742(n+1)), A064446(n+1))`
-/

namespace A066574.P16661029262308852363
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002944 (A032742 (n + 1)).toNat) (A064446 (n + 1))

end

end A066574.P16661029262308852363

noncomputable section

/-- A066574: LCM of numbers <= n and having a factor in common with n.

Offset 1, canonical program `A066574.P16661029262308852363`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 461 terms. -/
def A066574 (n : ℕ) : ℤ :=
  (A066574.P16661029262308852363.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 461 terms. -/
def A066574.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066635.P3121736242516361066

`A053188(n+1)+Δ[A048760(n)]`
-/

namespace A066635.P3121736242516361066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053188 (n + 1) + (f1 (n + 1) - f1 n)

end

end A066635.P3121736242516361066

noncomputable section

/-- A066635: Distance from n to closest square different from n.

Offset 1, canonical program `A066635.P3121736242516361066`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066635 (n : ℕ) : ℤ :=
  A066635.P3121736242516361066.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066635.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066652.P2742565410773785786

`p?[A050377(n+1)+2*n]`
-/

namespace A066652.P2742565410773785786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050377 (n + 1) + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A066652.P2742565410773785786

noncomputable section

/-- A066652: Primes of the form 2*s - 1, where s is a squarefree number (A005117).

Offset 1, canonical program `A066652.P2742565410773785786`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066652 (n : ℕ) : ℤ :=
  A066652.P2742565410773785786.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066652.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066686.P6513295060811700972

`(col(n)+1)*10^A055642(row(n)-col(n)+1)+row(n)-col(n)+1`
-/

namespace A066686.P6513295060811700972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℚ) * (10 : ℚ) ^ (A055642 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ)

end

end A066686.P6513295060811700972

noncomputable section

/-- A066686: Array T(i,j) read by antidiagonals, where T(i,j) is the concatenation of i and j (1<=i, 1<=j).

Offset 1, canonical program `A066686.P6513295060811700972`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066686 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A066686.P6513295060811700972.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066686.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066777.P8976218830756872695

`A005230(n+2)-A005230(n+1)`
-/

namespace A066777.P8976218830756872695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005230 (n + 2) - A005230 (n + 1)

end

end A066777.P8976218830756872695

noncomputable section

/-- A066777: First differences of Stern's sequence A005230.

Offset 0, canonical program `A066777.P8976218830756872695`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005230, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A066777 (n : ℕ) : ℤ :=
  A066777.P8976218830756872695.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005230, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A066777.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A066822.P225537740992169790

`record[A005773(n)-A002026(n)]`
-/

namespace A066822.P225537740992169790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005773 n - A002026 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066822.P225537740992169790

noncomputable section

/-- A066822: The fourth column of A038622, triangular array that counts rooted polyominoes.

Offset 0, canonical program `A066822.P225537740992169790`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A066822 (n : ℕ) : ℤ :=
  A066822.P225537740992169790.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A066822.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066846.P13614351158377627118

`A033918(n+1)+A000312(A002024(n+1))`
-/

namespace A066846.P13614351158377627118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033918 (n + 1) + A000312 (A002024 (n + 1)).toNat

end

end A066846.P13614351158377627118

noncomputable section

/-- A066846: Numbers of the form a^a + b^b, a >= b > 0.

Offset 0, canonical program `A066846.P13614351158377627118`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1596 terms. -/
def A066846 (n : ℕ) : ℤ :=
  A066846.P13614351158377627118.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1596 terms. -/
def A066846.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066911.P6571933624612694988

`∑[∑{p}[n, #]-A105221(n+1)]`
-/

namespace A066911.P6571933624612694988
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ) - A105221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066911.P6571933624612694988

noncomputable section

/-- A066911: Sum of primes < n that do not divide n.

Offset 1, canonical program `A066911.P6571933624612694988`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066911 (n : ℕ) : ℤ :=
  A066911.P6571933624612694988.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066911.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066927.P68137976228725360

`1+floor(sqrt(A130290(n+1)))`
-/

namespace A066927.P68137976228725360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.sqrt (A130290 (n + 1))

end

end A066927.P68137976228725360

noncomputable section

/-- A066927: Least k such that between p and 2p, for all primes > 3, there is always a number that is twice a square, i.e.; a k such that p < 2k^2 < 2p.

Offset 1, canonical program `A066927.P68137976228725360`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066927 (n : ℕ) : ℤ :=
  A066927.P68137976228725360.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066927.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066940.P18845781681200745

`eq[2, A063086(1+n)]+1`
-/

namespace A066940.P18845781681200745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063086 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066940.P18845781681200745

noncomputable section

/-- A066940: Numbers k such that gcd(prime(k+1) + 1, prime(k) + 1) = 2.

Offset 1, canonical program `A066940.P18845781681200745`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5700 terms. -/
def A066940 (n : ℕ) : ℤ :=
  (A066940.P18845781681200745.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5700 terms. -/
def A066940.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066941.P4211167729421485919

`eq[4, A063086(n+1)]+1`
-/

namespace A066941.P4211167729421485919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063086 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066941.P4211167729421485919

noncomputable section

/-- A066941: Numbers k such that gcd(prime(k+1) + 1, prime(k) + 1) = 4.

Offset 1, canonical program `A066941.P4211167729421485919`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1417 terms. -/
def A066941 (n : ℕ) : ℤ :=
  (A066941.P4211167729421485919.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1417 terms. -/
def A066941.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066942.P934297260943197593

`eq[6, A063086(n+6)]+6`
-/

namespace A066942.P934297260943197593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063086 (n + 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 6

end

end A066942.P934297260943197593

noncomputable section

/-- A066942: Numbers k such that gcd(prime(k+1) + 1, prime(k) + 1) = 6.

Offset 1, canonical program `A066942.P934297260943197593`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1599 terms. -/
def A066942 (n : ℕ) : ℤ :=
  (A066942.P934297260943197593.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1599 terms. -/
def A066942.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066943.P8029319133329898766

`eq[8, A063086(n+1)]+1`
-/

namespace A066943.P8029319133329898766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063086 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066943.P8029319133329898766

noncomputable section

/-- A066943: Numbers k such that gcd(prime(k+1) + 1, prime(k) + 1) = 8.

Offset 1, canonical program `A066943.P8029319133329898766`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 274 terms. -/
def A066943 (n : ℕ) : ℤ :=
  (A066943.P8029319133329898766.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 274 terms. -/
def A066943.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066944.P2385431604871524094

`eq[10, A063086(n+1)]+1`
-/

namespace A066944.P2385431604871524094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063086 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066944.P2385431604871524094

noncomputable section

/-- A066944: Numbers k such that gcd(prime(k+1) + 1, prime(k) + 1) = 10.

Offset 1, canonical program `A066944.P2385431604871524094`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 340 terms. -/
def A066944 (n : ℕ) : ℤ :=
  (A066944.P2385431604871524094.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 340 terms. -/
def A066944.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067002.P16545474126586428194

`A004982(n)/A001316(n)`
-/

namespace A067002.P16545474126586428194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004982 n : ℚ) / (A001316 n : ℚ)

end

end A067002.P16545474126586428194

noncomputable section

/-- A067002: Numerator of Sum_{k=0..n} 2^(k-2*n) * binomial(2*n-2*k,n-k) * binomial(n+k,n).

Offset 0, canonical program `A067002.P16545474126586428194`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. -/
def A067002 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A067002.P16545474126586428194.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. -/
def A067002.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067133.P3784150760399719741

`lt[and(n, n+1)-3, A006530(n+1)]+1`
-/

namespace A067133.P3784150760399719741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land n (n + 1) : ℤ) - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A067133.P3784150760399719741

noncomputable section

/-- A067133: n is a term if the phi(n) numbers in [0,n-1] and coprime to n form an arithmetic progression.

Offset 1, canonical program `A067133.P3784150760399719741`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5149 terms. -/
def A067133 (n : ℕ) : ℤ :=
  (A067133.P3784150760399719741.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5149 terms. -/
def A067133.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067264.P3036750254141973823

`eq[A001222(n+1), A001223(n+1)]+1`
-/

namespace A067264.P3036750254141973823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A067264.P3036750254141973823

noncomputable section

/-- A067264: Numbers n such that prime(n+1)-prime(n)=bigomega(n).

Offset 1, canonical program `A067264.P3036750254141973823`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2890 terms. -/
def A067264 (n : ℕ) : ℤ :=
  (A067264.P3036750254141973823.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2890 terms. -/
def A067264.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067268.P9303226199233799514

`eq[A001221(n+1), A128428(n+1)]+1`
-/

namespace A067268.P9303226199233799514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128428 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A067268.P9303226199233799514

noncomputable section

/-- A067268: Numbers k such that k and k^2+1 have the same number of distinct prime factors.

Offset 1, canonical program `A067268.P9303226199233799514`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2486 terms. -/
def A067268 (n : ℕ) : ℤ :=
  (A067268.P9303226199233799514.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2486 terms. -/
def A067268.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067324.P1061078649515513046

`∑[A002057(n)+A000108(n)]`
-/

namespace A067324.P1061078649515513046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002057 n + A000108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A067324.P1061078649515513046

noncomputable section

/-- A067324: Third column of triangle A067323.

Offset 0, canonical program `A067324.P1061078649515513046`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A067324 (n : ℕ) : ℤ :=
  A067324.P1061078649515513046.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A067324.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067330.P13548894551722856279

`A058071(n)+T(n,k-1)` with `a(0)=1`
-/

namespace A067330.P13548894551722856279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A058071 n + SequenceMachineLib.triLeft a n

end

end A067330.P13548894551722856279

noncomputable section

/-- A067330: Triangle read by rows of incomplete convolutions of Fibonacci numbers F(n+1) = A000045(n+1), n>=0.

Offset 0, canonical program `A067330.P13548894551722856279`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067330 (n : ℕ) : ℤ :=
  A067330.P13548894551722856279.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067330.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067343.P8902143204584263014

`eq[A007953(n), A067342(A028310(n))]`
-/

namespace A067343.P8902143204584263014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067342 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A067343.P8902143204584263014

noncomputable section

/-- A067343: Sum of decimal digits of n equals sum of decimal digits of sum of divisors of n.

Offset 1, canonical program `A067343.P8902143204584263014`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 459 terms. -/
def A067343 (n : ℕ) : ℤ :=
  (A067343.P8902143204584263014.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 459 terms. -/
def A067343.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067462.P13284920600051075632

`(n+A049782(1+n))%(n+1)`
-/

namespace A067462.P13284920600051075632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) + A049782 (1 + n)) (n + 1 : ℤ)

end

end A067462.P13284920600051075632

noncomputable section

/-- A067462: a(n) = (1! + 2! + ... + (n-1)!) mod n.

Offset 1, canonical program `A067462.P13284920600051075632`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067462 (n : ℕ) : ℤ :=
  A067462.P13284920600051075632.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067462.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067469.P1772719252959586475

`eq[2, A008952(n)]`
-/

namespace A067469.P1772719252959586475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008952 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A067469.P1772719252959586475

noncomputable section

/-- A067469: Numbers k such that 2 is the first digit of 2^k.

Offset 1, canonical program `A067469.P1772719252959586475`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A067469 (n : ℕ) : ℤ :=
  (A067469.P1772719252959586475.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A067469.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067507.P9574267186133108188

`2^eq[0, A071906(n)]`
-/

namespace A067507.P9574267186133108188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071906 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A067507.P9574267186133108188

noncomputable section

/-- A067507: Powers of 2 with even digit sum.

Offset 1, canonical program `A067507.P9574267186133108188`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. -/
def A067507 (n : ℕ) : ℤ :=
  (A067507.P9574267186133108188.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. -/
def A067507.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067521.P8006543298138063662

`(lt[(n+1)%A004159(n+1), 1]+1)²`
-/

namespace A067521.P8006543298138063662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A004159 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A067521.P8006543298138063662

noncomputable section

/-- A067521: Numbers n such that the square root of n is an integer and a multiple of the sum of the digits of n.

Offset 1, canonical program `A067521.P8006543298138063662`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 564 terms. -/
def A067521 (n : ℕ) : ℤ :=
  (A067521.P8006543298138063662.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 564 terms. -/
def A067521.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067574.P3266997638448240978

`(row(n)-col(n)+1)*10^A055642(col(n)+1)+col(n)+1`
-/

namespace A067574.P3266997638448240978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ) * (10 : ℚ) ^ (A055642 (SequenceMachineLib.triCol n + 1) : ℤ) + (SequenceMachineLib.triCol n + 1 : ℚ)

end

end A067574.P3266997638448240978

noncomputable section

/-- A067574: Array T(i,j) read by ascending antidiagonals, where T(i,j) is the concatenation of i and j (1<=i, 1<=j).

Offset 1, canonical program `A067574.P3266997638448240978`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067574 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A067574.P3266997638448240978.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067574.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067612.P14760073717960903170

`eq[3, A006530(A000203(n+3))]+3`
-/

namespace A067612.P14760073717960903170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000203 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 3

end

end A067612.P14760073717960903170

noncomputable section

/-- A067612: Numbers n such that sigma(n) = 3*phi(sigma(n)).

Offset 1, canonical program `A067612.P14760073717960903170`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 678 terms. -/
def A067612 (n : ℕ) : ℤ :=
  (A067612.P14760073717960903170.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 678 terms. -/
def A067612.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067672.P58353765302069128

`A065554(eq[1, A065554(n+2)-A065554(n+1)]+1)`
-/

namespace A067672.P58353765302069128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065554 (n + 2) - A065554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065554 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A067672.P58353765302069128

noncomputable section

/-- A067672: Numbers k such that floor((3/2)^(k+2))/floor((3/2)^k) = (3/2)^2.

Offset 1, canonical program `A067672.P58353765302069128`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3305 terms. -/
def A067672 (n : ℕ) : ℤ :=
  A067672.P58353765302069128.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3305 terms. -/
def A067672.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067712.P5394162300607780817

`lt[A212445(n+1), A064800(n+1)]+1`
-/

namespace A067712.P5394162300607780817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212445 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064800 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A067712.P5394162300607780817

noncomputable section

/-- A067712: Numbers k such that sum of exponents in prime factorization of k is > log(k).

Offset 1, canonical program `A067712.P5394162300607780817`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. -/
def A067712 (n : ℕ) : ℤ :=
  (A067712.P5394162300607780817.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. -/
def A067712.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067790.P737613375994059207

`eq[A007652(A028310(n)), A010879(n)]`
-/

namespace A067790.P737613375994059207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007652 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A067790.P737613375994059207

noncomputable section

/-- A067790: Numbers n such that n and prime(n) end with the same digit.

Offset 1, canonical program `A067790.P737613375994059207`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 987 terms. -/
def A067790 (n : ℕ) : ℤ :=
  (A067790.P737613375994059207.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 987 terms. -/
def A067790.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067807.P1106689296877050053

`lt[A195735(n+1), 0]+1`
-/

namespace A067807.P1106689296877050053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195735 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A067807.P1106689296877050053

noncomputable section

/-- A067807: Numbers k such that sigma(k)^2 > 2*sigma(k^2).

Offset 1, canonical program `A067807.P1106689296877050053`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1265 terms. -/
def A067807 (n : ℕ) : ℤ :=
  (A067807.P1106689296877050053.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1265 terms. -/
def A067807.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067856.P11218736261645060229

`∑{d}[n+1, A007427(#)*A038712((n+1)/#)]`
-/

namespace A067856.P11218736261645060229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A038712 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A067856.P11218736261645060229

noncomputable section

/-- A067856: Sum_{n >= 1} a(n)/n^s = 1/(Sum_{n >= 1} (-1)^(n + 1)/n^s).

Offset 1, canonical program `A067856.P11218736261645060229`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067856 (n : ℕ) : ℤ :=
  A067856.P11218736261645060229.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067856.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067859.P15803946867159928236

`sqrt(A061886(n))`
-/

namespace A067859.P15803946867159928236
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A061886 n : ℝ)

end

end A067859.P15803946867159928236

noncomputable section

/-- A067859: a(1) = 1; a(n+1) = floor(sqrt(Sum_{k=1..n} a(k)^2)).

Offset 1, canonical program `A067859.P15803946867159928236`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A067859 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A067859.P15803946867159928236.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A067859.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067869.P4129813629611928479

`A067867(5*(2*n+1))`
-/

namespace A067869.P4129813629611928479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067867 (5 * (2 * n + 1))

end

end A067869.P4129813629611928479

noncomputable section

/-- A067869: Numbers n such that n and 2^n end with the same 5 digits.

Offset 1, canonical program `A067869.P4129813629611928479`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A067869 (n : ℕ) : ℤ :=
  A067869.P4129813629611928479.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A067869.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068033.P10495819639348123950

`ceil((abs(2-A068012(n))+1)/2)`
-/

namespace A068033.P10495819639348123950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(|2 - A068012 n| + 1 : ℚ) / 2⌉

end

end A068033.P10495819639348123950

noncomputable section

/-- A068033: Number of subsets of {1,2,3,...,n} that sum to 0 mod 12.

Offset 0, canonical program `A068033.P10495819639348123950`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A068033 (n : ℕ) : ℤ :=
  A068033.P10495819639348123950.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A068033.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068111.P10946372236497772135

`A261130(n)-A063524(n)`
-/

namespace A068111.P10946372236497772135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261130 n - A063524 n

end

end A068111.P10946372236497772135

noncomputable section

/-- A068111: Numerators of coefficients in J0(i*sqrt(x))^2, where J0 denotes the ordinary Bessel function of order 0.

Offset 0, canonical program `A068111.P10946372236497772135`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A068111 (n : ℕ) : ℤ :=
  A068111.P10946372236497772135.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A068111.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068130.P8380932321966618756

`A000217(eq[15, A004157(n)])`
-/

namespace A068130.P8380932321966618756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  15

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A068130.P8380932321966618756

noncomputable section

/-- A068130: Triangular numbers with sum of digits = 15.

Offset 1, canonical program `A068130.P8380932321966618756`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. -/
def A068130 (n : ℕ) : ℤ :=
  A068130.P8380932321966618756.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. -/
def A068130.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068131.P296359315164383935

`A000217(eq[21, A004157(n)])`
-/

namespace A068131.P296359315164383935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  21

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A068131.P296359315164383935

noncomputable section

/-- A068131: Triangular numbers with sum of digits = 21.

Offset 1, canonical program `A068131.P296359315164383935`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 552 terms. -/
def A068131 (n : ℕ) : ℤ :=
  A068131.P296359315164383935.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 552 terms. -/
def A068131.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068132.P10501098146319111768

`A000217(eq[28, A004157(n)])`
-/

namespace A068132.P10501098146319111768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  28

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A068132.P10501098146319111768

noncomputable section

/-- A068132: Triangular numbers with sum of digits = 28.

Offset 1, canonical program `A068132.P10501098146319111768`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1185 terms. -/
def A068132 (n : ℕ) : ℤ :=
  A068132.P10501098146319111768.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1185 terms. -/
def A068132.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068364.P8799271198221962977

`record[A006530(A073738(n+10)-A073738(n))]`
-/

namespace A068364.P8799271198221962977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A073738 (n + 10) - A073738 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A068364.P8799271198221962977

noncomputable section

/-- A068364: Primes p such that there exists k such that p = prime(k) + prime(k+2) + prime(k+4) + prime(k+6) + prime(k+8).

Offset 1, canonical program `A068364.P8799271198221962977`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 443 terms. -/
def A068364 (n : ℕ) : ℤ :=
  A068364.P8799271198221962977.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 443 terms. -/
def A068364.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068555.P14892946262437006528

`A067804(n)/A007318(n)`
-/

namespace A068555.P14892946262437006528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A067804 n : ℚ) / (A007318 n : ℚ)

end

end A068555.P14892946262437006528

noncomputable section

/-- A068555: Triangle read by rows in which row n contains (2i)!*(2j)!/(i!*j!*(i+j)!) for i + j = n, i = 0..n.

Offset 0, canonical program `A068555.P14892946262437006528`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A068555 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A068555.P14892946262437006528.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A068555.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068937.P1821638433621481257

`comp[A068935(1+n)-1]+1`
-/

namespace A068937.P1821638433621481257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068935 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A068937.P1821638433621481257

noncomputable section

/-- A068937: Numbers having the sum of distinct prime factors not less than the sum of exponents in prime factorization, A008472(n)>=A001222(n).

Offset 1, canonical program `A068937.P1821638433621481257`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A068937 (n : ℕ) : ℤ :=
  (A068937.P1821638433621481257.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A068937.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069122.P5368121479878641074

`lt[A007913(n+2), A007913(n+1)]+1`
-/

namespace A069122.P5368121479878641074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A069122.P5368121479878641074

noncomputable section

/-- A069122: Numbers k such that the squarefree part of k is greater than the squarefree part of (k+1).

Offset 1, canonical program `A069122.P5368121479878641074`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069122 (n : ℕ) : ℤ :=
  (A069122.P5368121479878641074.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069122.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069180.P16586707681015165107

`eq[1, A247193(n+1)]+1`
-/

namespace A069180.P16586707681015165107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247193 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A069180.P16586707681015165107

noncomputable section

/-- A069180: F(n) and n! are relatively prime where F(n) are the Fibonacci numbers.

Offset 1, canonical program `A069180.P16586707681015165107`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1995 terms. -/
def A069180 (n : ℕ) : ℤ :=
  (A069180.P16586707681015165107.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1995 terms. -/
def A069180.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069209.P12813496255471276657

`lt[1, A126864(1+n)]+1`
-/

namespace A069209.P12813496255471276657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126864 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A069209.P12813496255471276657

noncomputable section

/-- A069209: Orders of non-Abelian Z-groups.

Offset 1, canonical program `A069209.P12813496255471276657`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069209 (n : ℕ) : ℤ :=
  (A069209.P12813496255471276657.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069209.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069360.P18153710375728313612

`A045917(2*(1+n))`
-/

namespace A069360.P18153710375728313612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (2 * (1 + n))

end

end A069360.P18153710375728313612

noncomputable section

/-- A069360: Number of prime pairs (p,q), p <= q, such that (p+q)/2 = 2*n.

Offset 1, canonical program `A069360.P18153710375728313612`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069360 (n : ℕ) : ℤ :=
  A069360.P18153710375728313612.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069360.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069533.P8921358273542957126

`A013940((1+n)²)`
-/

namespace A069533.P8921358273542957126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013940 ((1 + n) ^ 2)

end

end A069533.P8921358273542957126

noncomputable section

/-- A069533: a(n) = Sum_{p prime} floor(n^2/p^2) where the sum is over all the primes.

Offset 1, canonical program `A069533.P8921358273542957126`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A069533 (n : ℕ) : ℤ :=
  A069533.P8921358273542957126.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A069533.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069537.P4847762162648265669

`filter[A052216(n+1), (#+1)%2]`
-/

namespace A069537.P4847762162648265669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052216 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j + 1) 2 = 1) n)

end

end A069537.P4847762162648265669

noncomputable section

/-- A069537: Multiples of 2 whose digit sum is 2.

Offset 1, canonical program `A069537.P4847762162648265669`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4951 terms. -/
def A069537 (n : ℕ) : ℤ :=
  A069537.P4847762162648265669.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4951 terms. -/
def A069537.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069550.P15066678685378130192

`eq[A001222(n+1), A007913(n+1)]+1`
-/

namespace A069550.P15066678685378130192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A069550.P15066678685378130192

noncomputable section

/-- A069550: Squarefree part of n equals bigomega(n).

Offset 1, canonical program `A069550.P15066678685378130192`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 124 terms. -/
def A069550 (n : ℕ) : ℤ :=
  (A069550.P15066678685378130192.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 124 terms. -/
def A069550.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069577.P16811641478412108091

`A109763(A000720(2+n))`
-/

namespace A069577.P16811641478412108091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (A000720 (2 + n)).toNat

end

end A069577.P16811641478412108091

noncomputable section

/-- A069577: Smallest prime p such that pi(n) <= pi(p)*2, where pi(n) is the number of primes <= n, A000720.

Offset 2, canonical program `A069577.P16811641478412108091`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069577 (n : ℕ) : ℤ :=
  A069577.P16811641478412108091.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069577.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069637.P6505014191313825967

`A025528(n+1)-A000720(n+1)`
-/

namespace A069637.P6505014191313825967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (n + 1) - A000720 (n + 1)

end

end A069637.P6505014191313825967

noncomputable section

/-- A069637: Number of prime powers <= n with exponents > 1.

Offset 1, canonical program `A069637.P6505014191313825967`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A069637 (n : ℕ) : ℤ :=
  A069637.P6505014191313825967.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A069637.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A069721.P15657058802008382559

`floor(2^(n-1))*A276666(n)`
-/

namespace A069721.P15657058802008382559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ * A276666 n

end

end A069721.P15657058802008382559

noncomputable section

/-- A069721: Number of rooted unicursal planar maps with n edges and no vertices of valency 1 (unicursal means that exactly two vertices are of odd valency; there is an Eulerian path).

Offset 1, canonical program `A069721.P15657058802008382559`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A069721 (n : ℕ) : ℤ :=
  A069721.P15657058802008382559.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A069721.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069739.P14695023735166251642

`A000108(A067029(n+1))*a(A028234(n+1)-1)` with `a(0)=1, a(1)=1`
-/

namespace A069739.P14695023735166251642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000108 (A067029 (n + 1)).toNat * a (A028234 (n + 1) - 1).toNat

end

end A069739.P14695023735166251642

noncomputable section

/-- A069739: Size of the key space for isomorphism verification of circulant graphs of order n.

Offset 1, canonical program `A069739.P14695023735166251642`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A069739 (n : ℕ) : ℤ :=
  A069739.P14695023735166251642.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A069739.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A069816.P2167086169845687567

`A118881(n)-A003132(n)`
-/

namespace A069816.P2167086169845687567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 n - A003132 n

end

end A069816.P2167086169845687567

noncomputable section

/-- A069816: a(n) = (sum of digits of n)^2 - (sum of digits^2 of n).

Offset 0, canonical program `A069816.P2167086169845687567`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003132, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A069816 (n : ℕ) : ℤ :=
  A069816.P2167086169845687567.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003132, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A069816.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A069828.P6161427140282161641

`A058026(1+n)*A065033(n)`
-/

namespace A069828.P6161427140282161641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058026 (1 + n) * A065033 n

end

end A069828.P6161427140282161641

noncomputable section

/-- A069828: Sum of positive integers k for k <= n and gcd(k,n) = gcd(k+1,n).

Offset 1, canonical program `A069828.P6161427140282161641`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069828 (n : ℕ) : ℤ :=
  A069828.P6161427140282161641.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069828.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069891.P9601038511984379204

`A007913(n)+a(n-1)` with `a(0)=0`
-/

namespace A069891.P9601038511984379204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A007913 n + a (n - 1)

end

end A069891.P9601038511984379204

noncomputable section

/-- A069891: a(n) = Sum_{k=1..n} A007913(k), the squarefree part of k.

Offset 0, canonical program `A069891.P9601038511984379204`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069891 (n : ℕ) : ℤ :=
  A069891.P9601038511984379204.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069891.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069933.P8410770447695468430

`∑{d}[n+1, A086671(#)*A271102((n+1)/#)]`
-/

namespace A069933.P8410770447695468430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A086671 d * A271102 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A069933.P8410770447695468430

noncomputable section

/-- A069933: Number of k, 1<=k<=n, such that core(k) divides n, where core(x) is the squarefree part of x, the smallest integer such that x*core(x) is a square.

Offset 1, canonical program `A069933.P8410770447695468430`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069933 (n : ℕ) : ℤ :=
  A069933.P8410770447695468430.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069933.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069972.P10372143076871340489

`∑{d}[n+1, A004524(A198954(#))]`
-/

namespace A069972.P10372143076871340489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A004524 (A198954 d).toNat

end

end A069972.P10372143076871340489

noncomputable section

/-- A069972: a(n) = Sum_{d|2*n,d+1|2*n} d.

Offset 1, canonical program `A069972.P10372143076871340489`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069972 (n : ℕ) : ℤ :=
  A069972.P10372143076871340489.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069972.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069977.P7498652185824587997

`record[A007913(n+1)*A008966(n+3)]`
-/

namespace A069977.P7498652185824587997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1) * A008966 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069977.P7498652185824587997

noncomputable section

/-- A069977: Numbers k such that k and k+2 are squarefree.

Offset 1, canonical program `A069977.P7498652185824587997`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069977 (n : ℕ) : ℤ :=
  A069977.P7498652185824587997.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A069977.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070044.P6218347205458979483

`eq[ceil(n^(3/2)), A006530(floor(n^(3/2))+1)]`
-/

namespace A070044.P6218347205458979483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) ^ ((3 : ℚ) / 2 : ℝ)⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (⌊(n : ℝ) ^ ((3 : ℚ) / 2 : ℝ)⌋ + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A070044.P6218347205458979483

noncomputable section

/-- A070044: Numbers k such that ceiling(k^1.5) is prime.

Offset 0, canonical program `A070044.P6218347205458979483`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 239 terms. -/
def A070044 (n : ℕ) : ℤ :=
  (A070044.P6218347205458979483.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 239 terms. -/
def A070044.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070087.P14390244323313631810

`lt[A006530(n+2), A006530(n+1)]+1`
-/

namespace A070087.P14390244323313631810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A070087.P14390244323313631810

noncomputable section

/-- A070087: P(n) > P(n+1) where P(n) (A006530) is the largest prime factor of n.

Offset 1, canonical program `A070087.P14390244323313631810`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070087 (n : ℕ) : ℤ :=
  (A070087.P14390244323313631810.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070087.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070099.P902782668286660812

`∑{d}[n+1, A008683(#)*A070098((n+1)/#)]`
-/

namespace A070099.P902782668286660812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A070098 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A070099.P902782668286660812

noncomputable section

/-- A070099: Number of integer triangles with perimeter n and relatively prime side lengths which are acute and isosceles.

Offset 1, canonical program `A070099.P902782668286660812`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070099 (n : ℕ) : ℤ :=
  A070099.P902782668286660812.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070099.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070139.P10794529069713137926

`A004526(A057918(Δ[A004526(n)²]+1))`
-/

namespace A070139.P10794529069713137926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A057918 (f1 (n + 1) - f1 n + 1).toNat).toNat

end

end A070139.P10794529069713137926

noncomputable section

/-- A070139: Number of isosceles integer triangles with perimeter n having integral area.

Offset 1, canonical program `A070139.P10794529069713137926`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A070139 (n : ℕ) : ℤ :=
  A070139.P10794529069713137926.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A070139.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070238.P16120210470517707505

`A057428(n)+and(2, A038199(n+1))`
-/

namespace A070238.P16120210470517707505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + Int.land 2 (A038199 (n + 1))

end

end A070238.P16120210470517707505

noncomputable section

/-- A070238: Sign of core(n)-phi(n) where core(n) is the squarefree part of n and phi the Euler totient function.

Offset 1, canonical program `A070238.P16120210470517707505`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A070238 (n : ℕ) : ℤ :=
  A070238.P16120210470517707505.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A070238.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070279.P16026357053581798392

`eq[A004092(n+1), A007953(n+1)]+1`
-/

namespace A070279.P16026357053581798392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A070279.P16026357053581798392

noncomputable section

/-- A070279: Sum of digits of n equals the sum of digits of 2n.

Offset 1, canonical program `A070279.P16026357053581798392`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 791 terms. -/
def A070279 (n : ℕ) : ℤ :=
  (A070279.P16026357053581798392.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 791 terms. -/
def A070279.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070318.P4609777414082660150

`max(A001065(n+1), a(n-1))` with `a(0)=0`
-/

namespace A070318.P4609777414082660150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  max (A001065 (n + 1)) (a (n - 1))

end

end A070318.P4609777414082660150

noncomputable section

/-- A070318: a(n) = Max_{k=1..n} (sigma(k)-k) where sigma(k)-k is the sum of proper divisors of k.

Offset 1, canonical program `A070318.P4609777414082660150`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070318 (n : ℕ) : ℤ :=
  A070318.P4609777414082660150.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070318.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070548.P147621801857442245

`1/2*(A013928(n+2)+A002321(n+1))`
-/

namespace A070548.P147621801857442245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A013928 (n + 2) + A002321 (n + 1) : ℚ)

end

end A070548.P147621801857442245

noncomputable section

/-- A070548: a(n) = Cardinality{ k in range 1 <= k <= n such that Moebius(k) = 1 }.

Offset 1, canonical program `A070548.P147621801857442245`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002321, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A070548 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A070548.P147621801857442245.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002321, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A070548.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A070873.P18302309144639691074

`lt[1+n, A070871(n+1)]+1`
-/

namespace A070873.P18302309144639691074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070871 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A070873.P18302309144639691074

noncomputable section

/-- A070873: Integers k such that A070871(k) > k.

Offset 1, canonical program `A070873.P18302309144639691074`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070873 (n : ℕ) : ℤ :=
  (A070873.P18302309144639691074.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070873.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070874.P9251368327235790021

`lt[A070871(abs(1-n)+1), n]`
-/

namespace A070874.P9251368327235790021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070871 (|1 - (n : ℤ)| + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A070874.P9251368327235790021

noncomputable section

/-- A070874: A070871(n) < n.

Offset 1, canonical program `A070874.P9251368327235790021`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3873 terms. -/
def A070874 (n : ℕ) : ℤ :=
  (A070874.P9251368327235790021.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3873 terms. -/
def A070874.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070886.P8245477547153296858

`A034870(n)%2`
-/

namespace A070886.P8245477547153296858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A034870 n) 2

end

end A070886.P8245477547153296858

noncomputable section

/-- A070886: Triangle read by rows giving successive states of cellular automaton generated by "Rule 90".

Offset 0, canonical program `A070886.P8245477547153296858`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070886 (n : ℕ) : ℤ :=
  A070886.P8245477547153296858.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070886.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070990.P8890907964988409263

`Δ[A324337(A003188(n+2))]`
-/

namespace A070990.P8890907964988409263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324337 (A003188 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A070990.P8890907964988409263

noncomputable section

/-- A070990: First differences of A002487.

Offset 0, canonical program `A070990.P8890907964988409263`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070990 (n : ℕ) : ℤ :=
  A070990.P8890907964988409263.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070990.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070992.P10139312046146458352

`∑[abs(Δ[A007729(n)])]`
-/

namespace A070992.P10139312046146458352
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007729 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A070992.P10139312046146458352

noncomputable section

/-- A070992: Partial sums of A002487.

Offset 0, canonical program `A070992.P10139312046146458352`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070992 (n : ℕ) : ℤ :=
  A070992.P10139312046146458352.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070992.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071015.P13257150073999607484

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A007729(#)]`
-/

namespace A071015.P13257150073999607484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A007729 k : ℚ)

end

end A071015.P13257150073999607484

noncomputable section

/-- A071015: Inverse binomial transform of A002487.

Offset 1, canonical program `A071015.P13257150073999607484`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 271 terms. -/
def A071015 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A071015.P13257150073999607484.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 271 terms. -/
def A071015.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071036.P11876364306411512199

`A027907(n)%2`
-/

namespace A071036.P11876364306411512199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027907 n) 2

end

end A071036.P11876364306411512199

noncomputable section

/-- A071036: Triangle read by rows giving successive states of cellular automaton generated by "Rule 150" when started with a single ON cell.

Offset 0, canonical program `A071036.P11876364306411512199`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071036 (n : ℕ) : ℤ :=
  A071036.P11876364306411512199.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071036.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071038.P17318321795555523488

`A057427(and(A071797(1+n), A080883(n)))`
-/

namespace A071038.P17318321795555523488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (Int.land (A071797 (1 + n)) (A080883 n)).toNat

end

end A071038.P17318321795555523488

noncomputable section

/-- A071038: Triangle read by rows giving successive states of cellular automaton generated by "Rule 182".

Offset 0, canonical program `A071038.P17318321795555523488`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071038 (n : ℕ) : ℤ :=
  A071038.P17318321795555523488.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071038.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071040.P15735918044442240438

`A071037(A020703(n+1)-1)`
-/

namespace A071040.P15735918044442240438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071037 (A020703 (n + 1) - 1).toNat

end

end A071040.P15735918044442240438

noncomputable section

/-- A071040: Triangle read by rows giving successive states of cellular automaton generated by "Rule 214".

Offset 0, canonical program `A071040.P15735918044442240438`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071040 (n : ℕ) : ℤ :=
  A071040.P15735918044442240438.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071040.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071043.P6466129346200666607

`A060632(n)+A064405(n)+n`
-/

namespace A071043.P6466129346200666607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 n + (A064405 n + (n : ℤ))

end

end A071043.P6466129346200666607

noncomputable section

/-- A071043: Number of 0's in n-th row of triangle in A071029.

Offset 0, canonical program `A071043.P6466129346200666607`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071043 (n : ℕ) : ℤ :=
  A071043.P6466129346200666607.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071043.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071051.P15402444930345305541

`A117973(n)-A036987(n)`
-/

namespace A071051.P15402444930345305541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117973 n - A036987 n

end

end A071051.P15402444930345305541

noncomputable section

/-- A071051: Number of 1's in n-th row of triangle in A071035.

Offset 0, canonical program `A071051.P15402444930345305541`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071051 (n : ℕ) : ℤ :=
  A071051.P15402444930345305541.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071051.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071089.P10721152534759414151

`∑[A000040(n+1)]%A006005(n+1)`
-/

namespace A071089.P10721152534759414151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A006005 (n + 1))

end

end A071089.P10721152534759414151

noncomputable section

/-- A071089: Remainder when sum of first n primes is divided by n-th prime.

Offset 1, canonical program `A071089.P10721152534759414151`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071089 (n : ℕ) : ℤ :=
  A071089.P10721152534759414151.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071089.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071122.P15622955886049296024

`∑[A001370(n+1)]`
-/

namespace A071122.P15622955886049296024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001370 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071122.P15622955886049296024

noncomputable section

/-- A071122: a(n) = a(n-1) + sum of decimal digits of 2^n.

Offset 1, canonical program `A071122.P15622955886049296024`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071122 (n : ℕ) : ℤ :=
  A071122.P15622955886049296024.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071122.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071178.P17375525505785378954

`val(n+1, A006530(2*(n+1)))`
-/

namespace A071178.P17375525505785378954
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) (A006530 (2 * (n + 1))).toNat

end

end A071178.P17375525505785378954

noncomputable section

/-- A071178: Exponent of the largest prime factor of n.

Offset 1, canonical program `A071178.P17375525505785378954`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071178 (n : ℕ) : ℤ :=
  (A071178.P17375525505785378954.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071178.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071328.P1760765987886997828

`A065091(A000720(A000040(n+1)+n))`
-/

namespace A071328.P1760765987886997828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A000720 (A000040 (n + 1) + (n : ℤ)).toNat).toNat

end

end A071328.P1760765987886997828

noncomputable section

/-- A071328: Smallest prime q such that q - prime(n) >= n.

Offset 1, canonical program `A071328.P1760765987886997828`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8818 terms. -/
def A071328 (n : ℕ) : ℤ :=
  A071328.P1760765987886997828.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8818 terms. -/
def A071328.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071329.P14781260848408517520

`A000040(A084294(n+1)+n)`
-/

namespace A071329.P14781260848408517520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A084294 (n + 1) + (n : ℤ)).toNat

end

end A071329.P14781260848408517520

noncomputable section

/-- A071329: Largest prime q such that q - prime(n) <= n.

Offset 1, canonical program `A071329.P14781260848408517520`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9209 terms. -/
def A071329 (n : ℕ) : ℤ :=
  A071329.P14781260848408517520.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9209 terms. -/
def A071329.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071520.P14427511125662410922

`∑[val(A006530(5*(n+1)), 5)]`
-/

namespace A071520.P14427511125662410922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A006530 (5 * (n + 1))).toNat 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071520.P14427511125662410922

noncomputable section

/-- A071520: Number of 5-smooth numbers (A051037) <= n.

Offset 1, canonical program `A071520.P14427511125662410922`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071520 (n : ℕ) : ℤ :=
  (A071520.P14427511125662410922.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071520.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071523.P13389231110135260503

`∑[round(6/A006530(5*(n+1)))]`
-/

namespace A071523.P13389231110135260503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (6 / (A006530 (5 * (n + 1)) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071523.P13389231110135260503

noncomputable section

/-- A071523: Number of 11-smooth numbers <= n.

Offset 1, canonical program `A071523.P13389231110135260503`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071523 (n : ℕ) : ℤ :=
  A071523.P13389231110135260503.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071523.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071532.P3061862216874266517

`∑[2*A072418(1+n)-1]`
-/

namespace A071532.P3061862216874266517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072418 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071532.P3061862216874266517

noncomputable section

/-- A071532: a(n) = (-1) * Sum_{k=1..n} (-1)^floor((3/2)^k).

Offset 1, canonical program `A071532.P3061862216874266517`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071532 (n : ℕ) : ℤ :=
  A071532.P3061862216874266517.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071532.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071557.P9922815785651542708

`eq[A000034(n), A128428(A000007(n)+n)]`
-/

namespace A071557.P9922815785651542708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128428 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A071557.P9922815785651542708

noncomputable section

/-- A071557: Numbers k such that A065876(k) = k^2-k+1.

Offset 1, canonical program `A071557.P9922815785651542708`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1302 terms. -/
def A071557 (n : ℕ) : ℤ :=
  (A071557.P9922815785651542708.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1302 terms. -/
def A071557.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071688.P13269881866704923199

`(A105523(n+1)+A000108(n+1))/2`
-/

namespace A071688.P13269881866704923199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105523 (n + 1) + A000108 (n + 1) : ℚ) / 2

end

end A071688.P13269881866704923199

noncomputable section

/-- A071688: Number of plane trees with even number of leaves.

Offset 1, canonical program `A071688.P13269881866704923199`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071688 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A071688.P13269881866704923199.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071688.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071724.P13075293376280166576

`Δ[A141351(n)]`
-/

namespace A071724.P13075293376280166576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071724.P13075293376280166576

noncomputable section

/-- A071724: a(n) = 3*binomial(2n, n-1)/(n+2), n > 0, with a(0)=1.

Offset 0, canonical program `A071724.P13075293376280166576`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071724 (n : ℕ) : ℤ :=
  A071724.P13075293376280166576.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071724.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071727.P16205519223476338135

`A000245(floor(n-atan(n)))+A000108(n+1)`
-/

namespace A071727.P16205519223476338135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat + A000108 (n + 1)

end

end A071727.P16205519223476338135

noncomputable section

/-- A071727: Expansion of (1+x^3*C)*C^2, where C = (1-(1-4*x)^(1/2))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A071727.P16205519223476338135`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071727 (n : ℕ) : ℤ :=
  A071727.P16205519223476338135.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071727.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071737.P12356561809484092700

`A002057(n)+A000588(n)`
-/

namespace A071737.P12356561809484092700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002057 n + A000588 n

end

end A071737.P12356561809484092700

noncomputable section

/-- A071737: Expansion of (1+x^3*C^3)*C^4, where C = (1-(1-4*x)^(1/2))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A071737.P12356561809484092700`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A071737 (n : ℕ) : ℤ :=
  A071737.P12356561809484092700.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A071737.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071738.P7757935969038714407

`abs(Δ[A000245(abs(1-n))])`
-/

namespace A071738.P7757935969038714407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A071738.P7757935969038714407

noncomputable section

/-- A071738: Expansion of (1+x^3*C^4)*C, where C = (1-(1-4*x)^(1/2))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A071738.P7757935969038714407`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071738 (n : ℕ) : ℤ :=
  A071738.P7757935969038714407.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071738.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071747.P6075367170518634950

`A071731(A289207(1+n))+A000245(n)`
-/

namespace A071747.P6075367170518634950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071731 (A289207 (1 + n)).toNat + A000245 n

end

end A071747.P6075367170518634950

noncomputable section

/-- A071747: Expansion of (1+x^4*C^2)*C^2, where C = (1-(1-4*x)^(1/2))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A071747.P6075367170518634950`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071747 (n : ℕ) : ℤ :=
  A071747.P6075367170518634950.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A071747.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071753.P30936712519136142

`A002057(n)+A000588(abs(1-n))`
-/

namespace A071753.P30936712519136142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002057 n + A000588 |1 - (n : ℤ)|.toNat

end

end A071753.P30936712519136142

noncomputable section

/-- A071753: Expansion of (1+x^4*C^3)*C^4, where C = (1-(1-4*x)^(1/2))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A071753.P30936712519136142`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A071753 (n : ℕ) : ℤ :=
  A071753.P30936712519136142.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A071753.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071821.P18435798428974889159

`eq[0, and(2, A006530(n+2))]+2`
-/

namespace A071821.P18435798428974889159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A006530 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A071821.P18435798428974889159

noncomputable section

/-- A071821: Numbers whose largest prime factor is of the form 4k+1.

Offset 1, canonical program `A071821.P18435798428974889159`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071821 (n : ℕ) : ℤ :=
  (A071821.P18435798428974889159.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071821.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071822.P8017411963502594382

`lt[2, A006530(1+n)%4]+1`
-/

namespace A071822.P8017411963502594382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (1 + n)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A071822.P8017411963502594382

noncomputable section

/-- A071822: Numbers whose largest prime factor is of the form 4k+3.

Offset 1, canonical program `A071822.P8017411963502594382`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071822 (n : ℕ) : ℤ :=
  (A071822.P8017411963502594382.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071822.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071823.P9374140248912975097

`∑[4%(A006530(n+1)%4)]`
-/

namespace A071823.P9374140248912975097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 4 (Int.tmod (A006530 (n + 1)) 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071823.P9374140248912975097

noncomputable section

/-- A071823: Number of numbers x <= n with largest prime factor of the form 4k+3.

Offset 1, canonical program `A071823.P9374140248912975097`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071823 (n : ℕ) : ℤ :=
  A071823.P9374140248912975097.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071823.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071834.P10650818885645563854

`eq[A006530(A000203(n+2)), A006530(n+2)]+2`
-/

namespace A071834.P10650818885645563854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000203 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A071834.P10650818885645563854

noncomputable section

/-- A071834: Numbers k > 1 such that k and sigma(k) have the same largest prime factor.

Offset 1, canonical program `A071834.P10650818885645563854`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A071834 (n : ℕ) : ℤ :=
  (A071834.P10650818885645563854.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A071834.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071849.P6031364836765928747

`lt[A038605(n+1), A000120(n+1)]+1`
-/

namespace A071849.P6031364836765928747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A071849.P6031364836765928747

noncomputable section

/-- A071849: Numbers k such that A245788(k) > prime(k).

Offset 1, canonical program `A071849.P6031364836765928747`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 371 terms. -/
def A071849 (n : ℕ) : ℤ :=
  (A071849.P6031364836765928747.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 371 terms. -/
def A071849.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071868.P4330058732517651371

`∑[A295405(n+1)]`
-/

namespace A071868.P4330058732517651371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295405 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071868.P4330058732517651371

noncomputable section

/-- A071868: Number of integers k (1 <= k <= n) such that k^2+1 is prime.

Offset 1, canonical program `A071868.P4330058732517651371`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071868 (n : ℕ) : ℤ :=
  A071868.P4330058732517651371.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071868.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071911.P14894144207853448793

`eq[0, A071412(n)]`
-/

namespace A071911.P14894144207853448793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071412 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A071911.P14894144207853448793

noncomputable section

/-- A071911: Numbers m such that Stern's diatomic A002487(m) is divisible by 3.

Offset 0, canonical program `A071911.P14894144207853448793`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2519 terms. -/
def A071911 (n : ℕ) : ℤ :=
  (A071911.P14894144207853448793.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2519 terms. -/
def A071911.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071960.P16235659411092393557

`A064778(n+1)-(n+1)`
-/

namespace A071960.P16235659411092393557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064778 (n + 1) - (n + 1 : ℤ)

end

end A071960.P16235659411092393557

noncomputable section

/-- A071960: Largest k >= 0 such that Product_{i=0..k} (n+i) divides n!.

Offset 1, canonical program `A071960.P16235659411092393557`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A064778, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A071960 (n : ℕ) : ℤ :=
  A071960.P16235659411092393557.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A064778, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A071960.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A072004.P1142489555843543606

`∑[A066872(n+1)-1]%A000040(n+1)`
-/

namespace A072004.P1142489555843543606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000040 (n + 1))

end

end A072004.P1142489555843543606

noncomputable section

/-- A072004: Remainder when sum of squares of first n primes is divided by n-th prime.

Offset 1, canonical program `A072004.P1142489555843543606`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072004 (n : ℕ) : ℤ :=
  A072004.P1142489555843543606.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072004.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072099.P2383424264983803229

`comp[comp[comp[A059929(n)*(n+1)]*(n+1)]*(n+1)]`
-/

namespace A072099.P2383424264983803229
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059929 n * (n + 1 : ℤ)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n * (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A072099.P2383424264983803229

noncomputable section

/-- A072099: First term = 1 and, for each n > 1, n*a(n) does not appear.

Offset 1, canonical program `A072099.P2383424264983803229`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072099 (n : ℕ) : ℤ :=
  (A072099.P2383424264983803229.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072099.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072358.P17985313231785458440

`A060431(n+1)-A013928(n+2)`
-/

namespace A072358.P17985313231785458440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060431 (n + 1) - A013928 (n + 2)

end

end A072358.P17985313231785458440

noncomputable section

/-- A072358: Number of cubefree numbers <= n which are not squarefree.

Offset 1, canonical program `A072358.P17985313231785458440`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060431, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072358 (n : ℕ) : ℤ :=
  A072358.P17985313231785458440.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060431, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072358.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A072411.P16309498336684899128

`lcm(A067029(n+1), a(A028234(n+1)-1))` with `a(0)=1, a(1)=1`
-/

namespace A072411.P16309498336684899128
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.lcm (A067029 (n + 1)) (a (A028234 (n + 1) - 1).toNat : ℤ)

end

end A072411.P16309498336684899128

noncomputable section

/-- A072411: LCM of exponents in prime factorization of n, a(1) = 1.

Offset 1, canonical program `A072411.P16309498336684899128`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072411 (n : ℕ) : ℤ :=
  (A072411.P16309498336684899128.a (n - 1) : ℤ)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072411.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A072472.P5586795968839512150

`A058077(n+1)*A001223(n+1)!`
-/

namespace A072472.P5586795968839512150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058077 (n + 1) * (Nat.factorial (A001223 (n + 1)).toNat : ℤ)

end

end A072472.P5586795968839512150

noncomputable section

/-- A072472: a(n) = product of numbers from prime(n)+1 up to prime(n+1), where prime(n) is the n-th prime.

Offset 1, canonical program `A072472.P5586795968839512150`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A072472 (n : ℕ) : ℤ :=
  A072472.P5586795968839512150.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A072472.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072492.P5866814603808169309

`eq[3, A072491(n)]`
-/

namespace A072492.P5866814603808169309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072491 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072492.P5866814603808169309

noncomputable section

/-- A072492: Values of n for which A072491(n)=3.

Offset 1, canonical program `A072492.P5866814603808169309`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3398 terms. -/
def A072492 (n : ℕ) : ℤ :=
  (A072492.P5866814603808169309.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3398 terms. -/
def A072492.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072505.P18295242131725328516

`(1+n)/A072504(n+1)`
-/

namespace A072505.P18295242131725328516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A072504 (n + 1) : ℚ)

end

end A072505.P18295242131725328516

noncomputable section

/-- A072505: a(n) = n / (LCM of divisors of n which are <= sqrt(n)).

Offset 1, canonical program `A072505.P18295242131725328516`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072505 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A072505.P18295242131725328516.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072505.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072566.P2708539642026713051

`eq[n%10, A105853(round(sqrt(n²+1)))]`
-/

namespace A072566.P2708539642026713051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105853 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072566.P2708539642026713051

noncomputable section

/-- A072566: Numbers n such that n and sigma(n) end with the same digit in base 10.

Offset 1, canonical program `A072566.P2708539642026713051`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1991 terms. -/
def A072566 (n : ℕ) : ℤ :=
  (A072566.P2708539642026713051.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1991 terms. -/
def A072566.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072669.P12110075394284509004

`p?[A001043(n+1)-1]`
-/

namespace A072669.P12110075394284509004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A072669.P12110075394284509004

noncomputable section

/-- A072669: Primes of the form prime(x) + prime(x+1) - 1.

Offset 1, canonical program `A072669.P12110075394284509004`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2255 terms. -/
def A072669 (n : ℕ) : ℤ :=
  A072669.P12110075394284509004.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2255 terms. -/
def A072669.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072750.P16747336251769938651

`∑[val(A005117(1+n), 7)]`
-/

namespace A072750.P16747336251769938651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A005117 (1 + n)).toNat 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072750.P16747336251769938651

noncomputable section

/-- A072750: Counting factor 7 in the first n squarefree numbers.

Offset 1, canonical program `A072750.P16747336251769938651`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072750 (n : ℕ) : ℤ :=
  (A072750.P16747336251769938651.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072750.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072784.P5332734002055257402

`A072783(2*(row(n)-col(n)+1)-1+n)`
-/

namespace A072784.P5332734002055257402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072783 (2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1 + (n : ℤ)).toNat

end

end A072784.P5332734002055257402

noncomputable section

/-- A072784: Differences between A072741 and A072737.

Offset 0, canonical program `A072784.P5332734002055257402`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9730 terms. -/
def A072784 (n : ℕ) : ℤ :=
  A072784.P5332734002055257402.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9730 terms. -/
def A072784.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072795.P2013222351577719000

`n+A000108(A072643(n))`
-/

namespace A072795.P2013222351577719000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A000108 (A072643 n).toNat

end

end A072795.P2013222351577719000

noncomputable section

/-- A072795: A014486-indices of the plane binary trees AND plane general trees whose left subtree is just a stick: \. thus corresponding to the parenthesizations whose first element (of the top-level list) is an empty parenthesization: ().

Offset 0, canonical program `A072795.P2013222351577719000`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072643, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072795 (n : ℕ) : ℤ :=
  A072795.P2013222351577719000.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072643, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072795.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A072806.P3541746247059658521

`A007091(A007528(n+1))`
-/

namespace A072806.P3541746247059658521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 (A007528 (n + 1)).toNat

end

end A072806.P3541746247059658521

noncomputable section

/-- A072806: Primes of the form 6k+5 written in base 5.

Offset 1, canonical program `A072806.P3541746247059658521`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072806 (n : ℕ) : ℤ :=
  A072806.P3541746247059658521.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072806.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A072864.P3508202772093935921

`lt[(A049060(n+1)%3)², 1]+1`
-/

namespace A072864.P3508202772093935921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049060 (n + 1)) 3 ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A072864.P3508202772093935921

noncomputable section

/-- A072864: Numbers m such that the smallest k dividing sigma(k*m^2) is equal to 3.

Offset 1, canonical program `A072864.P3508202772093935921`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072864 (n : ℕ) : ℤ :=
  (A072864.P3508202772093935921.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072864.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072994.P17924656576761691658

`gcd(∏{p}[n+1, (n+1)/#], A003557((n+1)*∏{p}[n+1, #-1]))`
-/

namespace A072994.P17924656576761691658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (n + 1 : ℚ) / (p : ℚ))) (A003557 ((n + 1 : ℤ) * (∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1))).toNat)

end

end A072994.P17924656576761691658

noncomputable section

/-- A072994: Number of solutions to x^n==1 (mod n), 1<=x<=n.

Offset 1, canonical program `A072994.P17924656576761691658`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A072994 (n : ℕ) : ℤ :=
  (A072994.P17924656576761691658.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A072994.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073060.P13535257895090415411

`A000265(A098350(1+n))`
-/

namespace A073060.P13535257895090415411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A098350 (1 + n)).toNat

end

end A073060.P13535257895090415411

noncomputable section

/-- A073060: Multiplication table for 1 and odd primes, read by antidiagonals.

Offset 0, canonical program `A073060.P13535257895090415411`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8318 terms. -/
def A073060 (n : ℕ) : ℤ :=
  A073060.P13535257895090415411.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8318 terms. -/
def A073060.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073094.P6042488046944227531

`A008458(A120880(n+1))%10`
-/

namespace A073094.P6042488046944227531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008458 (A120880 (n + 1)).toNat) 10

end

end A073094.P6042488046944227531

noncomputable section

/-- A073094: Final digit of C(2k,k) when not equal to zero.

Offset 1, canonical program `A073094.P6042488046944227531`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073094 (n : ℕ) : ℤ :=
  A073094.P6042488046944227531.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073094.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073122.P3306057294327154330

`A003188(2*(n+1)-1+A038189(n+1))`
-/

namespace A073122.P3306057294327154330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 ((2 * (n + 1) : ℤ) - 1 + A038189 (n + 1)).toNat

end

end A073122.P3306057294327154330

noncomputable section

/-- A073122: Minimal reversing binary representation of n. Converting sum of powers of 2 in binary representation of a(n) to alternating sum gives n. See A072339.

Offset 1, canonical program `A073122.P3306057294327154330`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A038189, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A073122 (n : ℕ) : ℤ :=
  A073122.P3306057294327154330.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A038189, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A073122.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A073170.P2641425171227108068

`A006005(A028310(n))-A028310(n)`
-/

namespace A073170.P2641425171227108068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A028310 n).toNat - A028310 n

end

end A073170.P2641425171227108068

noncomputable section

/-- A073170: a(1) = a(2) = 0; for n>2, a(n) = prime(n-1)-n+1.

Offset 1, canonical program `A073170.P2641425171227108068`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073170 (n : ℕ) : ℤ :=
  A073170.P2641425171227108068.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073170.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073217.P2646747774313223643

`A055237(n)/2`
-/

namespace A073217.P2646747774313223643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055237 n : ℚ) / 2

end

end A073217.P2646747774313223643

noncomputable section

/-- A073217: The terms of A055237 (sums of two powers of 5) divided by 2.

Offset 1, canonical program `A073217.P2646747774313223643`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073217 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A073217.P2646747774313223643.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073217.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073425.P16090834454582596920

`fp[A014689(n+1)]`
-/

namespace A073425.P16090834454582596920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A073425.P16090834454582596920

noncomputable section

/-- A073425: a(0)=0; for n>0, a(n) = number of primes not exceeding n-th composite number.

Offset 0, canonical program `A073425.P16090834454582596920`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073425 (n : ℕ) : ℤ :=
  (A073425.P16090834454582596920.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073425.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073436.P8087299610922135796

`fo[A065134(n+2)]+2`
-/

namespace A073436.P8087299610922135796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065134 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A073436.P8087299610922135796

noncomputable section

/-- A073436: Smallest k such that k mod pi(k) = n.

Offset 0, canonical program `A073436.P8087299610922135796`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1059 terms. -/
def A073436 (n : ℕ) : ℤ :=
  (A073436.P8087299610922135796.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1059 terms. -/
def A073436.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073480.P5626993982217212783

`A024167(A004736(1+n))*A074909(n)`
-/

namespace A073480.P5626993982217212783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024167 (A004736 (1 + n)).toNat * A074909 n

end

end A073480.P5626993982217212783

noncomputable section

/-- A073480: Triangle T(n,k) read by rows, where e.g.f. for T(n,k) is exp(x*y)*log(1+x)/(1-x).

Offset 1, canonical program `A073480.P5626993982217212783`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. -/
def A073480 (n : ℕ) : ℤ :=
  A073480.P5626993982217212783.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. -/
def A073480.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073610.P16501807152357471454

`A117929(n+1)+A061358(n+1)`
-/

namespace A073610.P16501807152357471454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117929 (n + 1) + A061358 (n + 1)

end

end A073610.P16501807152357471454

noncomputable section

/-- A073610: Number of primes of the form n-p where p is a prime.

Offset 1, canonical program `A073610.P16501807152357471454`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073610 (n : ℕ) : ℤ :=
  A073610.P16501807152357471454.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073610.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073634.P4211867318675923450

`eq[0, A072418(n+1)]+1`
-/

namespace A073634.P4211867318675923450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072418 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A073634.P4211867318675923450

noncomputable section

/-- A073634: Numbers k such that floor((3/2)^k) = A002379(k) is even.

Offset 1, canonical program `A073634.P4211867318675923450`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4930 terms. -/
def A073634 (n : ℕ) : ℤ :=
  (A073634.P4211867318675923450.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4930 terms. -/
def A073634.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073721.P5082412934630916663

`eq[0, A072548(n+2)]+2`
-/

namespace A073721.P5082412934630916663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072548 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A073721.P5082412934630916663

noncomputable section

/-- A073721: Numbers k such that PrimePi(k) divides sigma(k).

Offset 1, canonical program `A073721.P5082412934630916663`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. -/
def A073721 (n : ℕ) : ℤ :=
  (A073721.P5082412934630916663.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. -/
def A073721.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073722.P8158488118866232727

`fo[A072548(n+2)]+2`
-/

namespace A073722.P8158488118866232727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072548 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A073722.P8158488118866232727

noncomputable section

/-- A073722: Least k such that sigma(k) mod primepi(k) = n or zero if no such number exists.

Offset 0, canonical program `A073722.P8158488118866232727`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 493 terms. -/
def A073722 (n : ℕ) : ℤ :=
  (A073722.P8158488118866232727.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 493 terms. -/
def A073722.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073798.P9052725351204481887

`record[(n+1)*(2-A000120(A000720(n+1)))]`
-/

namespace A073798.P9052725351204481887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (2 - A000120 (A000720 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A073798.P9052725351204481887

noncomputable section

/-- A073798: pi(n) is a power of 2, where pi(n) = A000720(n) is the number of primes <= n.

Offset 1, canonical program `A073798.P9052725351204481887`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A073798 (n : ℕ) : ℤ :=
  A073798.P9052725351204481887.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A073798.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073941.P12942140264252596633

`A005428(abs(1-n))`
-/

namespace A073941.P12942140264252596633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005428 |1 - (n : ℤ)|.toNat

end

end A073941.P12942140264252596633

noncomputable section

/-- A073941: a(n) = ceiling((Sum_{k=1..n-1} a(k)) / 2) for n >= 2 starting with a(1) = 1.

Offset 1, canonical program `A073941.P12942140264252596633`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A081848, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A073941 (n : ℕ) : ℤ :=
  A073941.P12942140264252596633.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A081848, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A073941.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A073997.P16321011038135039873

`A073996(1+n)+A009116(n)²`
-/

namespace A073997.P16321011038135039873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073996 (1 + n) + A009116 n ^ 2

end

end A073997.P16321011038135039873

noncomputable section

/-- A073997: Number of strings of length n over GF(4) with trace 1 and subtrace 0.

Offset 1, canonical program `A073997.P16321011038135039873`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A073997 (n : ℕ) : ℤ :=
  A073997.P16321011038135039873.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A073997.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073998.P11450592610005905872

`A073996(1+n)+A009545(n)²`
-/

namespace A073998.P11450592610005905872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073996 (1 + n) + A009545 n ^ 2

end

end A073998.P11450592610005905872

noncomputable section

/-- A073998: Number of strings of length n over GF(4) with trace 1 and subtrace 1.

Offset 1, canonical program `A073998.P11450592610005905872`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A073998 (n : ℕ) : ℤ :=
  A073998.P11450592610005905872.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A073998.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074039.P2969745360173369401

`A071538(n+1)*A353463(n+1)`
-/

namespace A074039.P2969745360173369401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071538 (n + 1) * A353463 (n + 1)

end

end A074039.P2969745360173369401

noncomputable section

/-- A074039: If (n, n+2) is the k-th twin prime pair then k else 0.

Offset 1, canonical program `A074039.P2969745360173369401`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074039 (n : ℕ) : ℤ :=
  A074039.P2969745360173369401.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074039.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074133.P15112670593807680285

`A074132(n+1)/(n+1)`
-/

namespace A074133.P15112670593807680285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074132 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A074133.P15112670593807680285

noncomputable section

/-- A074133: Average of the n-th group, if positive integers are rearranged in groups of k=1,2,3,... numbers whose sum is a multiple of k.

Offset 1, canonical program `A074133.P15112670593807680285`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A074132, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074133 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A074133.P15112670593807680285.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A074132, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074133.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A074215.P17773777392216354699

`eq[1, A104714(n)]`
-/

namespace A074215.P17773777392216354699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104714 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A074215.P17773777392216354699

noncomputable section

/-- A074215: Numbers m such that m and F(m) are relatively prime, where F(m) denotes the m-th Fibonacci number.

Offset 1, canonical program `A074215.P17773777392216354699`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074215 (n : ℕ) : ℤ :=
  (A074215.P17773777392216354699.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074215.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074239.P10372282783249740960

`∑[A175217(1+n)%2]`
-/

namespace A074239.P10372282783249740960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175217 (1 + n)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A074239.P10372282783249740960

noncomputable section

/-- A074239: Related to cumulative number of non-twin primes.

Offset 0, canonical program `A074239.P10372282783249740960`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074239 (n : ℕ) : ℤ :=
  A074239.P10372282783249740960.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074239.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074272.P2237299919690783226

`∑[A000002(1+n)*(-1)^n]`
-/

namespace A074272.P2237299919690783226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (1 + n) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A074272.P2237299919690783226

noncomputable section

/-- A074272: Partial alternating sums of the Kolakoski sequence A000002.

Offset 1, canonical program `A074272.P2237299919690783226`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074272 (n : ℕ) : ℤ :=
  A074272.P2237299919690783226.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074272.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074278.P1830901965938384071

`A022304(3*n)+4`
-/

namespace A074278.P1830901965938384071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022304 (3 * n) + 4

end

end A074278.P1830901965938384071

noncomputable section

/-- A074278: Positions in the Kolakoski sequence A000002 when there are a multiple of 3 1's and the current term is 1.

Offset 1, canonical program `A074278.P1830901965938384071`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3334 terms. -/
def A074278 (n : ℕ) : ℤ :=
  A074278.P1830901965938384071.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3334 terms. -/
def A074278.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074284.P8798168223946653568

`A074285(1+n)-∑[n+1]`
-/

namespace A074284.P8798168223946653568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074285 (1 + n) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A074284.P8798168223946653568

noncomputable section

/-- A074284: Sum of the aliquot divisors of n-th triangular number.

Offset 1, canonical program `A074284.P8798168223946653568`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074284 (n : ℕ) : ℤ :=
  A074284.P8798168223946653568.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074284.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074288.P1758704794177748201

`∑[A000002(1+n)]*A000002(n+1)`
-/

namespace A074288.P1758704794177748201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000002 (n + 1)

end

end A074288.P1758704794177748201

noncomputable section

/-- A074288: n-th term of the Kolakoski sequence (A000002) multiplied by the n-th partial sum.

Offset 1, canonical program `A074288.P1758704794177748201`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074288 (n : ℕ) : ℤ :=
  A074288.P1758704794177748201.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074288.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074291.P12773255083296410343

`eq[A000002(n+1), A014681(a(n-1))]+1` with `a(0)=1`
-/

namespace A074291.P12773255083296410343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A014681 (f2 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A074291.P12773255083296410343

noncomputable section

/-- A074291: Positions in the Kolakoski sequence where A000002(n) is 1 if n is odd, or 2 if n is even.

Offset 1, canonical program `A074291.P12773255083296410343`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5249 terms. -/
def A074291 (n : ℕ) : ℤ :=
  (A074291.P12773255083296410343.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5249 terms. -/
def A074291.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074397.P4411598894116957558

`A085341(n+1)-A010051(∑{d}[n+1, #])`
-/

namespace A074397.P4411598894116957558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085341 (n + 1) - A010051 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A074397.P4411598894116957558

noncomputable section

/-- A074397: Number of primes between sigma(n) and n exclusive.

Offset 1, canonical program `A074397.P4411598894116957558`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074397 (n : ℕ) : ℤ :=
  A074397.P4411598894116957558.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074397.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074592.P1810100295234526989

`A020639(A024619(n+1))`
-/

namespace A074592.P1810100295234526989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A024619 (n + 1)).toNat

end

end A074592.P1810100295234526989

noncomputable section

/-- A074592: Smallest prime factors of numbers that are not prime powers.

Offset 1, canonical program `A074592.P1810100295234526989`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074592 (n : ℕ) : ℤ :=
  A074592.P1810100295234526989.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074592.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A074593.P13854002765739044957

`A006530(A024619(n+1))`
-/

namespace A074593.P13854002765739044957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A024619 (n + 1)).toNat

end

end A074593.P13854002765739044957

noncomputable section

/-- A074593: Largest prime factors of numbers that are not prime powers.

Offset 1, canonical program `A074593.P13854002765739044957`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074593 (n : ℕ) : ℤ :=
  A074593.P13854002765739044957.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074593.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A074594.P12974540694644133885

`A001221(A024619(n+1))`
-/

namespace A074594.P12974540694644133885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A024619 (n + 1)).toNat

end

end A074594.P12974540694644133885

noncomputable section

/-- A074594: Number of distinct prime factors of numbers that are not prime powers.

Offset 1, canonical program `A074594.P12974540694644133885`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074594 (n : ℕ) : ℤ :=
  A074594.P12974540694644133885.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074594.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A074595.P16093768430276289458

`A001222(A024619(n+1))`
-/

namespace A074595.P16093768430276289458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A024619 (n + 1)).toNat

end

end A074595.P16093768430276289458

noncomputable section

/-- A074595: Number of prime factors of numbers that are not prime powers (with multiplicity).

Offset 1, canonical program `A074595.P16093768430276289458`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074595 (n : ℕ) : ℤ :=
  A074595.P16093768430276289458.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024619, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A074595.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A074691.P2345954875371412393

`A000045(eq[-1, A174340(n+2)]+2)`
-/

namespace A074691.P2345954875371412393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174340 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2)

end

end A074691.P2345954875371412393

noncomputable section

/-- A074691: Squarefree Fibonacci numbers with odd number of prime factors.

Offset 1, canonical program `A074691.P2345954875371412393`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. -/
def A074691 (n : ℕ) : ℤ :=
  A074691.P2345954875371412393.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. -/
def A074691.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074739.P18192311805243285731

`lt[atan(A014283(n)), A001221(n+1)]+1`
-/

namespace A074739.P18192311805243285731
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A014283 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n + 1

end

end A074739.P18192311805243285731

noncomputable section

/-- A074739: Numbers n such that omega(n) > log(log(n)).

Offset 1, canonical program `A074739.P18192311805243285731`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 378 terms. -/
def A074739 (n : ℕ) : ℤ :=
  (A074739.P18192311805243285731.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 378 terms. -/
def A074739.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074745.P10112133334514755710

`∑[A006094(1+n)]`
-/

namespace A074745.P10112133334514755710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A074745.P10112133334514755710

noncomputable section

/-- A074745: a(n) = sum_{k=1..n} prime(k)*prime(k+1).

Offset 1, canonical program `A074745.P10112133334514755710`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074745 (n : ℕ) : ℤ :=
  A074745.P10112133334514755710.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074745.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074885.P10859054931784140249

`eq[A000196(n), A085263(n+1)]+1`
-/

namespace A074885.P10859054931784140249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085263 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A074885.P10859054931784140249

noncomputable section

/-- A074885: Numbers not of the form x^2 + M*y^2 for integers x > 0, y > 1, M > 0.

Offset 1, canonical program `A074885.P10859054931784140249`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A074885 (n : ℕ) : ℤ :=
  (A074885.P10859054931784140249.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A074885.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074938.P8165084182293525932

`or(1, A081601(1+n))`
-/

namespace A074938.P8165084182293525932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A081601 (1 + n))

end

end A074938.P8165084182293525932

noncomputable section

/-- A074938: Odd numbers such that base 3 representation contains no 2.

Offset 0, canonical program `A074938.P8165084182293525932`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074938 (n : ℕ) : ℤ :=
  A074938.P8165084182293525932.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A074938.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A075061.P6005277005558474816

`A003418(∑[A010054(n)])+A002260(n+1)`
-/

namespace A075061.P6005277005558474816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A002260 (n + 1)

end

end A075061.P6005277005558474816

noncomputable section

/-- A075061: Triangle in A075059 read by rows.

Offset 1, canonical program `A075061.P6005277005558474816`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075061 (n : ℕ) : ℤ :=
  A075061.P6005277005558474816.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A075061.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043397.P4464241023056186748

`eq[1, A268643(A307913(n+1))]`
-/

namespace A043397.P4464241023056186748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 (A307913 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043397.P4464241023056186748

noncomputable section

/-- A043397: Numbers whose base-7 representation contains exactly one 1.

Offset 1, canonical program `A043397.P4464241023056186748`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 865 terms. -/
def A043397 (n : ℕ) : ℤ :=
  (A043397.P4464241023056186748.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 865 terms. -/
def A043397.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043398.P15921891173828809090

`eq[2, A268643(A307913(n+1))]`
-/

namespace A043398.P15921891173828809090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 (A307913 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043398.P15921891173828809090

noncomputable section

/-- A043398: Numbers whose base-7 representation contains exactly two 1's.

Offset 1, canonical program `A043398.P15921891173828809090`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A043398 (n : ℕ) : ℤ :=
  (A043398.P15921891173828809090.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A043398.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043401.P1017218747689233538

`eq[1, A316863(A307913(n+1))]`
-/

namespace A043401.P1017218747689233538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 (A307913 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043401.P1017218747689233538

noncomputable section

/-- A043401: Numbers whose base-7 representation contains exactly one 2.

Offset 1, canonical program `A043401.P1017218747689233538`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 864 terms. -/
def A043401 (n : ℕ) : ℤ :=
  (A043401.P1017218747689233538.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 864 terms. -/
def A043401.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043402.P12936859337194893635

`eq[2, A316863(A307913(n+1))]`
-/

namespace A043402.P12936859337194893635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 (A307913 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043402.P12936859337194893635

noncomputable section

/-- A043402: Numbers whose base-7 representation contains exactly two 2's.

Offset 1, canonical program `A043402.P12936859337194893635`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A043402 (n : ℕ) : ℤ :=
  (A043402.P12936859337194893635.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A043402.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043405.P3940090914086261640

`eq[1, A316865(A307913(1+n))]`
-/

namespace A043405.P3940090914086261640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316865 (A307913 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043405.P3940090914086261640

noncomputable section

/-- A043405: Numbers whose base-7 representation contains exactly one 3.

Offset 1, canonical program `A043405.P3940090914086261640`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 864 terms. -/
def A043405 (n : ℕ) : ℤ :=
  (A043405.P3940090914086261640.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 864 terms. -/
def A043405.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043406.P15114839911339223726

`eq[2, A316865(A307913(n+1))]`
-/

namespace A043406.P15114839911339223726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316865 (A307913 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043406.P15114839911339223726

noncomputable section

/-- A043406: Numbers whose base-7 representation contains exactly two 3's.

Offset 1, canonical program `A043406.P15114839911339223726`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A043406 (n : ℕ) : ℤ :=
  (A043406.P15114839911339223726.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. -/
def A043406.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043425.P287478253499645469

`eq[1, A268643(A007094(n))]`
-/

namespace A043425.P287478253499645469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043425.P287478253499645469

noncomputable section

/-- A043425: Numbers having one 1 in base 8.

Offset 1, canonical program `A043425.P287478253499645469`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1373 terms. -/
def A043425 (n : ℕ) : ℤ :=
  (A043425.P287478253499645469.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1373 terms. -/
def A043425.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043429.P14873849050402735361

`eq[1, A316863(A007094(n))]`
-/

namespace A043429.P14873849050402735361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043429.P14873849050402735361

noncomputable section

/-- A043429: Numbers having one 2 in base 8.

Offset 1, canonical program `A043429.P14873849050402735361`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. -/
def A043429 (n : ℕ) : ℤ :=
  (A043429.P14873849050402735361.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. -/
def A043429.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043434.P9059207754723185637

`eq[2, A316864(A007094(n))]`
-/

namespace A043434.P9059207754723185637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316864 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043434.P9059207754723185637

noncomputable section

/-- A043434: Numbers having two 3's in base 8.

Offset 1, canonical program `A043434.P9059207754723185637`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 294 terms. -/
def A043434 (n : ℕ) : ℤ :=
  (A043434.P9059207754723185637.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 294 terms. -/
def A043434.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043437.P12782922583909026684

`eq[1, A316865(A007094(n))]`
-/

namespace A043437.P12782922583909026684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316865 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043437.P12782922583909026684

noncomputable section

/-- A043437: Numbers having one 4 in base 8.

Offset 1, canonical program `A043437.P12782922583909026684`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. -/
def A043437 (n : ℕ) : ℤ :=
  (A043437.P12782922583909026684.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. -/
def A043437.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043441.P6379859131163105572

`eq[1, A316866(A007094(n))]`
-/

namespace A043441.P6379859131163105572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316866 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043441.P6379859131163105572

noncomputable section

/-- A043441: Numbers having one 5 in base 8.

Offset 1, canonical program `A043441.P6379859131163105572`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. -/
def A043441 (n : ℕ) : ℤ :=
  (A043441.P6379859131163105572.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. -/
def A043441.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043445.P5603443380075508067

`eq[1, A316867(A007094(n))]`
-/

namespace A043445.P5603443380075508067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316867 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043445.P5603443380075508067

noncomputable section

/-- A043445: Numbers having exactly one 6 in base 8.

Offset 1, canonical program `A043445.P5603443380075508067`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. -/
def A043445 (n : ℕ) : ℤ :=
  (A043445.P5603443380075508067.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. -/
def A043445.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043450.P5047331127486138788

`eq[2, A102679(A007094(n))]`
-/

namespace A043450.P5047331127486138788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102679 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043450.P5047331127486138788

noncomputable section

/-- A043450: Numbers having two 7's in base 8.

Offset 1, canonical program `A043450.P5047331127486138788`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 294 terms. -/
def A043450 (n : ℕ) : ℤ :=
  (A043450.P5047331127486138788.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 294 terms. -/
def A043450.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043453.P3959600562205998710

`eq[A055641(A007095(n)), A057427(n)]`
-/

namespace A043453.P3959600562205998710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A007095 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A043453.P3959600562205998710

noncomputable section

/-- A043453: Numbers having one 0 in base 9.

Offset 1, canonical program `A043453.P3959600562205998710`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1672 terms. -/
def A043453 (n : ℕ) : ℤ :=
  (A043453.P3959600562205998710.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1672 terms. -/
def A043453.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043461.P1621489977276865932

`eq[1, A316863(A007095(n))]`
-/

namespace A043461.P1621489977276865932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043461.P1621489977276865932

noncomputable section

/-- A043461: Numbers having one 2 in base 9.

Offset 1, canonical program `A043461.P1621489977276865932`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043461 (n : ℕ) : ℤ :=
  (A043461.P1621489977276865932.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043461.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043465.P14963959529362856022

`eq[1, A316864(A007095(n))]`
-/

namespace A043465.P14963959529362856022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316864 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043465.P14963959529362856022

noncomputable section

/-- A043465: Numbers having one 3 in base 9.

Offset 1, canonical program `A043465.P14963959529362856022`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043465 (n : ℕ) : ℤ :=
  (A043465.P14963959529362856022.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043465.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043466.P4392991474352702089

`eq[2, A316864(A007095(n))]`
-/

namespace A043466.P4392991474352702089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316864 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043466.P4392991474352702089

noncomputable section

/-- A043466: Numbers having two 3's in base 9.

Offset 1, canonical program `A043466.P4392991474352702089`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 384 terms. -/
def A043466 (n : ℕ) : ℤ :=
  (A043466.P4392991474352702089.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 384 terms. -/
def A043466.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043469.P1102294554062349445

`eq[1, A316865(A007095(n))]`
-/

namespace A043469.P1102294554062349445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316865 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043469.P1102294554062349445

noncomputable section

/-- A043469: Numbers having one 4 in base 9.

Offset 1, canonical program `A043469.P1102294554062349445`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043469 (n : ℕ) : ℤ :=
  (A043469.P1102294554062349445.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043469.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043473.P2283782173635327789

`eq[1, A316866(A007095(n))]`
-/

namespace A043473.P2283782173635327789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316866 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043473.P2283782173635327789

noncomputable section

/-- A043473: Numbers having exactly one 5 in base 9.

Offset 1, canonical program `A043473.P2283782173635327789`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043473 (n : ℕ) : ℤ :=
  (A043473.P2283782173635327789.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043473.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043481.P16324422325216548464

`eq[1, A316868(A007095(n))]`
-/

namespace A043481.P16324422325216548464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316868 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043481.P16324422325216548464

noncomputable section

/-- A043481: Numbers having one 7 in base 9.

Offset 1, canonical program `A043481.P16324422325216548464`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043481 (n : ℕ) : ℤ :=
  (A043481.P16324422325216548464.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A043481.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043509.P6603774125387812743

`eq[A008461(n+1), A316866(n)]`
-/

namespace A043509.P6603774125387812743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008461 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316866 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A043509.P6603774125387812743

noncomputable section

/-- A043509: Numbers having exactly one 5 in base 10.

Offset 1, canonical program `A043509.P6603774125387812743`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2916 terms. -/
def A043509 (n : ℕ) : ℤ :=
  (A043509.P6603774125387812743.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2916 terms. -/
def A043509.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043513.P16611777798555394452

`eq[A008461(n+1), A316867(n)]`
-/

namespace A043513.P16611777798555394452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008461 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316867 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A043513.P16611777798555394452

noncomputable section

/-- A043513: Numbers having one 6 in base 10.

Offset 1, canonical program `A043513.P16611777798555394452`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2916 terms. -/
def A043513 (n : ℕ) : ℤ :=
  (A043513.P16611777798555394452.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2916 terms. -/
def A043513.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045110.P18270338240771069738

`3*A045138(n+1)-A045134(n+1)`
-/

namespace A045110.P18270338240771069738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A045138 (n + 1) - A045134 (n + 1)

end

end A045110.P18270338240771069738

noncomputable section

/-- A045110: Numbers whose base-4 representation contains no 1's and exactly one 3.

Offset 1, canonical program `A045110.P18270338240771069738`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045110 (n : ℕ) : ℤ :=
  A045110.P18270338240771069738.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045110.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045135.P12059944341482856690

`3*A045143(n+1)-A045111(n+1)`
-/

namespace A045135.P12059944341482856690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A045143 (n + 1) - A045111 (n + 1)

end

end A045135.P12059944341482856690

noncomputable section

/-- A045135: Numbers whose base-4 representation contains no 2's and exactly two 3's.

Offset 1, canonical program `A045135.P12059944341482856690`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045135 (n : ℕ) : ℤ :=
  A045135.P12059944341482856690.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045135.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045377.P3285065259095593402

`∪[A045392(n+1), A045464(n+1)]`
-/

namespace A045377.P3285065259095593402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045464 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A045377.P3285065259095593402

noncomputable section

/-- A045377: Primes congruent to {0, 2, 6} mod 7.

Offset 1, canonical program `A045377.P3285065259095593402`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045377 (n : ℕ) : ℤ :=
  (A045377.P3285065259095593402.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045377.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045387.P7630780652864986613

`A045374((n+1)%(2*n+1)+1)`
-/

namespace A045387.P7630780652864986613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045374 ((n + 1) % (2 * n + 1) + 1)

end

end A045387.P7630780652864986613

noncomputable section

/-- A045387: Primes congruent to {2, 4} mod 7.

Offset 1, canonical program `A045387.P7630780652864986613`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A045387 (n : ℕ) : ℤ :=
  A045387.P7630780652864986613.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A045387.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045459.P13155566144370101843

`∪[A045463(n+1), A045471(n+1)]`
-/

namespace A045459.P13155566144370101843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045463 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045471 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A045459.P13155566144370101843

noncomputable section

/-- A045459: Primes congruent to {0, 1, 4, 6} mod 7.

Offset 1, canonical program `A045459.P13155566144370101843`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045459 (n : ℕ) : ℤ :=
  (A045459.P13155566144370101843.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045459.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045460.P779687424357472890

`∪[A045471(n+1), A045464(n+1)]`
-/

namespace A045460.P779687424357472890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045464 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A045460.P779687424357472890

noncomputable section

/-- A045460: Primes congruent to {0, 4, 6} mod 7.

Offset 1, canonical program `A045460.P779687424357472890`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045460 (n : ℕ) : ℤ :=
  (A045460.P779687424357472890.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045460.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045625.P16510546480136589796

`A063524(n)+A056318(A233583(n+1))`
-/

namespace A045625.P16510546480136589796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 n + A056318 (A233583 (n + 1)).toNat

end

end A045625.P16510546480136589796

noncomputable section

/-- A045625: Number of n-bead black-white reversible strings with fundamental period n.

Offset 0, canonical program `A045625.P16510546480136589796`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. -/
def A045625 (n : ℕ) : ℤ :=
  A045625.P16510546480136589796.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. -/
def A045625.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045749.P16244404807237622354

`comp[A187571(n+1)]`
-/

namespace A045749.P16244404807237622354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187571 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A045749.P16244404807237622354

noncomputable section

/-- A045749: Extension of Beatty sequence; complement of A045750.

Offset 0, canonical program `A045749.P16244404807237622354`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045749 (n : ℕ) : ℤ :=
  (A045749.P16244404807237622354.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045749.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046312.P13847795307108156412

`filter[A358761(n+1), A373975(#)]`
-/

namespace A046312.P13847795307108156412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358761 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373975 (f1 j).toNat = 1) n)

end

end A046312.P13847795307108156412

noncomputable section

/-- A046312: Numbers that are divisible by exactly 9 primes with multiplicity.

Offset 1, canonical program `A046312.P13847795307108156412`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 279 terms. -/
def A046312 (n : ℕ) : ℤ :=
  A046312.P13847795307108156412.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 279 terms. -/
def A046312.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046316.P8314194811840766040

`eq[1, A369058(n+1)]+1`
-/

namespace A046316.P8314194811840766040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369058 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046316.P8314194811840766040

noncomputable section

/-- A046316: Numbers of the form p*q*r where p,q,r are (not necessarily distinct) odd primes.

Offset 1, canonical program `A046316.P8314194811840766040`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6529 terms. -/
def A046316 (n : ℕ) : ℤ :=
  (A046316.P8314194811840766040.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6529 terms. -/
def A046316.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046363.P8467348976102293615

`filter[A100118(1+n), A005171(#)]`
-/

namespace A046363.P8467348976102293615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100118 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A046363.P8467348976102293615

noncomputable section

/-- A046363: Composite numbers whose sum of prime factors (with multiplicity) is prime.

Offset 1, canonical program `A046363.P8467348976102293615`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5510 terms. -/
def A046363 (n : ℕ) : ℤ :=
  A046363.P8467348976102293615.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5510 terms. -/
def A046363.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046643.P1557473906368129035

`A001790(A067029(n+1))*a(A028234(n+1)-1)` with `a(0)=1, a(1)=1`
-/

namespace A046643.P1557473906368129035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A001790 (A067029 (n + 1)).toNat * a (A028234 (n + 1) - 1).toNat

end

end A046643.P1557473906368129035

noncomputable section

/-- A046643: From square root of Riemann zeta function: form Dirichlet series Sum b_n/n^s whose square is zeta function; sequence gives numerator of b_n.

Offset 1, canonical program `A046643.P1557473906368129035`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A046643 (n : ℕ) : ℤ :=
  A046643.P1557473906368129035.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A046643.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A046687.P16814962762525960109

`eq[1, gcd(n+1, A279363(n+1))]+1`
-/

namespace A046687.P16814962762525960109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A279363 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046687.P16814962762525960109

noncomputable section

/-- A046687: Numbers k such that k and sum of 4th powers of divisors of k are relatively prime.

Offset 1, canonical program `A046687.P16814962762525960109`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4718 terms. -/
def A046687 (n : ℕ) : ℤ :=
  (A046687.P16814962762525960109.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4718 terms. -/
def A046687.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046902.P5520639831225715644

`A096956(A007401(1+n))-A097805(n)`
-/

namespace A046902.P5520639831225715644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096956 (A007401 (1 + n)).toNat - A097805 n

end

end A046902.P5520639831225715644

noncomputable section

/-- A046902: Clark's triangle: left border = 0 1 1 1..., right border = multiples of 6; other entries = sum of 2 entries above.

Offset 0, canonical program `A046902.P5520639831225715644`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A046902 (n : ℕ) : ℤ :=
  A046902.P5520639831225715644.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A046902.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A046992.P5723550036857346414

`A002815(n+1)-(n+1)`
-/

namespace A046992.P5723550036857346414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002815 (n + 1) - (n + 1 : ℤ)

end

end A046992.P5723550036857346414

noncomputable section

/-- A046992: a(n) = Sum_{k=1..n} pi(k) (cf. A000720).

Offset 1, canonical program `A046992.P5723550036857346414`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002815, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A046992 (n : ℕ) : ℤ :=
  A046992.P5723550036857346414.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002815, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A046992.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A047666.P2227435095313128948

`A391318(n)+A108350(n)`
-/

namespace A047666.P2227435095313128948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391318 n + A108350 n

end

end A047666.P2227435095313128948

noncomputable section

/-- A047666: Square array a(n,k) read by antidiagonals: a(n,1)=n, a(1,k)=k, a(n,k) = a(n-1,k-1) + a(n-1,k) + a(n,k-1).

Offset 1, canonical program `A047666.P2227435095313128948`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A047666 (n : ℕ) : ℤ :=
  A047666.P2227435095313128948.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A047666.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A048297.P13500270705688942977

`3*A003714(n)+1`
-/

namespace A048297.P13500270705688942977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A003714 n + 1

end

end A048297.P13500270705688942977

noncomputable section

/-- A048297: Coefficients in power series expansion over GF(2)[ X^(-1) ] of continued fraction [ 0, X, X^2, X^4, X^8, X^16, ... ].

Offset 0, canonical program `A048297.P13500270705688942977`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A048297 (n : ℕ) : ℤ :=
  A048297.P13500270705688942977.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A048297.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A048448.P11536706727464176124

`A000040(n+1)+∑{p}[A158611(n+1), #]`
-/

namespace A048448.P11536706727464176124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ)

end

end A048448.P11536706727464176124

noncomputable section

/-- A048448: a(n) = prime(n-1) + prime(n+1) (assuming prime(i) = 0 for i < 1).

Offset 0, canonical program `A048448.P11536706727464176124`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A048448 (n : ℕ) : ℤ :=
  A048448.P11536706727464176124.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A048448.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A048719.P18299439018409905840

`3*A048718(n)`
-/

namespace A048719.P18299439018409905840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A048718 n

end

end A048719.P18299439018409905840

noncomputable section

/-- A048719: Binary expansion matches ((0)*0011)*(0*).

Offset 0, canonical program `A048719.P18299439018409905840`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048718, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A048719 (n : ℕ) : ℤ :=
  A048719.P18299439018409905840.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048718, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A048719.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A049089.P15399187760824476917

`2*A104732(A061579(n)+A003057(n+2))`
-/

namespace A049089.P15399187760824476917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104732 (A061579 n + A003057 (n + 2)).toNat

end

end A049089.P15399187760824476917

noncomputable section

/-- A049089: Array read by antidiagonals: T(1,j)=2j+2 i>=1, T(i,1)=2i+2 i>=1, T(i,j)=T(i-1,j-1)+T(i-1,j).

Offset 1, canonical program `A049089.P15399187760824476917`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9730 terms. -/
def A049089 (n : ℕ) : ℤ :=
  A049089.P15399187760824476917.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9730 terms. -/
def A049089.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049093.P4660286145309216014

`eq[1, A272334(1+n)]+1`
-/

namespace A049093.P4660286145309216014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272334 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A049093.P4660286145309216014

noncomputable section

/-- A049093: Numbers n such that 2^n - 1 is squarefree.

Offset 1, canonical program `A049093.P4660286145309216014`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 910 terms. -/
def A049093 (n : ℕ) : ℤ :=
  (A049093.P4660286145309216014.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 910 terms. -/
def A049093.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049094.P5932113926049047824

`lt[1, A272334(1+n)]+1`
-/

namespace A049094.P5932113926049047824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272334 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A049094.P5932113926049047824

noncomputable section

/-- A049094: Numbers m such that 2^m - 1 is divisible by a square > 1.

Offset 1, canonical program `A049094.P5932113926049047824`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 296 terms. -/
def A049094 (n : ℕ) : ℤ :=
  (A049094.P5932113926049047824.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 296 terms. -/
def A049094.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049218.P5043714939123262351

`A111594(A014132(n+1))*A117568(n)`
-/

namespace A049218.P5043714939123262351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111594 (A014132 (n + 1)).toNat * A117568 n

end

end A049218.P5043714939123262351

noncomputable section

/-- A049218: Triangle T(n,k) of arctangent numbers: expansion of arctan(x)^n/n!.

Offset 1, canonical program `A049218.P5043714939123262351`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. -/
def A049218 (n : ℕ) : ℤ :=
  A049218.P5043714939123262351.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. -/
def A049218.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049310.P1662014320520452531

`A117568(n)*A168561(n)`
-/

namespace A049310.P1662014320520452531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117568 n * A168561 n

end

end A049310.P1662014320520452531

noncomputable section

/-- A049310: Triangle of coefficients of Chebyshev's S(n,x) := U(n,x/2) polynomials (exponents in increasing order).

Offset 0, canonical program `A049310.P1662014320520452531`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A049310 (n : ℕ) : ℤ :=
  A049310.P1662014320520452531.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A049310.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049439.P5939752120640355920

`record[n*A336040(A000265(1+n))]+1`
-/

namespace A049439.P5939752120640355920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A336040 (A000265 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A049439.P5939752120640355920

noncomputable section

/-- A049439: Numbers k such that the number of odd divisors of k is an odd divisor of k.

Offset 1, canonical program `A049439.P5939752120640355920`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. -/
def A049439 (n : ℕ) : ℤ :=
  A049439.P5939752120640355920.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. -/
def A049439.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049509.P18024564109362952829

`A000720(A030432(n+1))`
-/

namespace A049509.P18024564109362952829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A030432 (n + 1)).toNat

end

end A049509.P18024564109362952829

noncomputable section

/-- A049509: Numbers k such that prime(k) == 7 (mod 10).

Offset 1, canonical program `A049509.P18024564109362952829`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030432, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A049509 (n : ℕ) : ℤ :=
  A049509.P18024564109362952829.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030432, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A049509.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A049766.P13668387565428548660

`A004125(n+1)+A161680(n+1)`
-/

namespace A049766.P13668387565428548660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004125 (n + 1) + A161680 (n + 1)

end

end A049766.P13668387565428548660

noncomputable section

/-- A049766: a(n) = Sum_{k=1..n} T(n,k), array T as in A049765.

Offset 1, canonical program `A049766.P13668387565428548660`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A049766 (n : ℕ) : ℤ :=
  A049766.P13668387565428548660.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A049766.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A050156.P11312819922225722154

`A128899(lt[2, col(n)+1])`
-/

namespace A050156.P11312819922225722154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128899 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A050156.P11312819922225722154

noncomputable section

/-- A050156: T(n,k)=M(2n+3,n+3,k+3), 0<=k<=n, n >= 0, array M as in A050144.

Offset 0, canonical program `A050156.P11312819922225722154`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050156 (n : ℕ) : ℤ :=
  A050156.P11312819922225722154.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050156.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050161.P12765807313061638727

`A050158(n)-A000108(A123578(n))`
-/

namespace A050161.P12765807313061638727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050158 n - A000108 (A123578 n).toNat

end

end A050161.P12765807313061638727

noncomputable section

/-- A050161: T(n,k)=S(2n+1,n-1,k-1), 0<=k<=n, n >= 0, array S as in A050157.

Offset 0, canonical program `A050161.P12765807313061638727`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050161 (n : ℕ) : ℤ :=
  A050161.P12765807313061638727.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050161.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050411.P10996565108960123335

`((n+4)*A072062(n+1))%(2*n+7)`
-/

namespace A050411.P10996565108960123335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 4 : ℤ) * A072062 (n + 1)) (2 * n + 7 : ℤ)

end

end A050411.P10996565108960123335

noncomputable section

/-- A050411: Analog of 3x+1 function.

Offset 1, canonical program `A050411.P10996565108960123335`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050411 (n : ℕ) : ℤ :=
  A050411.P10996565108960123335.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050411.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050448.P12990945603469115476

`A051001(n+1)-A050455(n+1)`
-/

namespace A050448.P12990945603469115476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051001 (n + 1) - A050455 (n + 1)

end

end A050448.P12990945603469115476

noncomputable section

/-- A050448: a(n) = Sum_{d|n, d==1 (mod 4)} d^4.

Offset 1, canonical program `A050448.P12990945603469115476`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050448 (n : ℕ) : ℤ :=
  A050448.P12990945603469115476.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050448.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050450.P4021675749699126775

`A050999(n+1)-A050453(n+1)`
-/

namespace A050450.P4021675749699126775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050999 (n + 1) - A050453 (n + 1)

end

end A050450.P4021675749699126775

noncomputable section

/-- A050450: a(n) = Sum_{d|n, d=1 mod 4} d^2.

Offset 1, canonical program `A050450.P4021675749699126775`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050450 (n : ℕ) : ℤ :=
  A050450.P4021675749699126775.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050450.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050462.P11134913657141062416

`A050471(n+1)+A050466(n+1)`
-/

namespace A050462.P11134913657141062416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050471 (n + 1) + A050466 (n + 1)

end

end A050462.P11134913657141062416

noncomputable section

/-- A050462: a(n) = Sum_{d|n, n/d=1 mod 4} d^3.

Offset 1, canonical program `A050462.P11134913657141062416`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050466, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050462 (n : ℕ) : ℤ :=
  A050462.P11134913657141062416.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050466, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050462.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A050465.P4499682438677849917

`A050461(n+1)-A050470(n+1)`
-/

namespace A050465.P4499682438677849917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050461 (n + 1) - A050470 (n + 1)

end

end A050465.P4499682438677849917

noncomputable section

/-- A050465: a(n) = Sum_{d|n, n/d=3 mod 4} d^2.

Offset 1, canonical program `A050465.P4499682438677849917`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050461, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050465 (n : ℕ) : ℤ :=
  A050465.P4499682438677849917.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050461, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050465.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A050467.P9462411974454207442

`A050463(n+1)-A050468(n+1)`
-/

namespace A050467.P9462411974454207442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050463 (n + 1) - A050468 (n + 1)

end

end A050467.P9462411974454207442

noncomputable section

/-- A050467: a(n) = Sum_{d|n, n/d=3 mod 4} d^4.

Offset 1, canonical program `A050467.P9462411974454207442`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050463, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050467 (n : ℕ) : ℤ :=
  A050467.P9462411974454207442.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050463, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050467.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A050482.P1462171223400709831

`A004125(A000040(n+1))`
-/

namespace A050482.P1462171223400709831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004125 (A000040 (n + 1)).toNat

end

end A050482.P1462171223400709831

noncomputable section

/-- A050482: Sum of remainders when n-th prime is divided by all preceding integers.

Offset 1, canonical program `A050482.P1462171223400709831`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050482 (n : ℕ) : ℤ :=
  A050482.P1462171223400709831.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050482.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A050614.P5641540961106745523

`∑{#}[n, A127872(C(n+1, 2)+#)*A000045(2*#+1)]`
-/

namespace A050614.P5641540961106745523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A127872 (Nat.choose (n + 1) 2 + k) * A000045 (2 * k + 1)

end

end A050614.P5641540961106745523

noncomputable section

/-- A050614: Products of distinct terms of A001566: a(n) = Product_{i=0..floor(log_2(n+1))} L(2^(i+1))^bit(n,i).

Offset 0, canonical program `A050614.P5641540961106745523`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A127872, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050614 (n : ℕ) : ℤ :=
  A050614.P5641540961106745523.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A127872, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050614.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A050704.P1369494930655348781

`eq[1, A105700(A075255(n+1))]+1`
-/

namespace A050704.P1369494930655348781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A075255 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A050704.P1369494930655348781

noncomputable section

/-- A050704: Composite numbers k with the property that k minus the sum of the prime factors of k is prime.

Offset 1, canonical program `A050704.P1369494930655348781`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1350 terms. -/
def A050704 (n : ℕ) : ℤ :=
  (A050704.P1369494930655348781.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1350 terms. -/
def A050704.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051348.P7480873453457337069

`A000045(n+1)/A113176(n+1)`
-/

namespace A051348.P7480873453457337069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) : ℚ) / (A113176 (n + 1) : ℚ)

end

end A051348.P7480873453457337069

noncomputable section

/-- A051348: a(n) = F(n) / Product_{p|n} F(p), where F(k) is k-th Fibonacci number and the p's in product are the distinct primes dividing n.

Offset 1, canonical program `A051348.P7480873453457337069`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 480 terms. -/
def A051348 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051348.P7480873453457337069.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 480 terms. -/
def A051348.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051542.P15319725995359775341

`A051538(n+2)/A051538(n+1)`
-/

namespace A051542.P15319725995359775341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051538 (n + 2) : ℚ) / (A051538 (n + 1) : ℚ)

end

end A051542.P15319725995359775341

noncomputable section

/-- A051542: Quotients of consecutive values of LCM {b(1),...,b(n)}, b() = A000330.

Offset 1, canonical program `A051542.P15319725995359775341`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051538, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A051542 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051542.P15319725995359775341.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051538, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A051542.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A051903.P2322391309586276104

`max(A067029(n+1), a(A028234(n+1)-1))` with `a(0)=0, a(1)=1`
-/

namespace A051903.P2322391309586276104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  max (A067029 (n + 1)) (a (A028234 (n + 1) - 1).toNat)

end

end A051903.P2322391309586276104

noncomputable section

/-- A051903: Maximum exponent in the prime factorization of n.

Offset 1, canonical program `A051903.P2322391309586276104`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A051903 (n : ℕ) : ℤ :=
  A051903.P2322391309586276104.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A051903.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A052409.P6239454430129886752

`gcd(A067029(n+1), a(A028234(n+1)-1))` with `a(0)=0, a(1)=1`
-/

namespace A052409.P6239454430129886752
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.gcd (A067029 (n + 1)) (a (A028234 (n + 1) - 1).toNat : ℤ)

end

end A052409.P6239454430129886752

noncomputable section

/-- A052409: a(n) = largest integer power m for which a representation of the form n = k^m exists (for some k).

Offset 1, canonical program `A052409.P6239454430129886752`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A052409 (n : ℕ) : ℤ :=
  (A052409.P6239454430129886752.a (n - 1) : ℤ)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A052409.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A052413.P4937018407052662289

`comp[A011535(1+n)]`
-/

namespace A052413.P4937018407052662289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011535 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A052413.P4937018407052662289

noncomputable section

/-- A052413: Numbers without 5 as a digit.

Offset 1, canonical program `A052413.P4937018407052662289`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A052413 (n : ℕ) : ℤ :=
  (A052413.P4937018407052662289.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A052413.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052414.P14287621747355121591

`comp[A011536(1+n)]`
-/

namespace A052414.P14287621747355121591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A052414.P14287621747355121591

noncomputable section

/-- A052414: Numbers without 6 as a digit.

Offset 1, canonical program `A052414.P14287621747355121591`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A052414 (n : ℕ) : ℤ :=
  (A052414.P14287621747355121591.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A052414.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052419.P13112647643783096480

`comp[A011537(1+n)]`
-/

namespace A052419.P13112647643783096480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011537 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A052419.P13112647643783096480

noncomputable section

/-- A052419: Numbers without 7 as a digit.

Offset 1, canonical program `A052419.P13112647643783096480`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A052419 (n : ℕ) : ℤ :=
  (A052419.P13112647643783096480.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A052419.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052421.P8638800683077888597

`comp[A011538(1+n)]`
-/

namespace A052421.P8638800683077888597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011538 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A052421.P8638800683077888597

noncomputable section

/-- A052421: Numbers without 8 as a digit.

Offset 1, canonical program `A052421.P8638800683077888597`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A052421 (n : ℕ) : ℤ :=
  (A052421.P8638800683077888597.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A052421.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052701.P6192577118575342611

`floor(A115125(n)/2)`
-/

namespace A052701.P6192577118575342611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A115125 n : ℚ) / 2⌋

end

end A052701.P6192577118575342611

noncomputable section

/-- A052701: a(0) = 0; for n >= 1, a(n) = 2^(n-1)*C(n-1), where C(n) = A000108(n) Catalan numbers, n>0.

Offset 0, canonical program `A052701.P6192577118575342611`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. -/
def A052701 (n : ℕ) : ℤ :=
  A052701.P6192577118575342611.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. -/
def A052701.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053000.P7278427673394138104

`A013632(n²)`
-/

namespace A053000.P7278427673394138104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (n ^ 2)

end

end A053000.P7278427673394138104

noncomputable section

/-- A053000: a(n) = (smallest prime > n^2) - n^2.

Offset 0, canonical program `A053000.P7278427673394138104`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013632, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053000 (n : ℕ) : ℤ :=
  A053000.P7278427673394138104.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013632, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053000.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A053044.P12715760243015014670

`A060606(n)-A004526(n)`
-/

namespace A053044.P12715760243015014670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060606 n - A004526 n

end

end A053044.P12715760243015014670

noncomputable section

/-- A053044: a(n) is the number of iterations of the Euler totient function to reach 1, starting at n!.

Offset 1, canonical program `A053044.P12715760243015014670`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053044 (n : ℕ) : ℤ :=
  A053044.P12715760243015014670.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053044.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053178.P6541716823927617101

`record[A171435(1+10*n)]`
-/

namespace A053178.P6541716823927617101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (1 + 10 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053178.P6541716823927617101

noncomputable section

/-- A053178: Numbers ending in 1 which are not prime.

Offset 1, canonical program `A053178.P6541716823927617101`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7613 terms. -/
def A053178 (n : ℕ) : ℤ :=
  A053178.P6541716823927617101.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7613 terms. -/
def A053178.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053180.P2466539164873482401

`A017353(A153308(1+n))`
-/

namespace A053180.P2466539164873482401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 (A153308 (1 + n)).toNat

end

end A053180.P2466539164873482401

noncomputable section

/-- A053180: Numbers ending in 7 which are not prime.

Offset 1, canonical program `A053180.P2466539164873482401`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7589 terms. -/
def A053180 (n : ℕ) : ℤ :=
  A053180.P2466539164873482401.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7589 terms. -/
def A053180.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053181.P9598775767197643253

`record[A171435(10*n+9)]`
-/

namespace A053181.P9598775767197643253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (10 * n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053181.P9598775767197643253

noncomputable section

/-- A053181: Composite numbers ending in 9.

Offset 1, canonical program `A053181.P9598775767197643253`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7610 terms. -/
def A053181 (n : ℕ) : ℤ :=
  A053181.P9598775767197643253.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7610 terms. -/
def A053181.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053226.P231918640518342816

`A053238(n)+a(n-1)` with `a(0)=4`
-/

namespace A053226.P231918640518342816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A053238 n + a (n - 1)

end

end A053226.P231918640518342816

noncomputable section

/-- A053226: Numbers k for which sigma(k) > sigma(k+1).

Offset 1, canonical program `A053226.P231918640518342816`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053226 (n : ℕ) : ℤ :=
  A053226.P231918640518342816.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053226.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053610.P13578026676070530540

`∑[1-Δ[A260740(n)]]`
-/

namespace A053610.P13578026676070530540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260740 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053610.P13578026676070530540

noncomputable section

/-- A053610: Number of positive squares needed to sum to n using the greedy algorithm.

Offset 1, canonical program `A053610.P13578026676070530540`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053610 (n : ℕ) : ℤ :=
  A053610.P13578026676070530540.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A053610.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A053667.P8788573721861177498

`A007954(n²)`
-/

namespace A053667.P8788573721861177498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 (n ^ 2)

end

end A053667.P8788573721861177498

noncomputable section

/-- A053667: Product of digits of n^2.

Offset 0, canonical program `A053667.P8788573721861177498`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053667 (n : ℕ) : ℤ :=
  A053667.P8788573721861177498.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053667.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A053668.P4825794436022991672

`A007954(n^3)`
-/

namespace A053668.P4825794436022991672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 (n ^ 3)

end

end A053668.P4825794436022991672

noncomputable section

/-- A053668: Product of digits of n^3.

Offset 0, canonical program `A053668.P4825794436022991672`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053668 (n : ℕ) : ℤ :=
  A053668.P4825794436022991672.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A053668.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A054015.P3785762614888052805

`A048050(n+1)%A325765(n)`
-/

namespace A054015.P3785762614888052805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048050 (n + 1)) (A325765 n)

end

end A054015.P3785762614888052805

noncomputable section

/-- A054015: a(n) is Chowla function of n read modulo (number of proper divisors of n), a(1) = 0 by convention.

Offset 1, canonical program `A054015.P3785762614888052805`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054015 (n : ℕ) : ℤ :=
  A054015.P3785762614888052805.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054015.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054115.P12923722601801715663

`A143122(A038722(n+1)%A080036(n))`
-/

namespace A054115.P12923722601801715663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143122 (Int.tmod (A038722 (n + 1)) (A080036 n)).toNat

end

end A054115.P12923722601801715663

noncomputable section

/-- A054115: Triangular array generated by its row sums: T(n,0)=1 for n >= 1, T(n,1)=r(n-1), T(n,k)=T(n,k-1)+r(n-k) for k=2,3,...,n, n >= 2, r(h)=sum of the numbers in row h of T.

Offset 0, canonical program `A054115.P12923722601801715663`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2486 terms. -/
def A054115 (n : ℕ) : ℤ :=
  A054115.P12923722601801715663.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2486 terms. -/
def A054115.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054126.P2823996619552205196

`A131250(n)+Δ[A089633(n)]`
-/

namespace A054126.P2823996619552205196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131250 n + (f1 (n + 1) - f1 n)

end

end A054126.P2823996619552205196

noncomputable section

/-- A054126: Odd-index Fibonacci row-sum array: T(n,k)=U(2n+1,n+1+k), 0<=k<=n, n >= 0, U the array in A054125.

Offset 0, canonical program `A054126.P2823996619552205196`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054126 (n : ℕ) : ℤ :=
  A054126.P2823996619552205196.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A054126.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A054429.P11515140416303889102

`A092569(A065190(n+1))`
-/

namespace A054429.P11515140416303889102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092569 (A065190 (n + 1)).toNat

end

end A054429.P11515140416303889102

noncomputable section

/-- A054429: Simple self-inverse permutation of natural numbers: list each block of 2^n numbers (from 2^n to 2^(n+1) - 1) in reverse order.

Offset 1, canonical program `A054429.P11515140416303889102`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A092569, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A054429 (n : ℕ) : ℤ :=
  A054429.P11515140416303889102.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A092569, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A054429.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A055064.P8614903045957376733

`A004125(2^(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A055064.P8614903045957376733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004125 (2 ^ (n + 1))

end

end A055064.P8614903045957376733

noncomputable section

/-- A055064: a(n) = A004125(2^n) = A004125(2^n-1).

Offset 1, canonical program `A055064.P8614903045957376733`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055064 (n : ℕ) : ℤ :=
  A055064.P8614903045957376733.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055064.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A055854.P9274498058994177470

`A169795(n)-A169794(n)`
-/

namespace A055854.P9274498058994177470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169795 n - A169794 n

end

end A055854.P9274498058994177470

noncomputable section

/-- A055854: Convolution of A055853 with A011782.

Offset 0, canonical program `A055854.P9274498058994177470`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 295 terms. -/
def A055854 (n : ℕ) : ℤ :=
  A055854.P9274498058994177470.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 295 terms. -/
def A055854.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A055855.P10322185169537738496

`A169796(n)-A169795(n)`
-/

namespace A055855.P10322185169537738496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169796 n - A169795 n

end

end A055855.P10322185169537738496

noncomputable section

/-- A055855: Convolution of A055854 with A011782.

Offset 0, canonical program `A055855.P10322185169537738496`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 291 terms. -/
def A055855 (n : ℕ) : ℤ :=
  A055855.P10322185169537738496.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 291 terms. -/
def A055855.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056142.P638140004868031470

`A059995(A275238(n))`
-/

namespace A056142.P638140004868031470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A275238 n).toNat

end

end A056142.P638140004868031470

noncomputable section

/-- A056142: Concatenate n, floor[n/10], floor[n/100] ... (but do not continue if floor[.]=0).

Offset 0, canonical program `A056142.P638140004868031470`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A056142 (n : ℕ) : ℤ :=
  A056142.P638140004868031470.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A056142.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056321.P14643319120034034187

`∑{d}[n+1, A056312(#)*A253206((n+1)/#)]`
-/

namespace A056321.P14643319120034034187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A056312 d * A253206 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A056321.P14643319120034034187

noncomputable section

/-- A056321: Number of primitive (aperiodic) reversible strings with n beads using exactly five different colors.

Offset 1, canonical program `A056321.P14643319120034034187`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. -/
def A056321 (n : ℕ) : ℤ :=
  A056321.P14643319120034034187.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. -/
def A056321.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056641.P8807853742238268131

`A305233(abs(1-n)+3)`
-/

namespace A056641.P8807853742238268131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305233 (|1 - (n : ℤ)| + 3).toNat

end

end A056641.P8807853742238268131

noncomputable section

/-- A056641: Least positive integer k for which (b+1)^k is not palindromic in base b, b = 2, 3, 4, ...

Offset 2, canonical program `A056641.P8807853742238268131`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A056641 (n : ℕ) : ℤ :=
  A056641.P8807853742238268131.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A056641.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056653.P4720559690192011754

`A118742(n)+1`
-/

namespace A056653.P4720559690192011754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118742 n + 1

end

end A056653.P4720559690192011754

noncomputable section

/-- A056653: Composite numbers together with 1 but excluding 4.

Offset 1, canonical program `A056653.P4720559690192011754`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056653 (n : ℕ) : ℤ :=
  A056653.P4720559690192011754.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A056653.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057036.P10749021010294889365

`A057037(A057037(n+1)+n+1)`
-/

namespace A057036.P10749021010294889365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057037 (A057037 (n + 1) + (n + 1 : ℤ)).toNat

end

end A057036.P10749021010294889365

noncomputable section

/-- A057036: Let R(i,j) be the rectangle with antidiagonals 1; 2,3; 4,5,6; ...; each k is an R(i(k),j(k)) and A057036(n)=i(2n-1).

Offset 1, canonical program `A057036.P10749021010294889365`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9851 terms. -/
def A057036 (n : ℕ) : ℤ :=
  A057036.P10749021010294889365.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9851 terms. -/
def A057036.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057050.P6691171465393059928

`∑[A214848(n)]-A057049(n+1)+1`
-/

namespace A057050.P6691171465393059928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214848 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A057049 (n + 1) + 1

end

end A057050.P6691171465393059928

noncomputable section

/-- A057050: Let R(i,j) be the rectangle with antidiagonals 1; 2,3; 4,5,6; ...; each k is an R(i(k),j(k)) and A057050(n)=j(n^2).

Offset 1, canonical program `A057050.P6691171465393059928`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057050 (n : ℕ) : ℤ :=
  A057050.P6691171465393059928.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057050.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057059.P4184647556311659396

`gcd(A080251(n), A141419(n+1))`
-/

namespace A057059.P4184647556311659396
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A080251 n) (A141419 (n + 1))

end

end A057059.P4184647556311659396

noncomputable section

/-- A057059: Let R(i,j) be the rectangle with antidiagonals 1; 2,3; 4,5,6; ... Define i(m) and j(m) by R(i(m),j(m)) = m. Then a(n) = j(A057027(n)).

Offset 1, canonical program `A057059.P4184647556311659396`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057059 (n : ℕ) : ℤ :=
  (A057059.P4184647556311659396.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057059.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057104.P15360914800133724793

`comp[A007094(n)]`
-/

namespace A057104.P15360914800133724793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A057104.P15360914800133724793

noncomputable section

/-- A057104: The non-octal numbers: numbers containing an 8 or 9 (they cannot be mistaken for octal numbers).

Offset 1, canonical program `A057104.P15360914800133724793`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057104 (n : ℕ) : ℤ :=
  (A057104.P15360914800133724793.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057104.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057215.P731749016357546717

`A026605(n+1)-1`
-/

namespace A057215.P731749016357546717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026605 (n + 1) - 1

end

end A057215.P731749016357546717

noncomputable section

/-- A057215: [1->01, 2->10, 3->01]-transform of 3-symbol Thue-Morse A026600.

Offset 0, canonical program `A057215.P731749016357546717`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057215 (n : ℕ) : ℤ :=
  A057215.P731749016357546717.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A057215.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057553.P1797791324425883318

`A112849(1+n)+∑[A001791(n)]`
-/

namespace A057553.P1797791324425883318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001791 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112849 (1 + n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A057553.P1797791324425883318

noncomputable section

/-- A057553: Rank of (1,1,...,1) (n 1's) when {0,1,2,...}^n is lexicographically ordered.

Offset 1, canonical program `A057553.P1797791324425883318`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A057553 (n : ℕ) : ℤ :=
  A057553.P1797791324425883318.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A057553.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A057585.P18440918043362759352

`(A055218(n)-A275289(n+3))/2`
-/

namespace A057585.P18440918043362759352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055218 n - A275289 (n + 3) : ℚ) / 2

end

end A057585.P18440918043362759352

noncomputable section

/-- A057585: Area under Motzkin excursions.

Offset 1, canonical program `A057585.P18440918043362759352`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. -/
def A057585 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A057585.P18440918043362759352.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. -/
def A057585.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058053.P2509255081695082303

`A097513(n)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A058053.P2509255081695082303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A097513 n + a (n - 3)

end

end A058053.P2509255081695082303

noncomputable section

/-- A058053: Number of 3-rowed binary matrices with n ones and no zero columns, up to row and column permutation.

Offset 0, canonical program `A058053.P2509255081695082303`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 280 terms. -/
def A058053 (n : ℕ) : ℤ :=
  A058053.P2509255081695082303.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 280 terms. -/
def A058053.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058298.P11921164029853105158

`A077012(A080036(n+1))`
-/

namespace A058298.P11921164029853105158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077012 (A080036 (n + 1)).toNat

end

end A058298.P11921164029853105158

noncomputable section

/-- A058298: Triangle n!/(n-k), 1 <= k < n, read by rows.

Offset 2, canonical program `A058298.P11921164029853105158`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2414 terms. -/
def A058298 (n : ℕ) : ℤ :=
  A058298.P11921164029853105158.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2414 terms. -/
def A058298.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A058841.P3157289429620972729

`Δ[eq[1, A058840(n)]]-1`
-/

namespace A058841.P3157289429620972729
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058840 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A058841.P3157289429620972729

noncomputable section

/-- A058841: From Renyi's "beta expansion of 1 in base 3/2": sequence gives lengths of runs of 0's in A058840.

Offset 0, canonical program `A058841.P3157289429620972729`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1986 terms. -/
def A058841 (n : ℕ) : ℤ :=
  A058841.P3157289429620972729.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1986 terms. -/
def A058841.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059250.P10067324349228273607

`A052509(A038722(1+n))*A238303(n)`
-/

namespace A059250.P10067324349228273607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052509 (A038722 (1 + n)).toNat * A238303 n

end

end A059250.P10067324349228273607

noncomputable section

/-- A059250: Square array read by antidiagonals: T(k,n) = binomial(n-1, k) + Sum_{i=0..k} binomial(n, i), k >= 1, n >= 0.

Offset 1, canonical program `A059250.P10067324349228273607`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059250 (n : ℕ) : ℤ :=
  A059250.P10067324349228273607.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059250.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059267.P2704590181977768791

`lt[0, A099475(A028310(n))]`
-/

namespace A059267.P2704590181977768791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099475 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A059267.P2704590181977768791

noncomputable section

/-- A059267: Numbers n with 2 divisors d1 and d2 having difference 2: d2 - d1 = 2; equivalently, numbers that are 0 (mod 4) or have a divisor d of the form d = m^2 - 1.

Offset 1, canonical program `A059267.P2704590181977768791`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5219 terms. -/
def A059267 (n : ℕ) : ℤ :=
  (A059267.P2704590181977768791.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5219 terms. -/
def A059267.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A059374.P8362716122805063671

`A007318(n)*A206703(A007401(n+1))`
-/

namespace A059374.P8362716122805063671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A206703 (A007401 (n + 1)).toNat

end

end A059374.P8362716122805063671

noncomputable section

/-- A059374: Triangle read by rows, T(n, k) = Sum_{i=0..n} L'(n, n-i) * binomial(i, k), for k = 0..n-1.

Offset 1, canonical program `A059374.P8362716122805063671`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1787 terms. -/
def A059374 (n : ℕ) : ℤ :=
  A059374.P8362716122805063671.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1787 terms. -/
def A059374.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060138.P11251087805116196023

`A006257(A003714(n))+A003714(n)`
-/

namespace A060138.P11251087805116196023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (A003714 n).toNat + A003714 n

end

end A060138.P11251087805116196023

noncomputable section

/-- A060138: Ordered set S defined by these rules: 0 and 2 are in S and if x is a nonzero number in S, then 2x-1 and 4x are in S.

Offset 0, canonical program `A060138.P11251087805116196023`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4181 terms. -/
def A060138 (n : ℕ) : ℤ :=
  A060138.P11251087805116196023.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4181 terms. -/
def A060138.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060140.P10089229504658294474

`A005836(A003714(n)+1)`
-/

namespace A060140.P10089229504658294474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (A003714 n + 1).toNat

end

end A060140.P10089229504658294474

noncomputable section

/-- A060140: Ordered set S defined by these rules: 0 and 1 are in S and if x is a nonzero number in S, then 3x and 9x+1 are in S.

Offset 0, canonical program `A060140.P10089229504658294474`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060140 (n : ℕ) : ℤ :=
  A060140.P10089229504658294474.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060140.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A060833.P4612277402793640164

`eq[0, A073089(2*n+1)]+1`
-/

namespace A060833.P4612277402793640164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073089 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060833.P4612277402793640164

noncomputable section

/-- A060833: Separate the natural numbers into disjoint sets A, B with 1 in A, such that the sum of any 2 distinct elements of the same set never equals 2^k + 2. Sequence gives elements of set A.

Offset 1, canonical program `A060833.P4612277402793640164`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060833 (n : ℕ) : ℤ :=
  (A060833.P4612277402793640164.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A060833.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060969.P5244792844776780560

`A000720(A017979(n))`
-/

namespace A060969.P5244792844776780560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A017979 n).toNat

end

end A060969.P5244792844776780560

noncomputable section

/-- A060969: Number of cubes of primes <= 2^n.

Offset 0, canonical program `A060969.P5244792844776780560`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A017979, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060969 (n : ℕ) : ℤ :=
  A060969.P5244792844776780560.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A017979, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060969.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A060971.P12339436187900354391

`A000720(A018117(n))`
-/

namespace A060971.P12339436187900354391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A018117 n).toNat

end

end A060971.P12339436187900354391

noncomputable section

/-- A060971: Number of fifth powers of primes <= 2^n.

Offset 0, canonical program `A060971.P12339436187900354391`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A018117, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060971 (n : ℕ) : ℤ :=
  A060971.P12339436187900354391.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A018117, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060971.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A061023.P5958186205212772420

`abs(A053187(n)-A201053(n))`
-/

namespace A061023.P5958186205212772420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A053187 n - A201053 n|

end

end A061023.P5958186205212772420

noncomputable section

/-- A061023: Difference between the closest square and the closest cube to n.

Offset 0, canonical program `A061023.P5958186205212772420`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A201053, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061023 (n : ℕ) : ℤ :=
  A061023.P5958186205212772420.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A201053, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061023.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A061049.P293379034894079225

`A106617(A106617(n))*A276234(n+16)`
-/

namespace A061049.P293379034894079225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106617 (A106617 n).toNat * A276234 (n + 16)

end

end A061049.P293379034894079225

noncomputable section

/-- A061049: Numerator of 1/64 - 1/n^2.

Offset 8, canonical program `A061049.P293379034894079225`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9985 terms. -/
def A061049 (n : ℕ) : ℤ :=
  A061049.P293379034894079225.a (n - 8)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9985 terms. -/
def A061049.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061086.P3784608715332944498

`(n+1)*(A239463(1+n)+∑[2*n])`
-/

namespace A061086.P3784608715332944498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A239463 (1 + n) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A061086.P3784608715332944498

noncomputable section

/-- A061086: a(n) is the concatenation of n with n^3.

Offset 1, canonical program `A061086.P3784608715332944498`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061086 (n : ℕ) : ℤ :=
  A061086.P3784608715332944498.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061086.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061116.P14055420966358378018

`eq[1, gcd(n, A007954(n))]`
-/

namespace A061116.P14055420966358378018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A007954 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061116.P14055420966358378018

noncomputable section

/-- A061116: Numbers coprime to each of their decimal digits.

Offset 1, canonical program `A061116.P14055420966358378018`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2211 terms. -/
def A061116 (n : ℕ) : ℤ :=
  (A061116.P14055420966358378018.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2211 terms. -/
def A061116.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061274.P8702699645916910216

`A071973(n+1)-A071973(n)`
-/

namespace A061274.P8702699645916910216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071973 (n + 1) - A071973 n

end

end A061274.P8702699645916910216

noncomputable section

/-- A061274: Number of primes between Pi^(n-1) and Pi^n.

Offset 1, canonical program `A061274.P8702699645916910216`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071973, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061274 (n : ℕ) : ℤ :=
  A061274.P8702699645916910216.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071973, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061274.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A061446.P13544086601414576898

`∑[A212804(n)]/A105602(n+1)`
-/

namespace A061446.P13544086601414576898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A105602 (n + 1) : ℚ)

end

end A061446.P13544086601414576898

noncomputable section

/-- A061446: Primitive part of Fibonacci(n).

Offset 1, canonical program `A061446.P13544086601414576898`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 480 terms. -/
def A061446 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A061446.P13544086601414576898.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 480 terms. -/
def A061446.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061496.P15702873449731097200

`gcd(A005101(n+1), A005101(n+2))`
-/

namespace A061496.P15702873449731097200
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005101 (n + 1)) (A005101 (n + 2))

end

end A061496.P15702873449731097200

noncomputable section

/-- A061496: a(n) = gcd(abundant(n), abundant(n+1)) where abundant(n) is the n-th abundant number.

Offset 1, canonical program `A061496.P15702873449731097200`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005101, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061496 (n : ℕ) : ℤ :=
  (A061496.P15702873449731097200.a (n - 1) : ℤ)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005101, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061496.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A061673.P6703242266188128252

`2*lt[3, A175851(2*n+1)]`
-/

namespace A061673.P6703242266188128252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061673.P6703242266188128252

noncomputable section

/-- A061673: Even numbers k such that k+1 and k-1 are both composite.

Offset 1, canonical program `A061673.P6703242266188128252`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061673 (n : ℕ) : ℤ :=
  (A061673.P6703242266188128252.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A061673.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061751.P7120508296049574696

`A271345(2+n)-1`
-/

namespace A061751.P7120508296049574696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271345 (2 + n) - 1

end

end A061751.P7120508296049574696

noncomputable section

/-- A061751: Numbers k such that k! is divisible by (k+1)^3.

Offset 1, canonical program `A061751.P7120508296049574696`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A061751 (n : ℕ) : ℤ :=
  A061751.P7120508296049574696.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A061751.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061762.P2226516995009236848

`A007953(n)+A007954(n)`
-/

namespace A061762.P2226516995009236848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n + A007954 n

end

end A061762.P2226516995009236848

noncomputable section

/-- A061762: a(n) = (sum of digits of n) + (product of digits of n).

Offset 0, canonical program `A061762.P2226516995009236848`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061762 (n : ℕ) : ℤ :=
  A061762.P2226516995009236848.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A061762.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A061823.P1878343261154301216

`∩[A007094(n), A008589(n)]`
-/

namespace A061823.P1878343261154301216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061823.P1878343261154301216

noncomputable section

/-- A061823: Multiples of 7 containing only digits 0,...,7.

Offset 1, canonical program `A061823.P1878343261154301216`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1430 terms. -/
def A061823 (n : ℕ) : ℤ :=
  (A061823.P1878343261154301216.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1430 terms. -/
def A061823.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A061824.P7099681490639419618

`∩[8*n, A007095(n)]`
-/

namespace A061824.P7099681490639419618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061824.P7099681490639419618

noncomputable section

/-- A061824: Multiples of 8 containing only the digits 0, ..., 8.

Offset 1, canonical program `A061824.P7099681490639419618`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1427 terms. -/
def A061824 (n : ℕ) : ℤ :=
  (A061824.P7099681490639419618.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1427 terms. -/
def A061824.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062037.P16385492444936946523

`eq[A007954(n), A008486(A169805(n))]`
-/

namespace A062037.P16385492444936946523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A169805 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A062037.P16385492444936946523

noncomputable section

/-- A062037: Positive numbers whose product of digits is 6 times their sum.

Offset 1, canonical program `A062037.P16385492444936946523`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 108 terms. -/
def A062037 (n : ℕ) : ℤ :=
  (A062037.P16385492444936946523.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 108 terms. -/
def A062037.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062052.P7099610489018356514

`record[A115216(A014132(n+2))]`
-/

namespace A062052.P7099610489018356514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115216 (A014132 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A062052.P7099610489018356514

noncomputable section

/-- A062052: Numbers with exactly 2 odd integers in their Collatz (or 3x+1) trajectory.

Offset 1, canonical program `A062052.P7099610489018356514`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A062052 (n : ℕ) : ℤ :=
  A062052.P7099610489018356514.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A062052.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062299.P6498946548377886130

`floor(sqrt(∑[A331904(n+1)]))`
-/

namespace A062299.P6498946548377886130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A062299.P6498946548377886130

noncomputable section

/-- A062299: a(n) = floor(cot(Pi/(n+1))).

Offset 1, canonical program `A062299.P6498946548377886130`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A062299 (n : ℕ) : ℤ :=
  A062299.P6498946548377886130.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A062299.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062330.P1434482193101896200

`A062331(a(n-1))` with `a(0)=2`
-/

namespace A062330.P1434482193101896200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A062331 (a (n - 1)).toNat

end

end A062330.P1434482193101896200

noncomputable section

/-- A062330: a(n) = product of the sum and product of the digits of a(n-1) (0 is not to be considered a factor in the product).

Offset 1, canonical program `A062330.P1434482193101896200`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062330 (n : ℕ) : ℤ :=
  A062330.P1434482193101896200.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A062330.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062342.P3421117723688188329

`p?[A273188(n+1)]`
-/

namespace A062342.P3421117723688188329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273188 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A062342.P3421117723688188329

noncomputable section

/-- A062342: Primes whose sum of digits is a multiple of 8.

Offset 1, canonical program `A062342.P3421117723688188329`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 782 terms. -/
def A062342 (n : ℕ) : ℤ :=
  A062342.P3421117723688188329.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 782 terms. -/
def A062342.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062532.P17785931247852482798

`A014076(n+1)²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A062532.P17785931247852482798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1) ^ 2

end

end A062532.P17785931247852482798

noncomputable section

/-- A062532: Odd nonprimes squared, or A014076(n)^2.

Offset 1, canonical program `A062532.P17785931247852482798`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014076, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A062532 (n : ℕ) : ℤ :=
  A062532.P17785931247852482798.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014076, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A062532.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A062673.P17258762634191360488

`p?[A011536(A110654(A008486(n)))]`
-/

namespace A062673.P17258762634191360488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (A110654 (A008486 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A062673.P17258762634191360488

noncomputable section

/-- A062673: Every divisor (except 1) contains the digit 6.

Offset 1, canonical program `A062673.P17258762634191360488`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 451 terms. -/
def A062673 (n : ℕ) : ℤ :=
  A062673.P17258762634191360488.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 451 terms. -/
def A062673.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062753.P3899581287616541080

`∩[A268620(1+n), A008574(n)]`
-/

namespace A062753.P3899581287616541080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268620 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A062753.P3899581287616541080

noncomputable section

/-- A062753: Multiples of 4 whose sum of digits is also a multiple of 4.

Offset 1, canonical program `A062753.P3899581287616541080`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2499 terms. -/
def A062753 (n : ℕ) : ℤ :=
  (A062753.P3899581287616541080.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2499 terms. -/
def A062753.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062878.P6885173359431436958

`∑{#}[n, A127872(C(n+1, 2)+#)*2^#]`
-/

namespace A062878.P6885173359431436958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A127872 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A062878.P6885173359431436958

noncomputable section

/-- A062878: a(n) is the position of A050614(n) in A062877.

Offset 0, canonical program `A062878.P6885173359431436958`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A127872, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A062878 (n : ℕ) : ℤ :=
  A062878.P6885173359431436958.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A127872, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A062878.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A062991.P862635828570248787

`A097807(A061579(n))*A234950(n)`
-/

namespace A062991.P862635828570248787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 (A061579 n).toNat * A234950 n

end

end A062991.P862635828570248787

noncomputable section

/-- A062991: Coefficient triangle for certain polynomials N(2; n,x) (rising powers of x).

Offset 0, canonical program `A062991.P862635828570248787`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6720 terms. -/
def A062991 (n : ℕ) : ℤ :=
  A062991.P862635828570248787.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6720 terms. -/
def A062991.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062997.P4649149388555751464

`lt[A007954(n), A007953(n)]`
-/

namespace A062997.P4649149388555751464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A062997.P4649149388555751464

noncomputable section

/-- A062997: Numbers whose sum of digits is strictly greater than its product of digits.

Offset 1, canonical program `A062997.P4649149388555751464`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2716 terms. -/
def A062997 (n : ℕ) : ℤ :=
  (A062997.P4649149388555751464.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2716 terms. -/
def A062997.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063005.P5081767072072148156

`A000079(n)-3^A136409(n)`
-/

namespace A063005.P5081767072072148156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) - (3 : ℚ) ^ (A136409 n : ℤ)

end

end A063005.P5081767072072148156

noncomputable section

/-- A063005: Difference between 2^n and the next smaller or equal power of 3.

Offset 0, canonical program `A063005.P5081767072072148156`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A136409, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A063005 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A063005.P5081767072072148156.a n)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A136409, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A063005.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A063273.P1707573998080081989

`A007318(A000124(∑[A085975(n+1)]))`
-/

namespace A063273.P1707573998080081989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A000124 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A063273.P1707573998080081989

noncomputable section

/-- A063273: Number of times most common digit of primes appears in first n primes.

Offset 1, canonical program `A063273.P1707573998080081989`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 204 terms. -/
def A063273 (n : ℕ) : ℤ :=
  A063273.P1707573998080081989.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 204 terms. -/
def A063273.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063473.P11387380042524476190

`A181587(Δ[n²])`
-/

namespace A063473.P11387380042524476190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181587 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A063473.P11387380042524476190

noncomputable section

/-- A063473: a(n) = M(2*n-1), where M(n) is Mertens's function (A002321): Sum_{k=1..n} mu(k), where mu = Moebius function (A008683).

Offset 1, canonical program `A063473.P11387380042524476190`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063473 (n : ℕ) : ℤ :=
  A063473.P11387380042524476190.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063473.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063585.P15783939704747338540

`fo[A253638(n)]`
-/

namespace A063585.P15783939704747338540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253638 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A063585.P15783939704747338540

noncomputable section

/-- A063585: Least k >= 0 such that 5^k has exactly n 0's in its decimal representation.

Offset 0, canonical program `A063585.P15783939704747338540`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 718 terms. -/
def A063585 (n : ℕ) : ℤ :=
  (A063585.P15783939704747338540.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 718 terms. -/
def A063585.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063955.P15955011138369882518

`A034387(n+1)-A034387(A065033(n))`
-/

namespace A063955.P15955011138369882518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (n + 1) - A034387 (A065033 n).toNat

end

end A063955.P15955011138369882518

noncomputable section

/-- A063955: Sum of the unitary prime divisors of n!.

Offset 1, canonical program `A063955.P15955011138369882518`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063955 (n : ℕ) : ℤ :=
  A063955.P15955011138369882518.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063955.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063959.P710531058493753582

`A034387(A000142(n))`
-/

namespace A063959.P710531058493753582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A000142 n).toNat

end

end A063959.P710531058493753582

noncomputable section

/-- A063959: Sum of the primes from 1 to n!.

Offset 0, canonical program `A063959.P710531058493753582`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A034387, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A063959 (n : ℕ) : ℤ :=
  A063959.P710531058493753582.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A034387, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A063959.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A064368.P11239250656650870174

`ceil(A211422(n)/4+n)`
-/

namespace A064368.P11239250656650870174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A211422 n : ℚ) / 4 + (n : ℚ)⌉

end

end A064368.P11239250656650870174

noncomputable section

/-- A064368: Number of 2 X 2 symmetric singular matrices with entries from {0,...,n}.

Offset 0, canonical program `A064368.P11239250656650870174`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064368 (n : ℕ) : ℤ :=
  A064368.P11239250656650870174.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064368.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064717.P18001344943293105421

`comp[A064718(1+n)-1]+1`
-/

namespace A064717.P18001344943293105421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064718 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A064717.P18001344943293105421

noncomputable section

/-- A064717: A Beatty sequence for 2^i + 2^(-i) where i = sqrt(-1).

Offset 1, canonical program `A064717.P18001344943293105421`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064717 (n : ℕ) : ℤ :=
  (A064717.P18001344943293105421.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064717.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064719.P12942167848879711683

`comp[A064720(1+n)-1]+1`
-/

namespace A064719.P12942167848879711683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064720 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A064719.P12942167848879711683

noncomputable section

/-- A064719: A Beatty sequence for 3^i + 3^-i + 1.

Offset 1, canonical program `A064719.P12942167848879711683`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064719 (n : ℕ) : ℤ :=
  (A064719.P12942167848879711683.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064719.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065006.P15919314619823548662

`A300154(1+n)+A033638(A135711(n+1))`
-/

namespace A065006.P15919314619823548662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300154 (1 + n) + A033638 (A135711 (n + 1)).toNat

end

end A065006.P15919314619823548662

noncomputable section

/-- A065006: Integers for which the periodic part of the continued fraction for the square root of n begins with 3.

Offset 1, canonical program `A065006.P15919314619823548662`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A065006 (n : ℕ) : ℤ :=
  A065006.P15919314619823548662.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A065006.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065010.P16498944840396974367

`eq[7, A091453(n)]`
-/

namespace A065010.P16498944840396974367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091453 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A065010.P16498944840396974367

noncomputable section

/-- A065010: Integers for which the periodic part of the continued fraction for the square root of n begins with 7.

Offset 1, canonical program `A065010.P16498944840396974367`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 175 terms. -/
def A065010 (n : ℕ) : ℤ :=
  (A065010.P16498944840396974367.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 175 terms. -/
def A065010.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065011.P17167326907996405947

`eq[8, A091453(n)]`
-/

namespace A065011.P17167326907996405947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091453 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A065011.P17167326907996405947

noncomputable section

/-- A065011: Integers for which the periodic part of the continued fraction for the square root of n begins with 8.

Offset 1, canonical program `A065011.P17167326907996405947`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. -/
def A065011 (n : ℕ) : ℤ :=
  (A065011.P17167326907996405947.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. -/
def A065011.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065012.P14673952544101312650

`eq[9, A091453(n)]`
-/

namespace A065012.P14673952544101312650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091453 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A065012.P14673952544101312650

noncomputable section

/-- A065012: Integers for which the periodic part of the continued fraction for the square root of n begins with 9.

Offset 1, canonical program `A065012.P14673952544101312650`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 108 terms. -/
def A065012 (n : ℕ) : ℤ :=
  (A065012.P14673952544101312650.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 108 terms. -/
def A065012.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065047.P8604201146811212039

`p?[A300725(A080166(n+1))]`
-/

namespace A065047.P8604201146811212039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300725 (A080166 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A065047.P8604201146811212039

noncomputable section

/-- A065047: Primes which when written in base 2 and prepended with a 1 produce a prime.

Offset 1, canonical program `A065047.P8604201146811212039`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 461 terms. -/
def A065047 (n : ℕ) : ℤ :=
  A065047.P8604201146811212039.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 461 terms. -/
def A065047.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065067.P13661940302555277053

`runs[A214046(1+n)]`
-/

namespace A065067.P13661940302555277053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214046 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A065067.P13661940302555277053

noncomputable section

/-- A065067: First differences of A065027.

Offset 0, canonical program `A065067.P13661940302555277053`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3556 terms. -/
def A065067 (n : ℕ) : ℤ :=
  (A065067.P13661940302555277053.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3556 terms. -/
def A065067.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065367.P971973594092129975

`A065369(Δ[n²])-A065369(n)`
-/

namespace A065367.P971973594092129975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065369 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A065369 n

end

end A065367.P971973594092129975

noncomputable section

/-- A065367: Replace 3^k with (-3)^k in balanced ternary expansion of n.

Offset 1, canonical program `A065367.P971973594092129975`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9841 terms. -/
def A065367 (n : ℕ) : ℤ :=
  A065367.P971973594092129975.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9841 terms. -/
def A065367.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065680.P1696660172782244765

`∑[round(acot(A077648(n+1)))]`
-/

namespace A065680.P1696660172782244765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A077648 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A065680.P1696660172782244765

noncomputable section

/-- A065680: Number of primes <= prime(n) which begin with a 1.

Offset 1, canonical program `A065680.P1696660172782244765`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065680 (n : ℕ) : ℤ :=
  A065680.P1696660172782244765.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065680.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065682.P16408033230120486152

`∑[(4%A077648(1+n))%4]`
-/

namespace A065682.P16408033230120486152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod 4 (A077648 (1 + n))) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A065682.P16408033230120486152

noncomputable section

/-- A065682: Number of primes <= prime(n) which begin with a 3.

Offset 1, canonical program `A065682.P16408033230120486152`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065682 (n : ℕ) : ℤ :=
  A065682.P16408033230120486152.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065682.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065684.P3848205815151995525

`∑[val(A077648(1+n), 5)]`
-/

namespace A065684.P3848205815151995525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A077648 (1 + n)).toNat 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A065684.P3848205815151995525

noncomputable section

/-- A065684: Number of primes <= prime(n) which begin with a 5.

Offset 1, canonical program `A065684.P3848205815151995525`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065684 (n : ℕ) : ℤ :=
  (A065684.P3848205815151995525.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065684.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065685.P13180232539986082774

`∑[val(A077648(1+n), 6)]`
-/

namespace A065685.P13180232539986082774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A077648 (1 + n)).toNat 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A065685.P13180232539986082774

noncomputable section

/-- A065685: Number of primes <= prime(n) which begin with a 6.

Offset 1, canonical program `A065685.P13180232539986082774`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065685 (n : ℕ) : ℤ :=
  (A065685.P13180232539986082774.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065685.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065686.P16036560916167522287

`∑[val(A077648(1+n), 7)]`
-/

namespace A065686.P16036560916167522287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A077648 (1 + n)).toNat 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A065686.P16036560916167522287

noncomputable section

/-- A065686: Number of primes <= prime(n) which begin with a 7.

Offset 1, canonical program `A065686.P16036560916167522287`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065686 (n : ℕ) : ℤ :=
  (A065686.P16036560916167522287.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065686.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065687.P6594393798096646130

`∑[val(A077648(1+n), 8)]`
-/

namespace A065687.P6594393798096646130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A077648 (1 + n)).toNat 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A065687.P6594393798096646130

noncomputable section

/-- A065687: Number of primes <= prime(n) which begin with an 8.

Offset 1, canonical program `A065687.P6594393798096646130`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065687 (n : ℕ) : ℤ :=
  (A065687.P6594393798096646130.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A065687.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066038.P15086675894489846112

`∩[A114522(n+1), A275665(n+1)]`
-/

namespace A066038.P15086675894489846112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275665 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066038.P15086675894489846112

noncomputable section

/-- A066038: Numbers with at least two prime factors such that the sum of the prime factors is prime.

Offset 1, canonical program `A066038.P15086675894489846112`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2252 terms. -/
def A066038 (n : ℕ) : ℤ :=
  (A066038.P15086675894489846112.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2252 terms. -/
def A066038.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066073.P13082219183644664540

`filter[A248792(1+n), A005171(#)]`
-/

namespace A066073.P13082219183644664540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248792 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A066073.P13082219183644664540

noncomputable section

/-- A066073: Composite numbers k such that sigma(k) - 1 is prime.

Offset 1, canonical program `A066073.P13082219183644664540`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7086 terms. -/
def A066073 (n : ℕ) : ℤ :=
  A066073.P13082219183644664540.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7086 terms. -/
def A066073.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066518.P12709718911375413060

`-Δ[A161116(abs(1-n))]`
-/

namespace A066518.P12709718911375413060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161116 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A066518.P12709718911375413060

noncomputable section

/-- A066518: Anti-divisor class sums of n.

Offset 1, canonical program `A066518.P12709718911375413060`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066518 (n : ℕ) : ℤ :=
  A066518.P12709718911375413060.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066518.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066640.P6323078218630825378

`eq[1, and(1, A190997(n+1))]+1`
-/

namespace A066640.P6323078218630825378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A190997 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066640.P6323078218630825378

noncomputable section

/-- A066640: Numbers such that all divisors have only odd digits.

Offset 1, canonical program `A066640.P6323078218630825378`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 287 terms. -/
def A066640 (n : ℕ) : ℤ :=
  (A066640.P6323078218630825378.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 287 terms. -/
def A066640.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066760.P15906391362368166906

`1+A067392(n+1)-A000203(n+1)`
-/

namespace A066760.P15906391362368166906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A067392 (n + 1) - A000203 (n + 1)

end

end A066760.P15906391362368166906

noncomputable section

/-- A066760: a(n) = Sum_{1<=k<=n, k is not a divisor of n and k is not coprime to n} k.

Offset 1, canonical program `A066760.P15906391362368166906`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067392, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A066760 (n : ℕ) : ℤ :=
  A066760.P15906391362368166906.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067392, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A066760.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A067340.P4526712103988663885

`eq[1, A088530(2+n)]+2`
-/

namespace A067340.P4526712103988663885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088530 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A067340.P4526712103988663885

noncomputable section

/-- A067340: Numbers k such that (number of distinct prime factors of k) divides (number of prime factors of k).

Offset 1, canonical program `A067340.P4526712103988663885`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6905 terms. -/
def A067340 (n : ℕ) : ℤ :=
  (A067340.P4526712103988663885.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6905 terms. -/
def A067340.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067436.P3160659514685204136

`2*A004125(n+1)`
-/

namespace A067436.P3160659514685204136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004125 (n + 1)

end

end A067436.P3160659514685204136

noncomputable section

/-- A067436: a(n) = sum of all the remainders when n-th even number is divided by even numbers < 2n.

Offset 1, canonical program `A067436.P3160659514685204136`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A067436 (n : ℕ) : ℤ :=
  A067436.P3160659514685204136.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A067436.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A067439.P565680692579208366

`∑{d}[n+1, #*A008683(#)*A004125((n+1)/#)]`
-/

namespace A067439.P565680692579208366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A008683 d * A004125 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A067439.P565680692579208366

noncomputable section

/-- A067439: a(n) = sum of all the remainders when n is divided by positive integers less than and coprime to n.

Offset 1, canonical program `A067439.P565680692579208366`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A067439 (n : ℕ) : ℤ :=
  A067439.P565680692579208366.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A067439.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A067775.P8759455663766693638

`p?[A156037(n+1)+A005171(A175221(n+1))]`
-/

namespace A067775.P8759455663766693638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (n + 1) + A005171 (A175221 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A067775.P8759455663766693638

noncomputable section

/-- A067775: Primes p such that p + 4 is composite.

Offset 1, canonical program `A067775.P8759455663766693638`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5682 terms. -/
def A067775 (n : ℕ) : ℤ :=
  A067775.P8759455663766693638.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5682 terms. -/
def A067775.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067800.P2787252237601285626

`filter[A014076(1+n), A374134(#)]`
-/

namespace A067800.P2787252237601285626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A067800.P2787252237601285626

noncomputable section

/-- A067800: Nonprime numbers k such that phi(k) > k/2.

Offset 1, canonical program `A067800.P2787252237601285626`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9698 terms. -/
def A067800 (n : ℕ) : ℤ :=
  A067800.P2787252237601285626.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9698 terms. -/
def A067800.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A067970.P18334042092421451489

`A014076(n+2)-A014076(n+1)`
-/

namespace A067970.P18334042092421451489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 2) - A014076 (n + 1)

end

end A067970.P18334042092421451489

noncomputable section

/-- A067970: First differences of A014076, the odd nonprimes.

Offset 1, canonical program `A067970.P18334042092421451489`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014076, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A067970 (n : ℕ) : ℤ :=
  A067970.P18334042092421451489.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014076, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A067970.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A068050.P2800692697421074325

`A013939(n+1)-∑[A072627(n+1)]`
-/

namespace A068050.P2800692697421074325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072627 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013939 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068050.P2800692697421074325

noncomputable section

/-- A068050: Number of values of k, 1<=k<=n, for which floor(n/k) is prime.

Offset 1, canonical program `A068050.P2800692697421074325`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A068050 (n : ℕ) : ℤ :=
  A068050.P2800692697421074325.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A068050.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068497.P16499874508488581460

`p?[lt[A175851(n+2), A175851(2*n+1)]]`
-/

namespace A068497.P16499874508488581460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A068497.P16499874508488581460

noncomputable section

/-- A068497: Primes p such that 2*p+1 and 2*p-1 are composites.

Offset 1, canonical program `A068497.P16499874508488581460`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1755 terms. -/
def A068497 (n : ℕ) : ℤ :=
  (A068497.P16499874508488581460.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1755 terms. -/
def A068497.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068777.P10762582524732969830

`Δ[A068711(n+1)]-2*A068787(n+1)`
-/

namespace A068777.P10762582524732969830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A068787 (n + 1)

end

end A068777.P10762582524732969830

noncomputable section

/-- A068777: S(n; 0,3) = S(n; 2,1) where S(n; t,s) is the number of length n 4-ary strings whose digits sum to t mod 4 and whose sum of products of all pairs of digits sum to s mod 4.

Offset 1, canonical program `A068777.P10762582524732969830`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A068777 (n : ℕ) : ℤ :=
  A068777.P10762582524732969830.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A068777.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A069348.P4647406691888658330

`p?[A337455(n+1)]`
-/

namespace A069348.P4647406691888658330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069348.P4647406691888658330

noncomputable section

/-- A069348: Primes of the form k + Omega(k), where Omega(k) is the number of prime factors of k, A001222(k).

Offset 1, canonical program `A069348.P4647406691888658330`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1199 terms. -/
def A069348 (n : ℕ) : ℤ :=
  A069348.P4647406691888658330.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1199 terms. -/
def A069348.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070043.P2240004718848674346

`lt[2, A359309(n+1)]`
-/

namespace A070043.P2240004718848674346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359309 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A070043.P2240004718848674346

noncomputable section

/-- A070043: Numbers of the form 6*j*k+j+k for positive integers j and k.

Offset 1, canonical program `A070043.P2240004718848674346`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4477 terms. -/
def A070043 (n : ℕ) : ℤ :=
  (A070043.P2240004718848674346.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4477 terms. -/
def A070043.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070537.P519828097946199931

`record[C(n+1, A340363(n+1)+n)]`
-/

namespace A070537.P519828097946199931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A340363 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A070537.P519828097946199931

noncomputable section

/-- A070537: Numbers k such that the k-th cyclotomic polynomial has more terms than the largest prime factor of k.

Offset 1, canonical program `A070537.P519828097946199931`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070537 (n : ℕ) : ℤ :=
  (A070537.P519828097946199931.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A070537.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070713.P188697954911876999

`∩[A028839(n+1), A050626(n+1)]`
-/

namespace A070713.P188697954911876999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028839 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A070713.P188697954911876999

noncomputable section

/-- A070713: Integers whose sum of digits as well as product of digits is a nonzero square.

Offset 1, canonical program `A070713.P188697954911876999`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 749 terms. -/
def A070713 (n : ℕ) : ℤ :=
  (A070713.P188697954911876999.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 749 terms. -/
def A070713.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070918.P2664675499846666847

`A062157(A025581(n)+1)*A260613(A061579(n))`
-/

namespace A070918.P2664675499846666847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A025581 n + 1).toNat * A260613 (A061579 n).toNat

end

end A070918.P2664675499846666847

noncomputable section

/-- A070918: Triangle of T(n,k) coefficients of polynomials with first n prime numbers as roots.

Offset 0, canonical program `A070918.P2664675499846666847`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1485 terms. -/
def A070918 (n : ℕ) : ℤ :=
  A070918.P2664675499846666847.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1485 terms. -/
def A070918.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A070949.P1002043794183417045

`Δ[A174868(n+1)]²-A071883(n+1)`
-/

namespace A070949.P1002043794183417045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174868 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - A071883 (n + 1)

end

end A070949.P1002043794183417045

noncomputable section

/-- A070949: Little Hankel transform of A002487.

Offset 0, canonical program `A070949.P1002043794183417045`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A070949 (n : ℕ) : ℤ :=
  A070949.P1002043794183417045.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A070949.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071035.P10958573247618889253

`A152905(comp[(n+1)²])%2`
-/

namespace A071035.P10958573247618889253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152905 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)) 2

end

end A071035.P10958573247618889253

noncomputable section

/-- A071035: Triangle read by rows giving successive states of cellular automaton generated by "Rule 126".

Offset 0, canonical program `A071035.P10958573247618889253`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9901 terms. -/
def A071035 (n : ℕ) : ℤ :=
  A071035.P10958573247618889253.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9901 terms. -/
def A071035.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071415.P2566619059295241614

`A033638(1+n+A083479(n))+n`
-/

namespace A071415.P2566619059295241614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 ((1 + n : ℤ) + A083479 n).toNat + (n : ℤ)

end

end A071415.P2566619059295241614

noncomputable section

/-- A071415: Maximal m such that all numbers in [0,m] are expressible as a*b + c with a + c <= n, b <= n and a,b,c nonnegative integers.

Offset 1, canonical program `A071415.P2566619059295241614`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4513 terms. -/
def A071415 (n : ℕ) : ℤ :=
  A071415.P2566619059295241614.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4513 terms. -/
def A071415.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071650.P17002798655539676693

`A071649(n+1)-A071648(n+1)`
-/

namespace A071650.P17002798655539676693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071649 (n + 1) - A071648 (n + 1)

end

end A071650.P17002798655539676693

noncomputable section

/-- A071650: Difference between sums of odd and even digits of n.

Offset 1, canonical program `A071650.P17002798655539676693`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071648, A071649, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A071650 (n : ℕ) : ℤ :=
  A071650.P17002798655539676693.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071648, A071649, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A071650.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A071718.P1631232272951733655

`A099376(n)+A071721(n)`
-/

namespace A071718.P1631232272951733655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 n + A071721 n

end

end A071718.P1631232272951733655

noncomputable section

/-- A071718: Expansion of (1+x^2*C)*C^3, where C = (1-(1-4*x)^(1/2))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A071718.P1631232272951733655`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. -/
def A071718 (n : ℕ) : ℤ :=
  A071718.P1631232272951733655.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. -/
def A071718.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071728.P8013549024474898456

`A099376(n)+A071731(n)`
-/

namespace A071728.P8013549024474898456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 n + A071731 n

end

end A071728.P8013549024474898456

noncomputable section

/-- A071728: Expansion of (1+x^3*C)*C^3, where C = (1-(1-4*x)^(1/2))/(2*x) is g.f. for Catalan numbers, A000108.

Offset 0, canonical program `A071728.P8013549024474898456`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. -/
def A071728 (n : ℕ) : ℤ :=
  A071728.P8013549024474898456.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. -/
def A071728.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071831.P2153084829713789991

`A071832(n)/24*A071833(n)`
-/

namespace A071831.P2153084829713789991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071832 n : ℚ) / 24 * (A071833 n : ℚ)

end

end A071831.P2153084829713789991

noncomputable section

/-- A071831: Frequency ratios for notes of C-major scale starting at c = 1 (numerators).

Offset 0, canonical program `A071831.P2153084829713789991`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2294 terms. -/
def A071831 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A071831.P2153084829713789991.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2294 terms. -/
def A071831.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071941.P10099421233231050487

`eq[Δ[A065357(n)], A323547(n+1)]+1`
-/

namespace A071941.P10099421233231050487
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065357 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323547 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n + 1

end

end A071941.P10099421233231050487

noncomputable section

/-- A071941: Nonprimes for which floor(2^n/n) is even.

Offset 1, canonical program `A071941.P10099421233231050487`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5826 terms. -/
def A071941 (n : ℕ) : ℤ :=
  (A071941.P10099421233231050487.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5826 terms. -/
def A071941.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071992.P361626822824395823

`∑[A016969(n)]%∑[A036554(n+1)]`
-/

namespace A071992.P361626822824395823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A071992.P361626822824395823

noncomputable section

/-- A071992: a(n) = 3*n^2 + 2*n - 4 * Sum_{k=1..n} A003159(k).

Offset 1, canonical program `A071992.P361626822824395823`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071992 (n : ℕ) : ℤ :=
  A071992.P361626822824395823.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071992.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072000.P3706059858088101648

`A072613(n+1)+A056811(n+1)`
-/

namespace A072000.P3706059858088101648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072613 (n + 1) + A056811 (n + 1)

end

end A072000.P3706059858088101648

noncomputable section

/-- A072000: Number of semiprimes (A001358) <= n.

Offset 1, canonical program `A072000.P3706059858088101648`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072613, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072000 (n : ℕ) : ℤ :=
  A072000.P3706059858088101648.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072613, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072000.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A072103.P10231616706393334233

`fp[A089361(n+1)]+1`
-/

namespace A072103.P10231616706393334233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089361 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A072103.P10231616706393334233

noncomputable section

/-- A072103: Sorted perfect powers a^b for a, b > 1 with duplication.

Offset 1, canonical program `A072103.P10231616706393334233`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. -/
def A072103 (n : ℕ) : ℤ :=
  (A072103.P10231616706393334233.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. -/
def A072103.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072107.P4445247393367006663

`n+1-A025528(n+1)+∑{#}[floor(log2(n+1))-1, A034387(floor((n+1)^(1/(#+1))))]`
-/

namespace A072107.P4445247393367006663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.log 2 (n + 1) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A025528 (n + 1) + ∑ k ∈ Finset.range (f1 n + 1).toNat, A034387 ⌊(n + 1 : ℝ) ^ (1 / (k + 1 : ℚ) : ℝ)⌋.toNat

end

end A072107.P4445247393367006663

noncomputable section

/-- A072107: a(n) = Sum_{k=1..n} A014963(k).

Offset 1, canonical program `A072107.P4445247393367006663`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, A034387, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A072107 (n : ℕ) : ℤ :=
  A072107.P4445247393367006663.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, A034387, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A072107.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A072284.P10214590110291181418

`record[A007913(A105570(n)+1)]`
-/

namespace A072284.P10214590110291181418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A105570 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072284.P10214590110291181418

noncomputable section

/-- A072284: Numbers k begins a new chain of squarefree integers. I.e., k is squarefree but k-1 is not.

Offset 1, canonical program `A072284.P10214590110291181418`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072284 (n : ℕ) : ℤ :=
  A072284.P10214590110291181418.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072284.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072305.P9337445029251176197

`fo[A085855(n)-1]`
-/

namespace A072305.P9337445029251176197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085855 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A072305.P9337445029251176197

noncomputable section

/-- A072305: a(n)-th Fibonacci number is the smallest Fibonacci number containing exactly n 1's.

Offset 1, canonical program `A072305.P9337445029251176197`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 452 terms. -/
def A072305 (n : ℕ) : ℤ :=
  (A072305.P9337445029251176197.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 452 terms. -/
def A072305.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072308.P12383140588170062510

`fo[A085858(n)-1]`
-/

namespace A072308.P12383140588170062510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085858 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A072308.P12383140588170062510

noncomputable section

/-- A072308: a(n)-th Fibonacci number is the smallest Fibonacci number containing exactly n 4's.

Offset 1, canonical program `A072308.P12383140588170062510`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 230 terms. -/
def A072308 (n : ℕ) : ℤ :=
  (A072308.P12383140588170062510.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 230 terms. -/
def A072308.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072309.P10632763556767031766

`fo[A085859(n)-1]`
-/

namespace A072309.P10632763556767031766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085859 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A072309.P10632763556767031766

noncomputable section

/-- A072309: a(n)-th Fibonacci number is the smallest Fibonacci number containing exactly n 5's.

Offset 1, canonical program `A072309.P10632763556767031766`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. -/
def A072309 (n : ℕ) : ℤ :=
  (A072309.P10632763556767031766.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. -/
def A072309.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072313.P14172806802047167930

`fo[A085863(n)-1]`
-/

namespace A072313.P14172806802047167930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085863 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A072313.P14172806802047167930

noncomputable section

/-- A072313: a(n)-th Fibonacci number is the smallest Fibonacci number containing exactly n 9's.

Offset 1, canonical program `A072313.P14172806802047167930`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 231 terms. -/
def A072313 (n : ℕ) : ℤ :=
  (A072313.P14172806802047167930.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 231 terms. -/
def A072313.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072437.P9080563627844174689

`lt[A140211(n+1), 2]+1`
-/

namespace A072437.P9080563627844174689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140211 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A072437.P9080563627844174689

noncomputable section

/-- A072437: Numbers with no prime factors of form 4*k+3.

Offset 1, canonical program `A072437.P9080563627844174689`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4318 terms. -/
def A072437 (n : ℕ) : ℤ :=
  (A072437.P9080563627844174689.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4318 terms. -/
def A072437.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072442.P7184464496823537247

`A055642(A211422(1+2*n))+n`
-/

namespace A072442.P7184464496823537247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A211422 (1 + 2 * n)).toNat + (n : ℤ)

end

end A072442.P7184464496823537247

noncomputable section

/-- A072442: Least k such that Sum_{i=1..k} cos(1/sqrt(i)) > n.

Offset 0, canonical program `A072442.P7184464496823537247`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 253 terms. -/
def A072442 (n : ℕ) : ℤ :=
  A072442.P7184464496823537247.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 253 terms. -/
def A072442.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072461.P3037339602671730277

`A028982(eq[1, A152677(n+1)%4]+1)`
-/

namespace A072461.P3037339602671730277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152677 (n + 1)) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028982 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A072461.P3037339602671730277

noncomputable section

/-- A072461: Numbers k such that sigma(k) == 1 (mod 4).

Offset 1, canonical program `A072461.P3037339602671730277`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4895 terms. -/
def A072461 (n : ℕ) : ℤ :=
  A072461.P3037339602671730277.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4895 terms. -/
def A072461.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072462.P1277985972236002111

`A028982(eq[3, A152677(n+1)%4]+1)`
-/

namespace A072462.P1277985972236002111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152677 (n + 1)) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028982 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A072462.P1277985972236002111

noncomputable section

/-- A072462: Numbers k such that sigma(k) == 3 (mod 4).

Offset 1, canonical program `A072462.P1277985972236002111`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5105 terms. -/
def A072462 (n : ℕ) : ℤ :=
  A072462.P1277985972236002111.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5105 terms. -/
def A072462.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072614.P16482730328586580813

`2*A111775(n+1)+3-a(n-1)` with `a(0)=1`
-/

namespace A072614.P16482730328586580813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A111775 (n + 1) + (3 - a (n - 1))

end

end A072614.P16482730328586580813

noncomputable section

/-- A072614: a(n) = Sum_{k = 1..n} (-1)^(n reduced mod k).

Offset 1, canonical program `A072614.P16482730328586580813`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072614 (n : ℕ) : ℤ :=
  A072614.P16482730328586580813.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072614.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072746.P10404751707285318814

`∑[A010051(A004757(n+1)-A074828(n+1))]`
-/

namespace A072746.P10404751707285318814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A004757 (n + 1) - A074828 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072746.P10404751707285318814

noncomputable section

/-- A072746: Number of pairs of primes (p, q) such that, for some integer k, (p+q)/2 = 2^k, 2^(k-1) < p < q, and p <= n.

Offset 1, canonical program `A072746.P10404751707285318814`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072746 (n : ℕ) : ℤ :=
  A072746.P10404751707285318814.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A072746.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A072918.P13812427544987107066

`A013632(A000203(n+1))`
-/

namespace A072918.P13812427544987107066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (A000203 (n + 1)).toNat

end

end A072918.P13812427544987107066

noncomputable section

/-- A072918: a(n) = p(n) - sigma(n), where p(n) is the least prime greater than sigma(n).

Offset 1, canonical program `A072918.P13812427544987107066`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013632, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072918 (n : ℕ) : ℤ :=
  A072918.P13812427544987107066.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013632, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A072918.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A073102.P7643878403766509078

`∩[A124826(n+1), A140535(n+1)]`
-/

namespace A073102.P7643878403766509078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A073102.P7643878403766509078

noncomputable section

/-- A073102: Primes of the form 210n + 1.

Offset 1, canonical program `A073102.P7643878403766509078`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2503 terms. -/
def A073102 (n : ℕ) : ℤ :=
  (A073102.P7643878403766509078.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2503 terms. -/
def A073102.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073247.P6192236413164132481

`record[A007913(A281192(n+1))]`
-/

namespace A073247.P6192236413164132481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A281192 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A073247.P6192236413164132481

noncomputable section

/-- A073247: Squarefree numbers k such that k-1 and k+1 are not squarefree.

Offset 1, canonical program `A073247.P6192236413164132481`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8246 terms. -/
def A073247 (n : ℕ) : ℤ :=
  A073247.P6192236413164132481.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8246 terms. -/
def A073247.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073278.P2371061609722676516

`A066325(A061579(n))*A097807(n)`
-/

namespace A073278.P2371061609722676516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066325 (A061579 n).toNat * A097807 n

end

end A073278.P2371061609722676516

noncomputable section

/-- A073278: Triangle read by rows. The triangle is constructed from the coefficients of the n-th derivative of the normal probability distribution function.

Offset 0, canonical program `A073278.P2371061609722676516`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7008 terms. -/
def A073278 (n : ℕ) : ℤ :=
  A073278.P2371061609722676516.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7008 terms. -/
def A073278.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073795.P4619599079645755495

`A131664(n+1)-xor(A131664(n+1), n)`
-/

namespace A073795.P4619599079645755495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131664 (n + 1) - Int.xor (A131664 (n + 1)) (n : ℤ)

end

end A073795.P4619599079645755495

noncomputable section

/-- A073795: Replace 8^k with (-8)^k in base 8 expansion of n.

Offset 0, canonical program `A073795.P4619599079645755495`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. -/
def A073795 (n : ℕ) : ℤ :=
  A073795.P4619599079645755495.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. -/
def A073795.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073881.P9072447237245531702

`A158611(2*∑[∑{e}[1+n, #]!%2])`
-/

namespace A073881.P9072447237245531702
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (2 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A073881.P9072447237245531702

noncomputable section

/-- A073881: a(n) = smallest number m (obviously prime) such that pi(m) = 2*pi(n).

Offset 1, canonical program `A073881.P9072447237245531702`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073881 (n : ℕ) : ℤ :=
  A073881.P9072447237245531702.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A073881.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074230.P11228100867499027670

`eq[A121238(n), A175629(n)]`
-/

namespace A074230.P11228100867499027670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121238 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175629 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A074230.P11228100867499027670

noncomputable section

/-- A074230: Numbers n such that A089509(n)=1.

Offset 1, canonical program `A074230.P11228100867499027670`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4289 terms. -/
def A074230 (n : ℕ) : ℤ :=
  (A074230.P11228100867499027670.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4289 terms. -/
def A074230.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074261.P16825806500781685750

`lt[0, A294448(n+1)]+1`
-/

namespace A074261.P16825806500781685750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A074261.P16825806500781685750

noncomputable section

/-- A074261: Positions in the Kolakoski sequence (A000002) when the number of 2's is greater than the number of 1's.

Offset 1, canonical program `A074261.P16825806500781685750`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4601 terms. -/
def A074261 (n : ℕ) : ℤ :=
  (A074261.P16825806500781685750.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4601 terms. -/
def A074261.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074287.P17554689060709443169

`2*(lt[A294448(2*(n+1)), 0]+1)`
-/

namespace A074287.P17554689060709443169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 (2 * (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A074287.P17554689060709443169

noncomputable section

/-- A074287: Even numbers n such that the partial sum of the Kolakoski sequence (A000002) at n is less than 3n/2.

Offset 1, canonical program `A074287.P17554689060709443169`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2191 terms. -/
def A074287 (n : ℕ) : ℤ :=
  (A074287.P17554689060709443169.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2191 terms. -/
def A074287.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A074299.P367097737369673042

`eq[2, A040001(A294448(n+2)²)]+2`
-/

namespace A074299.P367097737369673042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A294448 (n + 2) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A074299.P367097737369673042

noncomputable section

/-- A074299: Lengths of subsequences such that the first 'average' value (a[n]*1.5) is not achieved from the starting position in the Kolakoski sequence (A000002).

Offset 1, canonical program `A074299.P367097737369673042`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4342 terms. -/
def A074299 (n : ℕ) : ℤ :=
  (A074299.P367097737369673042.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4342 terms. -/
def A074299.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045322.P12367082732951431422

`∪[A045325(n+1), A045335(n+1)]`
-/

namespace A045322.P12367082732951431422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045325 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045335 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A045322.P12367082732951431422

noncomputable section

/-- A045322: Primes congruent to {0, 2, 3, 4, 6} (mod 7).

Offset 1, canonical program `A045322.P12367082732951431422`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045322 (n : ℕ) : ℤ :=
  (A045322.P12367082732951431422.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045322.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A049807.P8313610108641097684

`∑[A133755(n+1)+A084091(C(2, n))]`
-/

namespace A049807.P8313610108641097684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133755 (n + 1) + A084091 (Nat.choose 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A049807.P8313610108641097684

noncomputable section

/-- A049807: a(n)=number of Farey fractions of order n that are <=1/3; cf. A049805.

Offset 1, canonical program `A049807.P8313610108641097684`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 974 terms. -/
def A049807 (n : ℕ) : ℤ :=
  A049807.P8313610108641097684.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 974 terms. -/
def A049807.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A052177.P6834098607205460223

`4*a(n-1)+A005572(n-1)+A052178(n-1)` with `a(0)=0, a(1)=1, a(2)=8`
-/

namespace A052177.P6834098607205460223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 8] fun n a =>
  4 * a (n - 1) + A005572 (n - 1) + A052178 (n - 1)

end

end A052177.P6834098607205460223

noncomputable section

/-- A052177: Number of walks on simple cubic lattice (starting on the xy plane, never going below it and finishing a height 1 above it).

Offset 0, canonical program `A052177.P6834098607205460223`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052178, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A052177 (n : ℕ) : ℤ :=
  A052177.P6834098607205460223.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052178, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A052177.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A061312.P8913914461774213962

`A068106(n+1+2*A025581(n))`
-/

namespace A061312.P8913914461774213962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068106 ((n + 1 : ℤ) + 2 * A025581 n).toNat

end

end A061312.P8913914461774213962

noncomputable section

/-- A061312: Triangle T[n,m]: T[n,-1] = 0; T[0,0] = 0; T[n,0] = n*n!; T[n,m] = T[n,m-1] - T[n-1,m-1].

Offset 0, canonical program `A061312.P8913914461774213962`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2415 terms. -/
def A061312 (n : ℕ) : ℤ :=
  A061312.P8913914461774213962.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2415 terms. -/
def A061312.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063539.P7525961497144418

`fp[A333535(n+1)+1]+1`
-/

namespace A063539.P7525961497144418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333535 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A063539.P7525961497144418

noncomputable section

/-- A063539: Numbers n that are sqrt(n-1)-smooth: largest prime factor of n (=A006530(n)) < sqrt(n).

Offset 1, canonical program `A063539.P7525961497144418`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063539 (n : ℕ) : ℤ :=
  (A063539.P7525961497144418.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063539.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A063590.P3822903415728304602

`fo[A126207(n)-1]`
-/

namespace A063590.P3822903415728304602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126207 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A063590.P3822903415728304602

noncomputable section

/-- A063590: Smallest k such that 5^k has exactly n 5's in its decimal representation.

Offset 1, canonical program `A063590.P3822903415728304602`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 577 terms. -/
def A063590 (n : ℕ) : ℤ :=
  (A063590.P3822903415728304602.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 577 terms. -/
def A063590.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066049.P10553894766557076843

`A160697(n+2)`
-/

namespace A066049.P10553894766557076843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160697 (n + 2)

end

end A066049.P10553894766557076843

noncomputable section

/-- A066049: Numbers k such that 2*k^2 - 1 is a prime.

Offset 1, canonical program `A066049.P10553894766557076843`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A160697, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A066049 (n : ℕ) : ℤ :=
  A066049.P10553894766557076843.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A160697, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A066049.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A066436.P14967679808844480665

`∪[A090684(n+1), A264823(n+1)]`
-/

namespace A066436.P14967679808844480665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090684 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P14967679808844480665

noncomputable section

/-- A066436: Primes of the form 2*n^2 - 1.

Offset 1, canonical program `A066436.P14967679808844480665`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066436 (n : ℕ) : ℤ :=
  (A066436.P14967679808844480665.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066436.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A068822.P12092756705496627243

`gcd(n+1, A089186(n+1))`
-/

namespace A068822.P12092756705496627243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A089186 (n + 1))

end

end A068822.P12092756705496627243

noncomputable section

/-- A068822: a(n) = gcd(n,c(n)), where c(n) is the 10's complement of n.

Offset 1, canonical program `A068822.P12092756705496627243`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A089186, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A068822 (n : ℕ) : ℤ :=
  (A068822.P12092756705496627243.a (n - 1) : ℤ)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A089186, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A068822.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A071052.P6277287938658001086

`2*n+1-A118911(2*n)`
-/

namespace A071052.P6277287938658001086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - A118911 (2 * n)

end

end A071052.P6277287938658001086

noncomputable section

/-- A071052: Number of 0's in n-th row of triangle in A071036 (cellular automaton "Rule 150").

Offset 0, canonical program `A071052.P6277287938658001086`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A071052 (n : ℕ) : ℤ :=
  A071052.P6277287938658001086.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A071052.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A045920.P4151423795650373720

`floor(A115167(n+1)/2)`
-/

namespace A045920.P4151423795650373720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A115167 (n + 1) : ℚ) / 2⌋

end

end A045920.P4151423795650373720

noncomputable section

/-- A045920: Numbers m such that the factorizations of m..m+1 have the same number of primes (including multiplicities).

Offset 1, canonical program `A045920.P4151423795650373720`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045920 (n : ℕ) : ℤ :=
  A045920.P4151423795650373720.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A045920.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A047920.P13095747006716169112

`A068106(∑[char[∑[n]]]²-(n+1))`
-/

namespace A047920.P13095747006716169112
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068106 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A047920.P13095747006716169112

noncomputable section

/-- A047920: Triangular array formed from successive differences of factorial numbers.

Offset 0, canonical program `A047920.P13095747006716169112`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. -/
def A047920 (n : ℕ) : ℤ :=
  A047920.P13095747006716169112.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. -/
def A047920.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A050449.P3812122387069373176

`∑{d}[n+1, #]-A082052(n+1)`
-/

namespace A050449.P3812122387069373176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A082052 (n + 1)

end

end A050449.P3812122387069373176

noncomputable section

/-- A050449: a(n) = Sum_{d|n, d == 1 (mod 4)} d.

Offset 1, canonical program `A050449.P3812122387069373176`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050449 (n : ℕ) : ℤ :=
  A050449.P3812122387069373176.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A050449.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A051472.P14650939250664835705

`A028317(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A051472.P14650939250664835705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028317 n : ℚ) / 2

end

end A051472.P14650939250664835705

noncomputable section

/-- A051472: a(n) = A028317(n)/2.

Offset 0, canonical program `A051472.P14650939250664835705`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A028317, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A051472 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A051472.P14650939250664835705.a n)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A028317, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A051472.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A055945.P5963763732554067333

`a(floor(n/2))+n-A038572(n)` with `a(0)=0`
-/

namespace A055945.P5963763732554067333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ) - A038572 n

end

end A055945.P5963763732554067333

noncomputable section

/-- A055945: a(n) = n - (reversal of base-2 digits of n) (and then the result is written in base 10).

Offset 0, canonical program `A055945.P5963763732554067333`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055945 (n : ℕ) : ℤ :=
  A055945.P5963763732554067333.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A055945.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056172.P4823837235628316593

`A000720(n+1)-A056171(n+1)`
-/

namespace A056172.P4823837235628316593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - A056171 (n + 1)

end

end A056172.P4823837235628316593

noncomputable section

/-- A056172: Number of non-unitary prime divisors of n!.

Offset 1, canonical program `A056172.P4823837235628316593`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056171, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A056172 (n : ℕ) : ℤ :=
  A056172.P4823837235628316593.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056171, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A056172.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A056536.P15475188742304027796

`A091995(A056537(A091995(n+1)))`
-/

namespace A056536.P15475188742304027796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091995 (A056537 (A091995 (n + 1)).toNat).toNat

end

end A056536.P15475188742304027796

noncomputable section

/-- A056536: Mapping from half-antidiagonal reading of the triangle (as used in A028297) to the column-by-column reading of the triangular tables.

Offset 1, canonical program `A056536.P15475188742304027796`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5111 terms. -/
def A056536 (n : ℕ) : ℤ :=
  A056536.P15475188742304027796.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5111 terms. -/
def A056536.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A056672.P11089533315272226003

`2^A056171(n+1)`
-/

namespace A056672.P11089533315272226003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A056171 (n + 1) : ℤ)

end

end A056672.P11089533315272226003

noncomputable section

/-- A056672: Number of unitary and squarefree divisors of n! Also, number of divisors of the special squarefree part of n!, A055773(n).

Offset 1, canonical program `A056672.P11089533315272226003`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056171, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A056672 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A056672.P11089533315272226003.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056171, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A056672.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A059485.P2045085870398299258

`lt[1, A035218(n+1)]+1`
-/

namespace A059485.P2045085870398299258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035218 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A059485.P2045085870398299258

noncomputable section

/-- A059485: Highest prime factor is greater than 3.

Offset 1, canonical program `A059485.P2045085870398299258`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059485 (n : ℕ) : ℤ :=
  (A059485.P2045085870398299258.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A059485.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A060832.P6221694055297476933

`a(n-1)+A055881(n)` with `a(0)=0`
-/

namespace A060832.P6221694055297476933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A055881 n

end

end A060832.P6221694055297476933

noncomputable section

/-- A060832: a(n) = Sum_{k>0} floor(n/k!).

Offset 0, canonical program `A060832.P6221694055297476933`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060832 (n : ℕ) : ℤ :=
  A060832.P6221694055297476933.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A060832.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A063657.P9374789070347928920

`A377809(n+1)+1+n`
-/

namespace A063657.P9374789070347928920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377809 (n + 1) + 1 + (n : ℤ)

end

end A063657.P9374789070347928920

noncomputable section

/-- A063657: Numbers whose truncated square root is unequal to rounded square root.

Offset 1, canonical program `A063657.P9374789070347928920`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063657 (n : ℕ) : ℤ :=
  A063657.P9374789070347928920.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063657.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A064866.P4672307026795007307

`A345018(n+1)+1-A074279(n+1)`
-/

namespace A064866.P4672307026795007307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345018 (n + 1) + (1 - A074279 (n + 1))

end

end A064866.P4672307026795007307

noncomputable section

/-- A064866: Write numbers 1, then 1 up to 2^2, then 1 up to 3^2, then 1 up to 4^2 and so on.

Offset 1, canonical program `A064866.P4672307026795007307`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064866 (n : ℕ) : ℤ :=
  A064866.P4672307026795007307.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A064866.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A065368.P10396429566823086888

`2*A053735(n)-A053830(n)`
-/

namespace A065368.P10396429566823086888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053735 n - A053830 n

end

end A065368.P10396429566823086888

noncomputable section

/-- A065368: Alternating sum of ternary digits in n. Replace 3^k with (-1)^k in ternary expansion of n.

Offset 0, canonical program `A065368.P10396429566823086888`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053830, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A065368 (n : ℕ) : ℤ :=
  A065368.P10396429566823086888.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053830, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A065368.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A067535.P7822610676121949191

`fp[A007913(n+1)]+1`
-/

namespace A067535.P7822610676121949191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A067535.P7822610676121949191

noncomputable section

/-- A067535: Smallest squarefree number >= n.

Offset 1, canonical program `A067535.P7822610676121949191`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067535 (n : ℕ) : ℤ :=
  (A067535.P7822610676121949191.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A067535.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A073575.P7103665367580094078

`A007489(A055881(n+1))`
-/

namespace A073575.P7103665367580094078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007489 (A055881 (n + 1)).toNat

end

end A073575.P7103665367580094078

noncomputable section

/-- A073575: Sum of factorial numbers dividing n.

Offset 1, canonical program `A073575.P7103665367580094078`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A073575 (n : ℕ) : ℤ :=
  A073575.P7103665367580094078.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A073575.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A073642.P15123079599203656975

`A029931(floor(n/2))`
-/

namespace A073642.P15123079599203656975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 ⌊(n : ℚ) / 2⌋.toNat

end

end A073642.P15123079599203656975

noncomputable section

/-- A073642: Replace 2^k in the binary representation of n with k (i.e., if n = 2^b + 2^c + 2^d + ... then a(n) = b + c + d + ...).

Offset 0, canonical program `A073642.P15123079599203656975`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A029931, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A073642 (n : ℕ) : ℤ :=
  A073642.P15123079599203656975.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A029931, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A073642.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A049076.P17652482635542047239

`1+A078442(n+1)`
-/

namespace A049076.P17652482635542047239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A078442 (n + 1)

end

end A049076.P17652482635542047239

noncomputable section

/-- A049076: Number of steps in the prime index chain for the n-th prime.

Offset 1, canonical program `A049076.P17652482635542047239`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A078442, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A049076 (n : ℕ) : ℤ :=
  A049076.P17652482635542047239.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A078442, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A049076.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A050926.P6020126411824028661

`A007088(A007908(n+1))`
-/

namespace A050926.P6020126411824028661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A007908 (n + 1)).toNat

end

end A050926.P6020126411824028661

noncomputable section

/-- A050926: Binary representation of A007908(n).

Offset 1, canonical program `A050926.P6020126411824028661`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050926 (n : ℕ) : ℤ :=
  A050926.P6020126411824028661.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A050926.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A054238.P17285390839564699796

`A000695(row(n)-col(n))+2*A000695(col(n))`
-/

namespace A054238.P17285390839564699796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) + 2 * A000695 (SequenceMachineLib.triCol n)

end

end A054238.P17285390839564699796

noncomputable section

/-- A054238: Array read by downward antidiagonals: T(i,j) = bits of binary expansion of i interleaved with that of j.

Offset 0, canonical program `A054238.P17285390839564699796`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A054238 (n : ℕ) : ℤ :=
  A054238.P17285390839564699796.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A054238.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A055473.P15962732397737186787

`A007088(A011557(n))`
-/

namespace A055473.P15962732397737186787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A011557 n).toNat

end

end A055473.P15962732397737186787

noncomputable section

/-- A055473: Powers of ten written in base 2.

Offset 0, canonical program `A055473.P15962732397737186787`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055473 (n : ℕ) : ℤ :=
  A055473.P15962732397737186787.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055473.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A055770.P17364502794158349110

`A000142(A055881(n+1))`
-/

namespace A055770.P17364502794158349110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (A055881 (n + 1)).toNat

end

end A055770.P17364502794158349110

noncomputable section

/-- A055770: Largest factorial number which divides n.

Offset 1, canonical program `A055770.P17364502794158349110`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055770 (n : ℕ) : ℤ :=
  A055770.P17364502794158349110.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A055770.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A058042.P316197935502930513

`A007088(A061561(n))`
-/

namespace A058042.P316197935502930513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A061561 n).toNat

end

end A058042.P316197935502930513

noncomputable section

/-- A058042: Trajectory of binary number 10110 under the operation 'Reverse and Add!' carried out in base 2.

Offset 0, canonical program `A058042.P316197935502930513`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A058042 (n : ℕ) : ℤ :=
  A058042.P316197935502930513.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A058042.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A058935.P12228211487064375496

`a(n-1)*10^A029837(n+1)+A007088(n)` with `a(0)=0`
-/

namespace A058935.P12228211487064375496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) * (10 : ℚ) ^ (A029837 (n + 1) : ℤ) + (A007088 n : ℚ)

end

end A058935.P12228211487064375496

noncomputable section

/-- A058935: Concatenation of first n binary numbers.

Offset 0, canonical program `A058935.P12228211487064375496`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A058935 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A058935.P12228211487064375496.a n)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A058935.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A062846.P15925224058452454034

`record[gcd(n, A000695(n))]`
-/

namespace A062846.P15925224058452454034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A000695 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A062846.P15925224058452454034

noncomputable section

/-- A062846: When expressed in base 2 and then interpreted in base 4, is a multiple of the original number.

Offset 1, canonical program `A062846.P15925224058452454034`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A062846 (n : ℕ) : ℤ :=
  (A062846.P15925224058452454034.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A062846.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A062880.P2055745413581106128

`2*A000695(n)`
-/

namespace A062880.P2055745413581106128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000695 n

end

end A062880.P2055745413581106128

noncomputable section

/-- A062880: Zero together with the numbers which can be written as a sum of distinct odd powers of 2.

Offset 0, canonical program `A062880.P2055745413581106128`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A062880 (n : ℕ) : ℤ :=
  A062880.P2055745413581106128.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A062880.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A063009.P15492951971823313216

`A007088(n)²`
-/

namespace A063009.P15492951971823313216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n ^ 2

end

end A063009.P15492951971823313216

noncomputable section

/-- A063009: Write n in binary then square as if written in base 10.

Offset 0, canonical program `A063009.P15492951971823313216`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063009 (n : ℕ) : ℤ :=
  A063009.P15492951971823313216.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A063009.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A066335.P8130112585318921616

`A007088(xor(3, 3+n))`
-/

namespace A066335.P8130112585318921616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (Nat.xor 3 (3 + n))

end

end A066335.P8130112585318921616

noncomputable section

/-- A066335: Binary string which equals n when 1's and 2's bits have negative weights.

Offset 0, canonical program `A066335.P8130112585318921616`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066335 (n : ℕ) : ℤ :=
  A066335.P8130112585318921616.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A066335.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071562.P5214642878803367351

`lt[0, A347950(n+1)]+1`
-/

namespace A071562.P5214642878803367351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347950 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A071562.P5214642878803367351

noncomputable section

/-- A071562: Numbers n such that the sum of the middle divisors of n (A071090) is not zero.

Offset 1, canonical program `A071562.P5214642878803367351`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071562 (n : ℕ) : ℤ :=
  (A071562.P5214642878803367351.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A071562.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A071998.P8978306300852152956

`A007088(A007088(n))`
-/

namespace A071998.P8978306300852152956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A007088 n).toNat

end

end A071998.P8978306300852152956

noncomputable section

/-- A071998: Write n in binary, interpret that as a decimal number, convert back to binary.

Offset 0, canonical program `A071998.P8978306300852152956`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A071998 (n : ℕ) : ℤ :=
  A071998.P8978306300852152956.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A071998.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A063735.P13700721079844602380

`∩[A204826(n+1), n²]`
-/

namespace A063735.P13700721079844602380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204826 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A063735.P13700721079844602380

noncomputable section

/-- A063735: Square deficient numbers.

Offset 1, canonical program `A063735.P13700721079844602380`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6751 terms. -/
def A063735 (n : ℕ) : ℤ :=
  (A063735.P13700721079844602380.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6751 terms. -/
def A063735.provenance : SequenceMachineLib.Provenance := .conjectured

