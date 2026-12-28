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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import SequenceMachineLib.Triangle

/-!
# Canonical definitions

Each definition is given by its canonical program and only uses definitions written before it.
-/

/-! ## A000010.P4673923239450215316

`A173557(n+1)*A003557(n+1)`
-/

namespace A000010.P4673923239450215316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173557 (n + 1) * A003557 (n + 1)

end

end A000010.P4673923239450215316

noncomputable section

/-- A000010: Euler totient function phi(n): count numbers <= n and prime to n.

Offset 1, canonical program `A000010.P4673923239450215316`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A000010.anchor (n : ℕ) (hn : 1 ≤ n) : A000010 n = (Nat.totient n : ℤ)` in `Proof.A000.A000010`. -/
def A000010 (n : ℕ) : ℤ :=
  A000010.P4673923239450215316.a (n - 1)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A000010.anchor (n : ℕ) (hn : 1 ≤ n) : A000010 n = (Nat.totient n : ℤ)` in `Proof.A000.A000010`. -/
def A000010.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A000031.P16543801865445953573

`∑{d}[n, A059966(#)]+1`
-/

namespace A000031.P16543801865445953573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A059966 d + 1

end

end A000031.P16543801865445953573

noncomputable section

/-- A000031: Number of n-bead necklaces with 2 colors when turning over is not allowed; also number of output sequences from a simple n-stage cycling shift register; also number of binary irreducible polynomials whose degree divides n.

Offset 0, canonical program `A000031.P16543801865445953573`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. -/
def A000031 (n : ℕ) : ℤ :=
  A000031.P16543801865445953573.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. -/
def A000031.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000069.P3917626109476666468

`2*(n+1)-1-A000120(n)%2`
-/

namespace A000069.P3917626109476666468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - 1 - Int.tmod (A000120 n) 2

end

end A000069.P3917626109476666468

noncomputable section

/-- A000069: Odious numbers: numbers with an odd number of 1's in their binary expansion.

Offset 1, canonical program `A000069.P3917626109476666468`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A000069.anchor (n : ℕ) (hn : 1 ≤ n) : A000069 n = (Nat.nth (fun k => Odd (Nat.digits 2 k).sum) (n - 1) : ℤ)` in `Proof.A000.A000069`. -/
def A000069 (n : ℕ) : ℤ :=
  A000069.P3917626109476666468.a (n - 1)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A000069.anchor (n : ℕ) (hn : 1 ≤ n) : A000069 n = (Nat.nth (fun k => Odd (Nat.digits 2 k).sum) (n - 1) : ℤ)` in `Proof.A000.A000069`. -/
def A000069.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A000082.P16648937404349228138

`A181797(n+1)*A003557(n+1)`
-/

namespace A000082.P16648937404349228138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181797 (n + 1) * A003557 (n + 1)

end

end A000082.P16648937404349228138

noncomputable section

/-- A000082: a(n) = n^2*Product_{p|n} (1 + 1/p).

Offset 1, canonical program `A000082.P16648937404349228138`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000082 (n : ℕ) : ℤ :=
  A000082.P16648937404349228138.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000082.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000089.P6732950680245443794

`A350872(A026741(n+1))`
-/

namespace A000089.P6732950680245443794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350872 (A026741 (n + 1)).toNat

end

end A000089.P6732950680245443794

noncomputable section

/-- A000089: Number of solutions to x^2 + 1 == 0 (mod n).

Offset 1, canonical program `A000089.P6732950680245443794`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A000089 (n : ℕ) : ℤ :=
  A000089.P6732950680245443794.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A000089.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000114.P6295081017958207204

`A001615(n+2)*A023022(n+2)`
-/

namespace A000114.P6295081017958207204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 2) * A023022 (n + 2)

end

end A000114.P6295081017958207204

noncomputable section

/-- A000114: Number of cusps of principal congruence subgroup Gamma^{hat}(n).

Offset 2, canonical program `A000114.P6295081017958207204`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A000114 (n : ℕ) : ℤ :=
  A000114.P6295081017958207204.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A000114.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000184.P18437926326760812806

`2*A029887(n)`
-/

namespace A000184.P18437926326760812806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A029887 n

end

end A000184.P18437926326760812806

noncomputable section

/-- A000184: Number of genus 0 rooted maps with 3 faces with n vertices.

Offset 2, canonical program `A000184.P18437926326760812806`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000184 (n : ℕ) : ℤ :=
  A000184.P18437926326760812806.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000184.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000358.P4499196172782148842

`∑{d}[1+n, A006206(#)]`
-/

namespace A000358.P4499196172782148842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A006206 d

end

end A000358.P4499196172782148842

noncomputable section

/-- A000358: Number of binary necklaces of length n with no subsequence 00, excluding the necklace "0".

Offset 1, canonical program `A000358.P4499196172782148842`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 491 terms. -/
def A000358 (n : ℕ) : ℤ :=
  A000358.P4499196172782148842.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 491 terms. -/
def A000358.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000360.P16123140622544761321

`A002487(1+n)-A284556(1+n)`
-/

namespace A000360.P16123140622544761321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (1 + n) - A284556 (1 + n)

end

end A000360.P16123140622544761321

noncomputable section

/-- A000360: Distribution of nonempty triangles inside a fractal rep-4-tile.

Offset 0, canonical program `A000360.P16123140622544761321`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000360 (n : ℕ) : ℤ :=
  A000360.P16123140622544761321.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000360.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000377.P184209413050086787

`A192013(C(2, n)+n)`
-/

namespace A000377.P184209413050086787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192013 (Nat.choose 2 n + n)

end

end A000377.P184209413050086787

noncomputable section

/-- A000377: Expansion of f(-q^3) * f(-q^8) * chi(-q^12) / chi(-q) in powers of q where chi(), f() are Ramanujan theta functions.

Offset 0, canonical program `A000377.P184209413050086787`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A000377 (n : ℕ) : ℤ :=
  A000377.P184209413050086787.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A000377.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000430.P3476626595135912415

`∪[A000040(n+1), A001248(n+1)]`
-/

namespace A000430.P3476626595135912415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A000430.P3476626595135912415

noncomputable section

/-- A000430: Primes and squares of primes.

Offset 1, canonical program `A000430.P3476626595135912415`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A000430 (n : ℕ) : ℤ :=
  (A000430.P3476626595135912415.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A000430.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000555.P14295671492867056046

`A000551(n+5)-(n+5)*(n+4)*(2^(n+3)-1)`
-/

namespace A000555.P14295671492867056046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000551 (n + 5) - ((n + 5) * (n + 4) : ℤ) * ((2 ^ (n + 3) : ℤ) - 1)

end

end A000555.P14295671492867056046

noncomputable section

/-- A000555: Number of labeled trees of diameter 4 with n nodes.

Offset 5, canonical program `A000555.P14295671492867056046`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000555 (n : ℕ) : ℤ :=
  A000555.P14295671492867056046.a (n - 5)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000555.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000670.P17492951284329218794

`∑{#}[n, A131689(C(n+1, 2)+#)]`
-/

namespace A000670.P17492951284329218794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A131689 (Nat.choose (n + 1) 2 + k)

end

end A000670.P17492951284329218794

noncomputable section

/-- A000670: Fubini numbers: number of preferential arrangements of n labeled elements; or number of weak orders on n labeled elements; or number of ordered partitions of [n].

Offset 0, canonical program `A000670.P17492951284329218794`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000670 (n : ℕ) : ℤ :=
  A000670.P17492951284329218794.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000670.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000685.P11202949326319641245

`1/3*A191371(n+1)`
-/

namespace A000685.P11202949326319641245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * (A191371 (n + 1) : ℚ)

end

end A000685.P11202949326319641245

noncomputable section

/-- A000685: Number of 3-colored labeled graphs on n nodes, divided by 3.

Offset 1, canonical program `A000685.P11202949326319641245`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000685 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A000685.P11202949326319641245.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000685.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000704.P18194243516802683645

`A048099(round(acot(n)+n))+1`
-/

namespace A000704.P18194243516802683645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048099 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat + 1

end

end A000704.P18194243516802683645

noncomputable section

/-- A000704: Number of degree-n even permutations of order dividing 2.

Offset 0, canonical program `A000704.P18194243516802683645`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. -/
def A000704 (n : ℕ) : ℤ :=
  A000704.P18194243516802683645.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. -/
def A000704.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000740.P14835443835842648949

`A027375(n+1)/2`
-/

namespace A000740.P14835443835842648949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027375 (n + 1) : ℚ) / 2

end

end A000740.P14835443835842648949

noncomputable section

/-- A000740: Number of 2n-bead balanced binary necklaces of fundamental period 2n, equivalent to reversed complement; also Dirichlet convolution of b_n=2^(n-1) with mu(n); also number of components of Mandelbrot set corresponding to Julia sets with an attractive n-cycle.

Offset 1, canonical program `A000740.P14835443835842648949`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000740 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A000740.P14835443835842648949.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000740.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000741.P6152185288410453869

`A161680(n)-A344574(n+1)`
-/

namespace A000741.P6152185288410453869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n - A344574 (n + 1)

end

end A000741.P6152185288410453869

noncomputable section

/-- A000741: Number of compositions of n into 3 ordered relatively prime parts.

Offset 1, canonical program `A000741.P6152185288410453869`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A000741 (n : ℕ) : ℤ :=
  A000741.P6152185288410453869.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A000741.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000788.P8338375810879423652

`A083741(n+1)+A136013(n+1)`
-/

namespace A000788.P8338375810879423652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083741 (n + 1) + A136013 (n + 1)

end

end A000788.P8338375810879423652

noncomputable section

/-- A000788: Total number of 1's in binary expansions of 0, ..., n.

Offset 0, canonical program `A000788.P8338375810879423652`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A083741, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A000788 (n : ℕ) : ℤ :=
  A000788.P8338375810879423652.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A083741, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A000788.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A000849.P3482926112530532576

`A000720(A002110(n))`
-/

namespace A000849.P3482926112530532576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A002110 n).toNat

end

end A000849.P3482926112530532576

noncomputable section

/-- A000849: Number of primes <= product of first n primes, A002110(n).

Offset 0, canonical program `A000849.P3482926112530532576`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000849 (n : ℕ) : ℤ :=
  A000849.P3482926112530532576.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000849.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000879.P11642258310759995278

`A000720(A001248(n+1))`
-/

namespace A000879.P11642258310759995278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A001248 (n + 1)).toNat

end

end A000879.P11642258310759995278

noncomputable section

/-- A000879: Number of primes < prime(n)^2.

Offset 1, canonical program `A000879.P11642258310759995278`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000879 (n : ℕ) : ℤ :=
  A000879.P11642258310759995278.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000879.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000894.P14882200328801433490

`(n+1)*A000891(n)`
-/

namespace A000894.P14882200328801433490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000891 n

end

end A000894.P14882200328801433490

noncomputable section

/-- A000894: a(n) = (2*n)!*(2*n+1)! / ((n+1)! * n!^3).

Offset 0, canonical program `A000894.P14882200328801433490`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000894 (n : ℕ) : ℤ :=
  A000894.P14882200328801433490.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A000894.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A000912.P8618321589124851233

`2*A007123(n+1)-A063886(n)`
-/

namespace A000912.P8618321589124851233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007123 (n + 1) - A063886 n

end

end A000912.P8618321589124851233

noncomputable section

/-- A000912: Expansion of (sqrt(1-4x^2) - sqrt(1-4x))/(2x).

Offset 0, canonical program `A000912.P8618321589124851233`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A000912 (n : ℕ) : ℤ :=
  A000912.P8618321589124851233.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A000912.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000925.P5258766593392703248

`A010052(2*n)+2*A025426(2*n)`
-/

namespace A000925.P5258766593392703248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (2 * n) + 2 * A025426 (2 * n)

end

end A000925.P5258766593392703248

noncomputable section

/-- A000925: Number of ordered ways of writing n as a sum of 2 squares of nonnegative integers.

Offset 0, canonical program `A000925.P5258766593392703248`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A000925 (n : ℕ) : ℤ :=
  A000925.P5258766593392703248.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A000925.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A000977.P17233491019449324668

`lt[2, A259936(n+1)]+1`
-/

namespace A000977.P17233491019449324668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259936 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A000977.P17233491019449324668

noncomputable section

/-- A000977: Numbers that are divisible by at least three different primes.

Offset 1, canonical program `A000977.P17233491019449324668`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9966 terms. -/
def A000977 (n : ℕ) : ℤ :=
  (A000977.P17233491019449324668.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9966 terms. -/
def A000977.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001000.P11683531770071818407

`A033638(A083479(n)+1+n)+C(2, n+2)`
-/

namespace A001000.P11683531770071818407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 (A083479 n + 1 + (n : ℤ)).toNat + (Nat.choose 2 (n + 2) : ℤ)

end

end A001000.P11683531770071818407

noncomputable section

/-- A001000: a(n) = least m such that if a/b < c/d where a,b,c,d are integers in [0,n], then a/b < k/m < c/d for some integer k.

Offset 1, canonical program `A001000.P11683531770071818407`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5071 terms. -/
def A001000 (n : ℕ) : ℤ :=
  A001000.P11683531770071818407.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5071 terms. -/
def A001000.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001194.P16880401916862481852

`A059366(C(n+3, 2)+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A001194.P16880401916862481852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059366 (Nat.choose (n + 3) 2 + 2)

end

end A001194.P16880401916862481852

noncomputable section

/-- A001194: a(n) = A059366(n,n-2) = A059366(n,2) for n >= 2, where the triangle A059366 arises in the expansion of a trigonometric integral.

Offset 2, canonical program `A001194.P16880401916862481852`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001194 (n : ℕ) : ℤ :=
  A001194.P16880401916862481852.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001194.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001196.P5634847783591410852

`3*A000695(n)`
-/

namespace A001196.P5634847783591410852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000695 n

end

end A001196.P5634847783591410852

noncomputable section

/-- A001196: Double-bitters: only even length runs in binary expansion.

Offset 0, canonical program `A001196.P5634847783591410852`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001196 (n : ℕ) : ℤ :=
  A001196.P5634847783591410852.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001196.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A001283.P9612674106324682864

`(A108872(n+1)+1)*A003057(n+2)`
-/

namespace A001283.P9612674106324682864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108872 (n + 1) + 1) * A003057 (n + 2)

end

end A001283.P9612674106324682864

noncomputable section

/-- A001283: Triangle read by rows, in which row n consists of n(n+m) for m = 1 .. n-1.

Offset 2, canonical program `A001283.P9612674106324682864`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A001283 (n : ℕ) : ℤ :=
  A001283.P9612674106324682864.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A001283.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001301.P3059956819678304744

`A001299(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001301.P3059956819678304744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A001299 n + a (n - 2)

end

end A001301.P3059956819678304744

noncomputable section

/-- A001301: Number of ways of making change for n cents using coins of 1, 2, 5, 10, 25 cents.

Offset 0, canonical program `A001301.P3059956819678304744`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3821 terms. -/
def A001301 (n : ℕ) : ℤ :=
  A001301.P3059956819678304744.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3821 terms. -/
def A001301.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001302.P10756465463552222817

`∑{#}[floor(n/2), A001300(n-2*#)]`
-/

namespace A001302.P10756465463552222817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A001300 (n - 2 * k)

end

end A001302.P10756465463552222817

noncomputable section

/-- A001302: Number of ways of making change for n cents using coins of 1, 2, 5, 10, 25, 50 cents.

Offset 0, canonical program `A001302.P10756465463552222817`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001300, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001302 (n : ℕ) : ℤ :=
  A001302.P10756465463552222817.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001300, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001302.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A001307.P15031898288533116587

`∑[A358206(n)]`
-/

namespace A001307.P15031898288533116587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P15031898288533116587

noncomputable section

/-- A001307: Expansion of 1/(1-x)^2/(1-x^2)/(1-x^4)/(1-x^10)/(1-x^20).

Offset 0, canonical program `A001307.P15031898288533116587`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4496 terms. -/
def A001307 (n : ℕ) : ℤ :=
  A001307.P15031898288533116587.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4496 terms. -/
def A001307.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001343.P10963800703982998926

`A001300(floor(n/2))*A079998(n)`
-/

namespace A001343.P10963800703982998926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 ⌊(n : ℚ) / 2⌋.toNat * A079998 n

end

end A001343.P10963800703982998926

noncomputable section

/-- A001343: Number of (unordered) ways of making change for n cents using coins of 5, 10, 20, 50, 100 cents.

Offset 0, canonical program `A001343.P10963800703982998926`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4545 terms. -/
def A001343 (n : ℕ) : ℤ :=
  A001343.P10963800703982998926.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4545 terms. -/
def A001343.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001461.P2203661050360847127

`∑[A006206(1+n)]`
-/

namespace A001461.P2203661050360847127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006206 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001461.P2203661050360847127

noncomputable section

/-- A001461: Partial sums of A006206.

Offset 1, canonical program `A001461.P2203661050360847127`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 489 terms. -/
def A001461 (n : ℕ) : ℤ :=
  A001461.P2203661050360847127.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 489 terms. -/
def A001461.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001481.P5191009309182040448

`lt[0, A229062(n)]`
-/

namespace A001481.P5191009309182040448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229062 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A001481.P5191009309182040448

noncomputable section

/-- A001481: Numbers that are the sum of 2 squares.

Offset 1, canonical program `A001481.P5191009309182040448`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A001481 (n : ℕ) : ℤ :=
  (A001481.P5191009309182040448.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A001481.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001556.P2048726826330034795

`A001555(n)+A001019(n)`
-/

namespace A001556.P2048726826330034795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001555 n + A001019 n

end

end A001556.P2048726826330034795

noncomputable section

/-- A001556: a(n) = 1^n + 2^n + ... + 9^n.

Offset 0, canonical program `A001556.P2048726826330034795`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001556 (n : ℕ) : ℤ :=
  A001556.P2048726826330034795.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001556.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001559.P3290663552833298120

`A001558(n+1)-A104629(n+1)`
-/

namespace A001559.P3290663552833298120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001558 (n + 1) - A104629 (n + 1)

end

end A001559.P3290663552833298120

noncomputable section

/-- A001559: a(0) = 1, a(1) = 4; thereafter a(n)*(2n + 10) - a(n-1)*(11n + 35) + a(n-2)*(8n + 2) + a(n-3)*(15n + 7) + a(n-4)*(4n - 2) = 0.

Offset 0, canonical program `A001559.P3290663552833298120`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A001559 (n : ℕ) : ℤ :=
  A001559.P3290663552833298120.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A001559.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001713.P2493112064695772112

`A001712(n)+(n+5)*a(n-1)` with `a(0)=1`
-/

namespace A001713.P2493112064695772112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001712 n + (n + 5 : ℤ) * a (n - 1)

end

end A001713.P2493112064695772112

noncomputable section

/-- A001713: Generalized Stirling numbers, [n+6,6]_3.

Offset 0, canonical program `A001713.P2493112064695772112`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001713 (n : ℕ) : ℤ :=
  A001713.P2493112064695772112.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001713.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001718.P453844881199876727

`A001717(n)+(n+6)*a(n-1)` with `a(0)=1`
-/

namespace A001718.P453844881199876727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001717 n + (n + 6 : ℤ) * a (n - 1)

end

end A001718.P453844881199876727

noncomputable section

/-- A001718: Generalized Stirling numbers, [n+7,7]_4.

Offset 0, canonical program `A001718.P453844881199876727`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001718 (n : ℕ) : ℤ :=
  A001718.P453844881199876727.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001718.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001737.P2090765106335531527

`A007088(A000290(n))`
-/

namespace A001737.P2090765106335531527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A000290 n).toNat

end

end A001737.P2090765106335531527

noncomputable section

/-- A001737: Squares written in base 2.

Offset 0, canonical program `A001737.P2090765106335531527`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001737 (n : ℕ) : ℤ :=
  A001737.P2090765106335531527.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001737.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A001739.P9226811658137719673

`A007090(A000290(n))`
-/

namespace A001739.P9226811658137719673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (A000290 n).toNat

end

end A001739.P9226811658137719673

noncomputable section

/-- A001739: Squares written in base 4.

Offset 0, canonical program `A001739.P9226811658137719673`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001739 (n : ℕ) : ℤ :=
  A001739.P9226811658137719673.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001739.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A001740.P16160893690820092194

`A007091(A000290(n))`
-/

namespace A001740.P16160893690820092194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 (A000290 n).toNat

end

end A001740.P16160893690820092194

noncomputable section

/-- A001740: Squares written in base 5.

Offset 0, canonical program `A001740.P16160893690820092194`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001740 (n : ℕ) : ℤ :=
  A001740.P16160893690820092194.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A001740.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A001745.P975196731566456235

`lt[0, A064692(n)]`
-/

namespace A001745.P975196731566456235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064692 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A001745.P975196731566456235

noncomputable section

/-- A001745: Numbers such that at least one digit contains a loop (version 2). Also called "holey" or "holy" numbers.

Offset 1, canonical program `A001745.P975196731566456235`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A001745 (n : ℕ) : ℤ :=
  (A001745.P975196731566456235.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A001745.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001751.P12650919447307229598

`record[(2-A010051(n+1))*A006530(n+1)]`
-/

namespace A001751.P12650919447307229598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A010051 (n + 1)) * A006530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001751.P12650919447307229598

noncomputable section

/-- A001751: Primes together with primes multiplied by 2.

Offset 1, canonical program `A001751.P12650919447307229598`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A001751 (n : ℕ) : ℤ :=
  A001751.P12650919447307229598.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A001751.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001756.P15098701838407518474

`A059366(C(n+4, 2)+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A001756.P15098701838407518474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059366 (Nat.choose (n + 4) 2 + 3)

end

end A001756.P15098701838407518474

noncomputable section

/-- A001756: a(n) = A059366(n,n-3) = A059366(n,3) for n >= 3, where the triangle A059366 arises from the expansion of a trigonometric integral.

Offset 3, canonical program `A001756.P15098701838407518474`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001756 (n : ℕ) : ℤ :=
  A001756.P15098701838407518474.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001756.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001800.P4077882143259750461

`(n+1)*C(2*n+2, n+1)/2^A000120(n+2)`
-/

namespace A001800.P4077882143259750461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * Nat.choose (2 * n + 2) (n + 1) : ℚ) / (2 : ℚ) ^ (A000120 (n + 2) : ℤ)

end

end A001800.P4077882143259750461

noncomputable section

/-- A001800: Diagonal 2 of triangle A100258 comprising coefficients of Legendre polynomials.

Offset 0, canonical program `A001800.P4077882143259750461`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001800 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A001800.P4077882143259750461.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001800.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001803.P12627378217154944539

`(2*n+1)!/(n!²*2^A000120(n))`
-/

namespace A001803.P12627378217154944539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n + 1) : ℚ) / ((Nat.factorial n ^ 2 : ℚ) * (2 : ℚ) ^ (A000120 n : ℤ))

end

end A001803.P12627378217154944539

noncomputable section

/-- A001803: Numerators in expansion of (1 - x)^(-3/2).

Offset 0, canonical program `A001803.P12627378217154944539`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001803 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A001803.P12627378217154944539.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001803.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001826.P1518250824516108745

`A001227(n+1)-A001842(n+1)`
-/

namespace A001826.P1518250824516108745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) - A001842 (n + 1)

end

end A001826.P1518250824516108745

noncomputable section

/-- A001826: Number of divisors of n of the form 4k+1.

Offset 1, canonical program `A001826.P1518250824516108745`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001826 (n : ℕ) : ℤ :=
  A001826.P1518250824516108745.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001826.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001855.P10537031409435003354

`A123753(n)-(n+1)`
-/

namespace A001855.P10537031409435003354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123753 n - (n + 1 : ℤ)

end

end A001855.P10537031409435003354

noncomputable section

/-- A001855: Sorting numbers: maximum number of comparisons for sorting n elements by binary insertion.

Offset 1, canonical program `A001855.P10537031409435003354`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001855 (n : ℕ) : ℤ :=
  A001855.P10537031409435003354.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001855.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A001925.P1594397707320357394

`∑[∑[∑[A023610(n)]]]`
-/

namespace A001925.P1594397707320357394
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023610 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001925.P1594397707320357394

noncomputable section

/-- A001925: From rook polynomials.

Offset 0, canonical program `A001925.P1594397707320357394`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 461 terms. -/
def A001925 (n : ℕ) : ℤ :=
  A001925.P1594397707320357394.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 461 terms. -/
def A001925.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A001966.P7022639990780230216

`A001965(n)+4*n+2`
-/

namespace A001966.P7022639990780230216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001965 n + (4 * n : ℤ) + 2

end

end A001966.P7022639990780230216

noncomputable section

/-- A001966: v-pile counts for the 4-Wythoff game with i=2.

Offset 0, canonical program `A001966.P7022639990780230216`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001966 (n : ℕ) : ℤ :=
  A001966.P7022639990780230216.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A001966.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002006.P2854081906013505443

`A002005(n+1)-2*A002005(n)`
-/

namespace A002006.P2854081906013505443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002005 (n + 1) - 2 * A002005 n

end

end A002006.P2854081906013505443

noncomputable section

/-- A002006: Number of rooted planar maps with 2n trivalent vertices and a root vertex of valence 4.

Offset 0, canonical program `A002006.P2854081906013505443`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002006 (n : ℕ) : ℤ :=
  A002006.P2854081906013505443.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002006.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002007.P2262516697418602775

`A002005(n+2)-4*A002005(n+1)-∑{#}[n, A002005(#)*A002005(n-#)]`
-/

namespace A002007.P2262516697418602775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002005 (n + 2) - 4 * A002005 (n + 1) - ∑ k ∈ Finset.range (f1 n + 1), A002005 k * A002005 (n - k)

end

end A002007.P2262516697418602775

noncomputable section

/-- A002007: Number of rooted planar maps with 2n+1 trivalent vertices and a root vertex of valence 5.

Offset 0, canonical program `A002007.P2262516697418602775`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002007 (n : ℕ) : ℤ :=
  A002007.P2262516697418602775.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002007.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002008.P10654145671765203324

`A002005(n+2)-6*A002005(n+1)-3*∑{#}[n, A002005(#)*A002005(n-#)]`
-/

namespace A002008.P10654145671765203324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002005 (n + 2) - 6 * A002005 (n + 1) - 3 * (∑ k ∈ Finset.range (f1 n + 1), A002005 k * A002005 (n - k))

end

end A002008.P10654145671765203324

noncomputable section

/-- A002008: Number of rooted planar maps with 2n trivalent vertices and a root vertex of valence 6.

Offset 0, canonical program `A002008.P10654145671765203324`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002008 (n : ℕ) : ℤ :=
  A002008.P10654145671765203324.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002008.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002083.P16911449439644419362

`A005257(n-1)-a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A002083.P16911449439644419362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A005257 (n - 1) - a (n - 1)

end

end A002083.P16911449439644419362

noncomputable section

/-- A002083: Narayana-Zidek-Capell numbers: a(n) = 1 for n <= 2. Otherwise a(2n) = 2a(2n-1), a(2n+1) = 2a(2n) - a(n).

Offset 1, canonical program `A002083.P16911449439644419362`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A002083 (n : ℕ) : ℤ :=
  A002083.P16911449439644419362.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A002083.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002129.P14132575705783117531

`A000593(n+1)-A146076(n+1)`
-/

namespace A002129.P14132575705783117531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (n + 1) - A146076 (n + 1)

end

end A002129.P14132575705783117531

noncomputable section

/-- A002129: Generalized sum of divisors function: excess of sum of odd divisors of n over sum of even divisors of n.

Offset 1, canonical program `A002129.P14132575705783117531`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002129 (n : ℕ) : ℤ :=
  A002129.P14132575705783117531.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002129.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002191.P9732241169647202108

`eq[1, A175192(n+1)]+1`
-/

namespace A002191.P9732241169647202108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175192 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A002191.P9732241169647202108

noncomputable section

/-- A002191: Possible values for sum of divisors of n.

Offset 1, canonical program `A002191.P9732241169647202108`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A002191 (n : ℕ) : ℤ :=
  (A002191.P9732241169647202108.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A002191.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002246.P240694436588019048

`A000007(n)+2*A140434(n+1)`
-/

namespace A002246.P240694436588019048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A140434 (n + 1)

end

end A002246.P240694436588019048

noncomputable section

/-- A002246: a(1) = 3; for n > 1, a(n) = 4*phi(n); given a rational number r = p/q, where q>0, (p,q)=1, define its height to be max{|p|,q}; then a(n) = number of rational numbers of height n.

Offset 1, canonical program `A002246.P240694436588019048`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A002246 (n : ℕ) : ℤ :=
  A002246.P240694436588019048.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A002246.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002251.P8899938186717577679

`A019444(n+1)-1`
-/

namespace A002251.P8899938186717577679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019444 (n + 1) - 1

end

end A002251.P8899938186717577679

noncomputable section

/-- A002251: Start with the nonnegative integers; then swap L(k) and U(k) for all k >= 1, where L = A000201, U = A001950 (lower and upper Wythoff sequences).

Offset 0, canonical program `A002251.P8899938186717577679`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A019444, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A002251 (n : ℕ) : ℤ :=
  A002251.P8899938186717577679.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A019444, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A002251.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A002441.P17499156723092439294

`A007094(A000290(n+1))`
-/

namespace A002441.P17499156723092439294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 (A000290 (n + 1)).toNat

end

end A002441.P17499156723092439294

noncomputable section

/-- A002441: Squares written in base 8.

Offset 1, canonical program `A002441.P17499156723092439294`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007094, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A002441 (n : ℕ) : ℤ :=
  A002441.P17499156723092439294.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007094, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A002441.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A002442.P13203077275270554307

`A007095(A000290(n+1))`
-/

namespace A002442.P13203077275270554307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (A000290 (n + 1)).toNat

end

end A002442.P13203077275270554307

noncomputable section

/-- A002442: Squares written in base 9.

Offset 1, canonical program `A002442.P13203077275270554307`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007095, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A002442 (n : ℕ) : ℤ :=
  A002442.P13203077275270554307.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007095, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A002442.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A002483.P17529204388127574909

`A000122(n)*A340944(n)`
-/

namespace A002483.P17529204388127574909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n * A340944 n

end

end A002483.P17529204388127574909

noncomputable section

/-- A002483: Expansion of Jacobi theta function {theta_1}'(q) in powers of q^(1/4).

Offset 0, canonical program `A002483.P17529204388127574909`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A002483 (n : ℕ) : ℤ :=
  A002483.P17529204388127574909.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A002483.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002547.P4051207743041525238

`A001008(n+1)/gcd(A001008(n+1), A145979(n))`
-/

namespace A002547.P4051207743041525238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001008 (n + 1) : ℚ) / (Int.gcd (A001008 (n + 1)) (A145979 n) : ℚ)

end

end A002547.P4051207743041525238

noncomputable section

/-- A002547: Numerator of the n-th harmonic number H(n) divided by (n+1); a(n) = A001008(n) / ((n+1)*A002805(n)).

Offset 1, canonical program `A002547.P4051207743041525238`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A002547 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A002547.P4051207743041525238.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A002547.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002587.P15528568919996854647

`A006530(A000051(n))`
-/

namespace A002587.P15528568919996854647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000051 n).toNat

end

end A002587.P15528568919996854647

noncomputable section

/-- A002587: Largest prime factor of 2^n + 1.

Offset 0, canonical program `A002587.P15528568919996854647`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002587 (n : ℕ) : ℤ :=
  A002587.P15528568919996854647.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002587.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002595.P16312294971091469907

`A046161(n)*A056617(n)`
-/

namespace A002595.P16312294971091469907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046161 n * A056617 n

end

end A002595.P16312294971091469907

noncomputable section

/-- A002595: Denominators of Taylor series expansion of arcsin(x). Also arises from arccos(x), arccsc(x), arcsec(x), arcsinh(x).

Offset 0, canonical program `A002595.P16312294971091469907`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 164 terms. -/
def A002595 (n : ℕ) : ℤ :=
  A002595.P16312294971091469907.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 164 terms. -/
def A002595.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002596.P3328782122912407983

`A182122(2*n)/A001316(n)`
-/

namespace A002596.P3328782122912407983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182122 (2 * n) : ℚ) / (A001316 n : ℚ)

end

end A002596.P3328782122912407983

noncomputable section

/-- A002596: Numerators in expansion of sqrt(1+x). Absolute values give numerators in expansion of sqrt(1-x).

Offset 0, canonical program `A002596.P3328782122912407983`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A002596 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A002596.P3328782122912407983.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A002596.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002622.P588810453114800994

`a(n-1)+A001401(n)` with `a(0)=1`
-/

namespace A002622.P588810453114800994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A001401 n

end

end A002622.P588810453114800994

noncomputable section

/-- A002622: Number of partitions of at most n into at most 5 parts.

Offset 0, canonical program `A002622.P588810453114800994`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002622 (n : ℕ) : ℤ :=
  A002622.P588810453114800994.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002622.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002633.P11551127520850215426

`∑{#}[n, A213170(#)*A269953(C(n+1, 2)+#)]`
-/

namespace A002633.P11551127520850215426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A213170 k * A269953 (Nat.choose (n + 1) 2 + k)

end

end A002633.P11551127520850215426

noncomputable section

/-- A002633: Related to discordant permutations.

Offset 0, canonical program `A002633.P11551127520850215426`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A269953, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A002633 (n : ℕ) : ℤ :=
  A002633.P11551127520850215426.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A269953, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A002633.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A002695.P1761537967106017533

`(n+2)*(n+1)*A001003(n+1)/2`
-/

namespace A002695.P1761537967106017533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 2) * (n + 1) : ℤ) * A001003 (n + 1) : ℚ) / 2

end

end A002695.P1761537967106017533

noncomputable section

/-- A002695: P_n'(3), where P_n is n-th Legendre polynomial.

Offset 1, canonical program `A002695.P1761537967106017533`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002695 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A002695.P1761537967106017533.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002695.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002734.P13802522267690957899

`A007913(A000037(n+1))`
-/

namespace A002734.P13802522267690957899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A000037 (n + 1)).toNat

end

end A002734.P13802522267690957899

noncomputable section

/-- A002734: Remove squares!

Offset 1, canonical program `A002734.P13802522267690957899`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002734 (n : ℕ) : ℤ :=
  A002734.P13802522267690957899.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002734.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A002898.P17277293279969462671

`∑{#}[n, (-1)^(n-#)*C(n, #)*A172634(#)]`
-/

namespace A002898.P17277293279969462671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A172634 k : ℚ)

end

end A002898.P17277293279969462671

noncomputable section

/-- A002898: Number of n-step closed paths on hexagonal lattice.

Offset 0, canonical program `A002898.P17277293279969462671`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. -/
def A002898 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A002898.P17277293279969462671.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. -/
def A002898.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002938.P3662205475546252278

`abs(A077119(1+n))`
-/

namespace A002938.P3662205475546252278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A077119 (1 + n)|

end

end A002938.P3662205475546252278

noncomputable section

/-- A002938: The minimal sequence from solving n^3 - m^2 = a(n).

Offset 1, canonical program `A002938.P3662205475546252278`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A002938 (n : ℕ) : ℤ :=
  A002938.P3662205475546252278.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A002938.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A002941.P6570335642059118853

`2*a(n-1)-a(n-3)+A002940(n+1)+A002940(n)` with `a(0)=1, a(1)=7, a(2)=29`
-/

namespace A002941.P6570335642059118853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 29] fun n a =>
  2 * a (n - 1) - a (n - 3) + A002940 (n + 1) + A002940 n

end

end A002941.P6570335642059118853

noncomputable section

/-- A002941: Arrays of dumbbells.

Offset 1, canonical program `A002941.P6570335642059118853`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002941 (n : ℕ) : ℤ :=
  A002941.P6570335642059118853.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A002941.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A003021.P3961287160256763782

`A006530(A062397(n))`
-/

namespace A003021.P3961287160256763782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A062397 n).toNat

end

end A003021.P3961287160256763782

noncomputable section

/-- A003021: Largest prime factor of 10^n + 1.

Offset 0, canonical program `A003021.P3961287160256763782`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003021 (n : ℕ) : ℤ :=
  A003021.P3961287160256763782.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003021.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A003136.P7368168797160153222

`lt[0, A353816(n)]`
-/

namespace A003136.P7368168797160153222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A003136.P7368168797160153222

noncomputable section

/-- A003136: Loeschian numbers: numbers of the form x^2 + xy + y^2; norms of vectors in A2 lattice.

Offset 1, canonical program `A003136.P7368168797160153222`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A003136 (n : ℕ) : ℤ :=
  (A003136.P7368168797160153222.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A003136.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A003156.P13416231378439649425

`A079523(n+1)-n`
-/

namespace A003156.P13416231378439649425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079523 (n + 1) - (n : ℤ)

end

end A003156.P13416231378439649425

noncomputable section

/-- A003156: A self-generating sequence (see Comments for definition).

Offset 1, canonical program `A003156.P13416231378439649425`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A079523, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003156 (n : ℕ) : ℤ :=
  A003156.P13416231378439649425.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A079523, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003156.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A003157.P4569272790691930079

`A036554(n+1)+n+1`
-/

namespace A003157.P4569272790691930079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1) + (n + 1 : ℤ)

end

end A003157.P4569272790691930079

noncomputable section

/-- A003157: A self-generating sequence (see Comments in A003156 for the definition).

Offset 1, canonical program `A003157.P4569272790691930079`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036554, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003157 (n : ℕ) : ℤ :=
  A003157.P4569272790691930079.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036554, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003157.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A003161.P12475606283530709950

`∑{#}[n, A120730(C(n+1, 2)+#)^3]`
-/

namespace A003161.P12475606283530709950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A120730 (Nat.choose (n + 1) 2 + k) ^ 3

end

end A003161.P12475606283530709950

noncomputable section

/-- A003161: A binomial coefficient sum.

Offset 0, canonical program `A003161.P12475606283530709950`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A120730, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003161 (n : ℕ) : ℤ :=
  A003161.P12475606283530709950.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A120730, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003161.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A003248.P3702745666258538692

`A000201(A003234(n+1))+n+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A003248.P3702745666258538692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A003234 (n + 1)).toNat + (n + 1 : ℤ)

end

end A003248.P3702745666258538692

noncomputable section

/-- A003248: a(n) = A000201(A003234(n)) + n.

Offset 1, canonical program `A003248.P3702745666258538692`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003234, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003248 (n : ℕ) : ℤ :=
  A003248.P3702745666258538692.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003234, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003248.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A003249.P1849405920755166335

`A001950(A003234(n+1))+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A003249.P1849405920755166335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A003234 (n + 1)).toNat + 1

end

end A003249.P1849405920755166335

noncomputable section

/-- A003249: a(n) = A001950(A003234(n)) + 1.

Offset 1, canonical program `A003249.P1849405920755166335`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003234, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003249 (n : ℕ) : ℤ :=
  A003249.P1849405920755166335.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003234, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003249.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A003250.P7693034182181294889

`ceil(1/ϕ²*A003231(A003234(n+1)))`
-/

namespace A003250.P7693034182181294889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈1 / Real.goldenRatio ^ 2 * (A003231 (A003234 (n + 1)).toNat : ℝ)⌉

end

end A003250.P7693034182181294889

noncomputable section

/-- A003250: The number m such that A001950(m) = A003231(A003234(n)).

Offset 1, canonical program `A003250.P7693034182181294889`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003234, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003250 (n : ℕ) : ℤ :=
  A003250.P7693034182181294889.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003234, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003250.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A003256.P16678740995948322813

`A003623(n+1)-A003247(A000201(n+1))`
-/

namespace A003256.P16678740995948322813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (n + 1) - A003247 (A000201 (n + 1)).toNat

end

end A003256.P16678740995948322813

noncomputable section

/-- A003256: a(n) is the number m such that A242094(m) = A001950(n).

Offset 1, canonical program `A003256.P16678740995948322813`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6180 terms. -/
def A003256 (n : ℕ) : ℤ :=
  A003256.P16678740995948322813.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6180 terms. -/
def A003256.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A003402.P1085761914811690435

`A001401(n)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A003402.P1085761914811690435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A001401 n + a (n - 3)

end

end A003402.P1085761914811690435

noncomputable section

/-- A003402: G.f.: 1/((1-x)*(1-x^2)*(1-x^3)^2*(1-x^4)*(1-x^5)).

Offset 0, canonical program `A003402.P1085761914811690435`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A003402 (n : ℕ) : ℤ :=
  A003402.P1085761914811690435.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A003402.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A003440.P3133282849402852093

`A000007(n)+A091964(n)-A004148(n)`
-/

namespace A003440.P3133282849402852093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A091964 n - A004148 n)

end

end A003440.P3133282849402852093

noncomputable section

/-- A003440: Number of binary vectors with restricted repetitions.

Offset 0, canonical program `A003440.P3133282849402852093`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 243 terms. -/
def A003440 (n : ℕ) : ℤ :=
  A003440.P3133282849402852093.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 243 terms. -/
def A003440.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A003451.P6940275346258853187

`A006584(n+3)-A027656(n)`
-/

namespace A003451.P6940275346258853187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006584 (n + 3) - A027656 n

end

end A003451.P6940275346258853187

noncomputable section

/-- A003451: Number of nonequivalent dissections of an n-gon into 3 polygons by nonintersecting diagonals up to rotation.

Offset 5, canonical program `A003451.P6940275346258853187`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003451 (n : ℕ) : ℤ :=
  A003451.P6940275346258853187.a (n - 5)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003451.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A003605.P2942983274760748228

`n+A006166(n)`
-/

namespace A003605.P2942983274760748228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A006166 n

end

end A003605.P2942983274760748228

noncomputable section

/-- A003605: Unique monotonic sequence of nonnegative integers satisfying a(a(n)) = 3n.

Offset 0, canonical program `A003605.P2942983274760748228`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A006166, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003605 (n : ℕ) : ℤ :=
  A003605.P2942983274760748228.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A006166, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A003605.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A003618.P13026029624803149677

`A151799(10^(n+1))`
-/

namespace A003618.P13026029624803149677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (10 ^ (n + 1))

end

end A003618.P13026029624803149677

noncomputable section

/-- A003618: Largest n-digit prime.

Offset 1, canonical program `A003618.P13026029624803149677`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003618 (n : ℕ) : ℤ :=
  A003618.P13026029624803149677.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003618.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A003755.P15968671754711060225

`A001109(n+1)*A049684(n+1)`
-/

namespace A003755.P15968671754711060225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 (n + 1) * A049684 (n + 1)

end

end A003755.P15968671754711060225

noncomputable section

/-- A003755: Number of spanning trees in S_4 X P_n.

Offset 1, canonical program `A003755.P15968671754711060225`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003755 (n : ℕ) : ℤ :=
  A003755.P15968671754711060225.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003755.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A003761.P174387184741111402

`3*A006238(n+1)*A001109(n+1)`
-/

namespace A003761.P174387184741111402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006238 (n + 1) * A001109 (n + 1)

end

end A003761.P174387184741111402

noncomputable section

/-- A003761: Number of spanning trees in D_4 X P_n.

Offset 1, canonical program `A003761.P174387184741111402`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003761 (n : ℕ) : ℤ :=
  A003761.P174387184741111402.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A003761.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A003973.P4846480468008244812

`A000203(A003961(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A003973.P4846480468008244812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A003961 (n + 1)).toNat

end

end A003973.P4846480468008244812

noncomputable section

/-- A003973: Inverse Möbius transform of A003961; a(n) = sigma(A003961(n)), where A003961 shifts the prime factorization of n one step towards the larger primes.

Offset 1, canonical program `A003973.P4846480468008244812`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A003961(n+1))` (program `A003973.P4846480468008244812`, by `A003973.P4846480468008244812.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A003973 (n : ℕ) : ℤ :=
  A003973.P4846480468008244812.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A003961(n+1))` (program `A003973.P4846480468008244812`, by `A003973.P4846480468008244812.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A003973.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A003985.P15061473656309770427

`and(A002260(n+1), A004736(n+1))`
-/

namespace A003985.P15061473656309770427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002260 (n + 1)) (A004736 (n + 1))

end

end A003985.P15061473656309770427

noncomputable section

/-- A003985: Triangle with subscripts (1,1),(2,1),(1,2),(3,1),(2,2),(1,3), etc. in which entry (i,j) is i AND j.

Offset 1, canonical program `A003985.P15061473656309770427`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A003985 (n : ℕ) : ℤ :=
  A003985.P15061473656309770427.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A003985.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A003988.P17998764845825661795

`floor(A004736(n+1)/A002260(n+1))`
-/

namespace A003988.P17998764845825661795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004736 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)⌋

end

end A003988.P17998764845825661795

noncomputable section

/-- A003988: Triangle with subscripts (1,1),(2,1),(1,2),(3,1),(2,2),(1,3), etc. in which entry (i,j) is [ i/j ].

Offset 1, canonical program `A003988.P17998764845825661795`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A003988 (n : ℕ) : ℤ :=
  A003988.P17998764845825661795.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A003988.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004080.P11497575846285057357

`record[A002387(A028242(n))-A000038(n)]`
-/

namespace A004080.P11497575846285057357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002387 (A028242 n).toNat - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A004080.P11497575846285057357

noncomputable section

/-- A004080: Least k such that H(k) >= n, where H(k) is the harmonic number Sum_{i=1..k} 1/i.

Offset 0, canonical program `A004080.P11497575846285057357`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A004080 (n : ℕ) : ℤ :=
  A004080.P11497575846285057357.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A004080.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004081.P11618291931040014165

`lt[A226895(n+2), A226895(2*(n+1))]+2`
-/

namespace A004081.P11618291931040014165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226895 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226895 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A004081.P11618291931040014165

noncomputable section

/-- A004081: a(n) = n-th positive integer such that only one integer lies between exp(s(m)) and exp(s(m+1)), where s(m) = 1 + 1/2 + 1/3 + . . . + 1/m.

Offset 1, canonical program `A004081.P11618291931040014165`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1095 terms. -/
def A004081 (n : ℕ) : ℤ :=
  (A004081.P11618291931040014165.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1095 terms. -/
def A004081.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004084.P5990171731736367185

`ceil(A004082(n+1)/2)`
-/

namespace A004084.P5990171731736367185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A004082 (n + 1) : ℚ) / 2⌉

end

end A004084.P5990171731736367185

noncomputable section

/-- A004084: a(n) = n-th positive integer k such that tan(k-1) <= 0 and tan(k) > 0.

Offset 1, canonical program `A004084.P5990171731736367185`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004084 (n : ℕ) : ℤ :=
  A004084.P5990171731736367185.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004084.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004130.P4035814024961052107

`A004981(n)/A000079(A000120(n))`
-/

namespace A004130.P4035814024961052107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004981 n : ℚ) / (A000079 (A000120 n).toNat : ℚ)

end

end A004130.P4035814024961052107

noncomputable section

/-- A004130: Numerators in expansion of (1-x)^{-1/4}.

Offset 0, canonical program `A004130.P4035814024961052107`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A004130 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A004130.P4035814024961052107.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A004130.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004198.P12357337643379645634

`A003986(n)-A003987(n)`
-/

namespace A004198.P12357337643379645634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003986 n - A003987 n

end

end A004198.P12357337643379645634

noncomputable section

/-- A004198: Table of x AND y, where (x,y) = (0,0),(0,1),(1,0),(0,2),(1,1),(2,0),...

Offset 0, canonical program `A004198.P12357337643379645634`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004198 (n : ℕ) : ℤ :=
  A004198.P12357337643379645634.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004198.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004199.P14394472422688968774

`floor(A002260(n+1)/A004736(n+1))`
-/

namespace A004199.P14394472422688968774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002260 (n + 1) : ℚ) / (A004736 (n + 1) : ℚ)⌋

end

end A004199.P14394472422688968774

noncomputable section

/-- A004199: Table of [ x/y ], where (x,y) = (1,1),(1,2),(2,1),(1,3),(2,2),(3,1),...

Offset 1, canonical program `A004199.P14394472422688968774`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004199 (n : ℕ) : ℤ :=
  A004199.P14394472422688968774.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004199.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004201.P3444704990256805059

`A004202(n+1)-A002024(n+1)`
-/

namespace A004201.P3444704990256805059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004202 (n + 1) - A002024 (n + 1)

end

end A004201.P3444704990256805059

noncomputable section

/-- A004201: Accept one, reject one, accept two, reject two, ...

Offset 1, canonical program `A004201.P3444704990256805059`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004201 (n : ℕ) : ℤ :=
  A004201.P3444704990256805059.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004201.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A004207.P9379893475422078749

`A062028(a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A004207.P9379893475422078749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A062028 (a (n - 1)).toNat

end

end A004207.P9379893475422078749

noncomputable section

/-- A004207: a(0) = 1, a(n) = sum of digits of all previous terms.

Offset 0, canonical program `A004207.P9379893475422078749`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004207 (n : ℕ) : ℤ :=
  A004207.P9379893475422078749.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004207.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A004216.P11701108540860389608

`A055642(n+1)-1`
-/

namespace A004216.P11701108540860389608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (n + 1) - 1

end

end A004216.P11701108540860389608

noncomputable section

/-- A004216: a(n) = floor(log_10(n)).

Offset 1, canonical program `A004216.P11701108540860389608`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A004216.anchor (n : ℕ) (hn : 1 ≤ n) : A004216 n = Nat.log 10 n` in `Proof.A004.A004216`. -/
def A004216 (n : ℕ) : ℤ :=
  A004216.P11701108540860389608.a (n - 1)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A004216.anchor (n : ℕ) (hn : 1 ≤ n) : A004216 n = Nat.log 10 n` in `Proof.A004.A004216`. -/
def A004216.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A004268.P4371925752054289060

`A004270(n+1)-A043545(n)`
-/

namespace A004268.P4371925752054289060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004270 (n + 1) - A043545 n

end

end A004268.P4371925752054289060

noncomputable section

/-- A004268: a(n) = floor(10000*log_2(n)).

Offset 1, canonical program `A004268.P4371925752054289060`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004268 (n : ℕ) : ℤ :=
  A004268.P4371925752054289060.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004268.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004426.P7142668766808473070

`floor(A007953(n)/A055642(n))`
-/

namespace A004426.P7142668766808473070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007953 n : ℚ) / (A055642 n : ℚ)⌋

end

end A004426.P7142668766808473070

noncomputable section

/-- A004426: Arithmetic mean of digits of n (rounded down).

Offset 0, canonical program `A004426.P7142668766808473070`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004426 (n : ℕ) : ℤ :=
  A004426.P7142668766808473070.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004426.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A004427.P8245107043003752294

`ceil(A007953(n)/A055642(n))`
-/

namespace A004427.P8245107043003752294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007953 n : ℚ) / (A055642 n : ℚ)⌉

end

end A004427.P8245107043003752294

noncomputable section

/-- A004427: Arithmetic mean of digits of n (rounded up).

Offset 0, canonical program `A004427.P8245107043003752294`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004427 (n : ℕ) : ℤ :=
  A004427.P8245107043003752294.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004427.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A004428.P6931604967134641074

`floor(root(A007954(n), A055642(n)))`
-/

namespace A004428.P6931604967134641074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007954 n : ℝ) ^ (1 / (A055642 n : ℝ))⌋

end

end A004428.P6931604967134641074

noncomputable section

/-- A004428: Geometric mean of digits of n (rounded down).

Offset 0, canonical program `A004428.P6931604967134641074`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004428 (n : ℕ) : ℤ :=
  A004428.P6931604967134641074.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004428.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004430.P11810127236053750403

`ceil(root(A007954(n), A055642(n)))`
-/

namespace A004430.P11810127236053750403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007954 n : ℝ) ^ (1 / (A055642 n : ℝ))⌉

end

end A004430.P11810127236053750403

noncomputable section

/-- A004430: Geometric mean of digits of n (rounded up).

Offset 0, canonical program `A004430.P11810127236053750403`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004430 (n : ℕ) : ℤ :=
  A004430.P11810127236053750403.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004430.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004435.P8512248828130465738

`filter[A004439(n+1), A049240(#)]`
-/

namespace A004435.P8512248828130465738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004439 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A004435.P8512248828130465738

noncomputable section

/-- A004435: Positive integers that are not the sum of 2 distinct square integers.

Offset 1, canonical program `A004435.P8512248828130465738`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9937 terms. -/
def A004435 (n : ℕ) : ℤ :=
  A004435.P8512248828130465738.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9937 terms. -/
def A004435.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004488.P15486159278781190577

`abs(A168237(A300222(n))-n-n)`
-/

namespace A004488.P15486159278781190577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A168237 (A300222 n).toNat - (n : ℤ) - (n : ℤ)|

end

end A004488.P15486159278781190577

noncomputable section

/-- A004488: Tersum n + n.

Offset 0, canonical program `A004488.P15486159278781190577`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004488 (n : ℕ) : ℤ :=
  A004488.P15486159278781190577.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004488.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004494.P1693956114602232970

`A004493(A004482(n))`
-/

namespace A004494.P1693956114602232970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004493 (A004482 n).toNat

end

end A004494.P1693956114602232970

noncomputable section

/-- A004494: Tersum n + 5.

Offset 0, canonical program `A004494.P1693956114602232970`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004494 (n : ℕ) : ℤ :=
  A004494.P1693956114602232970.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004494.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004497.P12311121835574932766

`A004496(A004482(n))`
-/

namespace A004497.P12311121835574932766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004496 (A004482 n).toNat

end

end A004497.P12311121835574932766

noncomputable section

/-- A004497: Tersum n + 8.

Offset 0, canonical program `A004497.P12311121835574932766`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004497 (n : ℕ) : ℤ :=
  A004497.P12311121835574932766.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004497.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004541.P13526906007645996510

`A084188(2*n)%4`
-/

namespace A004541.P13526906007645996510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A084188 (2 * n)) 4

end

end A004541.P13526906007645996510

noncomputable section

/-- A004541: Expansion of sqrt(2) in base 4.

Offset 1, canonical program `A004541.P13526906007645996510`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A004541 (n : ℕ) : ℤ :=
  A004541.P13526906007645996510.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. -/
def A004541.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004545.P12399132687633140930

`and(7, A084188(3*n))`
-/

namespace A004545.P12399132687633140930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (A084188 (3 * n))

end

end A004545.P12399132687633140930

noncomputable section

/-- A004545: Expansion of sqrt(2) in base 8.

Offset 1, canonical program `A004545.P12399132687633140930`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. -/
def A004545 (n : ℕ) : ℤ :=
  A004545.P12399132687633140930.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. -/
def A004545.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004547.P3854672842645069455

`gcd(2, A293325(n))-1`
-/

namespace A004547.P3854672842645069455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A293325 n) : ℤ) - 1

end

end A004547.P3854672842645069455

noncomputable section

/-- A004547: Expansion of sqrt(3) in base 2.

Offset 1, canonical program `A004547.P3854672842645069455`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A004547 (n : ℕ) : ℤ :=
  A004547.P3854672842645069455.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A004547.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004563.P10581778296416500836

`A004609(2*n+3)+2*A004609(2*(n+1))`
-/

namespace A004563.P10581778296416500836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004609 (2 * n + 3) + 2 * A004609 (2 * (n + 1))

end

end A004563.P10581778296416500836

noncomputable section

/-- A004563: Expansion of sqrt(6) in base 4.

Offset 1, canonical program `A004563.P10581778296416500836`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A004563 (n : ℕ) : ℤ :=
  A004563.P10581778296416500836.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A004563.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004571.P7483282977501291624

`A004569(2*n+3)+2*A004569(2*(n+1))`
-/

namespace A004571.P7483282977501291624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004569 (2 * n + 3) + 2 * A004569 (2 * (n + 1))

end

end A004571.P7483282977501291624

noncomputable section

/-- A004571: Expansion of sqrt(7) in base 4.

Offset 1, canonical program `A004571.P7483282977501291624`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A004571 (n : ℕ) : ℤ :=
  A004571.P7483282977501291624.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A004571.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004583.P1694518623339431495

`A017928(2*n+1)%8`
-/

namespace A004583.P1694518623339431495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017928 (2 * n + 1)) 8

end

end A004583.P1694518623339431495

noncomputable section

/-- A004583: Expansion of sqrt(8) in base 8.

Offset 1, canonical program `A004583.P1694518623339431495`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. -/
def A004583 (n : ℕ) : ℤ :=
  A004583.P1694518623339431495.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. -/
def A004583.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004587.P16410296489562385656

`A004585(2*n+3)+2*A004585(2*(n+1))`
-/

namespace A004587.P16410296489562385656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004585 (2 * n + 3) + 2 * A004585 (2 * (n + 1))

end

end A004587.P16410296489562385656

noncomputable section

/-- A004587: Expansion of sqrt(10) in base 4.

Offset 1, canonical program `A004587.P16410296489562385656`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A004587 (n : ℕ) : ℤ :=
  A004587.P16410296489562385656.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A004587.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004632.P3387701604835768164

`A007088((n+1)^3)`
-/

namespace A004632.P3387701604835768164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 ((n + 1) ^ 3)

end

end A004632.P3387701604835768164

noncomputable section

/-- A004632: Cubes written in base 2.

Offset 1, canonical program `A004632.P3387701604835768164`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004632 (n : ℕ) : ℤ :=
  A004632.P3387701604835768164.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004632.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004634.P4824655262314359882

`A007090((n+1)^3)`
-/

namespace A004634.P4824655262314359882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 ((n + 1) ^ 3)

end

end A004634.P4824655262314359882

noncomputable section

/-- A004634: Cubes written in base 4.

Offset 1, canonical program `A004634.P4824655262314359882`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004634 (n : ℕ) : ℤ :=
  A004634.P4824655262314359882.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004634.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004635.P6720941365882696357

`A007091((n+1)^3)`
-/

namespace A004635.P6720941365882696357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 ((n + 1) ^ 3)

end

end A004635.P6720941365882696357

noncomputable section

/-- A004635: Cubes written in base 5.

Offset 1, canonical program `A004635.P6720941365882696357`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004635 (n : ℕ) : ℤ :=
  A004635.P6720941365882696357.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004635.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004638.P15092359656829141479

`A007094((n+1)^3)`
-/

namespace A004638.P15092359656829141479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 ((n + 1) ^ 3)

end

end A004638.P15092359656829141479

noncomputable section

/-- A004638: Cubes written in base 8.

Offset 1, canonical program `A004638.P15092359656829141479`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007094, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004638 (n : ℕ) : ℤ :=
  A004638.P15092359656829141479.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007094, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004638.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004639.P12073377836634223053

`A007095((n+1)^3)`
-/

namespace A004639.P12073377836634223053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 ((n + 1) ^ 3)

end

end A004639.P12073377836634223053

noncomputable section

/-- A004639: Cubes written in base 9.

Offset 1, canonical program `A004639.P12073377836634223053`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007095, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004639 (n : ℕ) : ℤ :=
  A004639.P12073377836634223053.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007095, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004639.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004676.P4552260834261095781

`A007088(A000040(n+1))`
-/

namespace A004676.P4552260834261095781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A000040 (n + 1)).toNat

end

end A004676.P4552260834261095781

noncomputable section

/-- A004676: Primes written in base 2.

Offset 1, canonical program `A004676.P4552260834261095781`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004676 (n : ℕ) : ℤ :=
  A004676.P4552260834261095781.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004676.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004678.P6275972245920334493

`A007090(A000040(n+1))`
-/

namespace A004678.P6275972245920334493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (A000040 (n + 1)).toNat

end

end A004678.P6275972245920334493

noncomputable section

/-- A004678: Primes written in base 4.

Offset 1, canonical program `A004678.P6275972245920334493`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004678 (n : ℕ) : ℤ :=
  A004678.P6275972245920334493.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004678.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004679.P10561121472635893882

`A007091(A000040(n+1))`
-/

namespace A004679.P10561121472635893882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 (A000040 (n + 1)).toNat

end

end A004679.P10561121472635893882

noncomputable section

/-- A004679: Primes written in base 5.

Offset 1, canonical program `A004679.P10561121472635893882`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004679 (n : ℕ) : ℤ :=
  A004679.P10561121472635893882.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004679.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004682.P15892170561098935702

`A007094(A000040(n+1))`
-/

namespace A004682.P15892170561098935702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 (A000040 (n + 1)).toNat

end

end A004682.P15892170561098935702

noncomputable section

/-- A004682: Primes written in base 8.

Offset 1, canonical program `A004682.P15892170561098935702`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007094, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004682 (n : ℕ) : ℤ :=
  A004682.P15892170561098935702.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007094, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004682.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004683.P11169989558280829634

`A007095(eq[1, ∑{e}[n, #]])`
-/

namespace A004683.P11169989558280829634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A004683.P11169989558280829634

noncomputable section

/-- A004683: Primes written in base 9.

Offset 1, canonical program `A004683.P11169989558280829634`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. -/
def A004683 (n : ℕ) : ℤ :=
  A004683.P11169989558280829634.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. -/
def A004683.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004685.P3602064584758155543

`A007088(A000045(n))`
-/

namespace A004685.P3602064584758155543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A000045 n).toNat

end

end A004685.P3602064584758155543

noncomputable section

/-- A004685: Fibonacci numbers written in base 2.

Offset 0, canonical program `A004685.P3602064584758155543`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004685 (n : ℕ) : ℤ :=
  A004685.P3602064584758155543.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A004685.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A004709.P11605199300458361357

`eq[1, A113061(n+1)]+1`
-/

namespace A004709.P11605199300458361357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113061 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A004709.P11605199300458361357

noncomputable section

/-- A004709: Cubefree numbers: numbers that are not divisible by any cube > 1.

Offset 1, canonical program `A004709.P11605199300458361357`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004709 (n : ℕ) : ℤ :=
  (A004709.P11605199300458361357.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004709.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004731.P16733994207931499197

`A380909(abs(1-n))`
-/

namespace A004731.P16733994207931499197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380909 |1 - (n : ℤ)|.toNat

end

end A004731.P16733994207931499197

noncomputable section

/-- A004731: a(0) = 1; thereafter a(n) = denominator of (n-2)!! / (n-1)!!.

Offset 0, canonical program `A004731.P16733994207931499197`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A004731 (n : ℕ) : ℤ :=
  A004731.P16733994207931499197.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A004731.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004739.P10035153700638061604

`A004737(n-floor(sqrt(n))+1)`
-/

namespace A004739.P10035153700638061604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004737 ((n : ℤ) - (Nat.sqrt n : ℤ) + 1).toNat

end

end A004739.P10035153700638061604

noncomputable section

/-- A004739: Concatenation of sequences (1,2,2,...,n-1,n-1,n,n,n-1,n-1,...,2,2,1) for n >= 1.

Offset 1, canonical program `A004739.P10035153700638061604`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004739 (n : ℕ) : ℤ :=
  A004739.P10035153700638061604.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004739.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004745.P9326191156765535125

`eq[0, A334076(A334076(n))]`
-/

namespace A004745.P9326191156765535125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334076 (A334076 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A004745.P9326191156765535125

noncomputable section

/-- A004745: Numbers whose binary expansion does not contain 001.

Offset 1, canonical program `A004745.P9326191156765535125`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4164 terms. -/
def A004745 (n : ℕ) : ℤ :=
  (A004745.P9326191156765535125.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4164 terms. -/
def A004745.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004751.P4013561618878621607

`eq[0, A036987(A334076(n))]`
-/

namespace A004751.P4013561618878621607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A334076 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A004751.P4013561618878621607

noncomputable section

/-- A004751: Binary expansion contains 001.

Offset 1, canonical program `A004751.P4013561618878621607`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004751 (n : ℕ) : ℤ :=
  (A004751.P4013561618878621607.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A004751.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004936.P716954522649507303

`(A000108(n)/A170829(n))²`
-/

namespace A004936.P716954522649507303
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A000108 n : ℚ) / (A170829 n : ℚ)) ^ 2

end

end A004936.P716954522649507303

noncomputable section

/-- A004936: Numerator of (binomial(2*n-2,n-1)/n!)^2.

Offset 1, canonical program `A004936.P716954522649507303`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 121 terms. -/
def A004936 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A004936.P716954522649507303.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 121 terms. -/
def A004936.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A004987.P9387054201725136315

`3^n/n!*A007559(n)`
-/

namespace A004987.P9387054201725136315
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℚ) / (Nat.factorial n : ℚ) * (A007559 n : ℚ)

end

end A004987.P9387054201725136315

noncomputable section

/-- A004987: a(n) = (3^n/n!)*Product_{k=0..n-1} (3*k + 1). 3-central binomial coefficients.

Offset 0, canonical program `A004987.P9387054201725136315`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004987 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A004987.P9387054201725136315.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A004987.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005045.P7569671426427066010

`∑[A325691(n)+A026810(n+2)]`
-/

namespace A005045.P7569671426427066010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325691 n + A026810 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A005045.P7569671426427066010

noncomputable section

/-- A005045: Number of restricted 3 X 3 matrices with row and column sums n.

Offset 0, canonical program `A005045.P7569671426427066010`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1252 terms. -/
def A005045 (n : ℕ) : ℤ :=
  A005045.P7569671426427066010.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1252 terms. -/
def A005045.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005067.P334427718602793794

`∑{p}[1+n, A303972(#)]`
-/

namespace A005067.P334427718602793794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A303972 p

end

end A005067.P334427718602793794

noncomputable section

/-- A005067: Sum of cubes of odd primes dividing n.

Offset 1, canonical program `A005067.P334427718602793794`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005067 (n : ℕ) : ℤ :=
  A005067.P334427718602793794.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005067.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005071.P2244976850004106479

`∑{p}[1+n, A005070(#)²]`
-/

namespace A005071.P2244976850004106479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A005070 p ^ 2

end

end A005071.P2244976850004106479

noncomputable section

/-- A005071: Sum of squares of primes = 1 mod 3 dividing n.

Offset 1, canonical program `A005071.P2244976850004106479`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005071 (n : ℕ) : ℤ :=
  A005071.P2244976850004106479.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005071.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005072.P17461386740289173366

`∑{p}[1+n, #*A005070(#)²]`
-/

namespace A005072.P17461386740289173366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (p : ℤ) * A005070 p ^ 2

end

end A005072.P17461386740289173366

noncomputable section

/-- A005072: Sum of cubes of primes = 1 mod 3 dividing n.

Offset 1, canonical program `A005072.P17461386740289173366`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005072 (n : ℕ) : ℤ :=
  A005072.P17461386740289173366.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005072.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005073.P8293580605370363974

`∑{p}[n+1, A005070(#)²²]`
-/

namespace A005073.P8293580605370363974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (A005070 p ^ 2) ^ 2

end

end A005073.P8293580605370363974

noncomputable section

/-- A005073: Sum of 4th powers of primes = 1 mod 3 dividing n.

Offset 1, canonical program `A005073.P8293580605370363974`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005073 (n : ℕ) : ℤ :=
  A005073.P8293580605370363974.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005073.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005074.P9342362923832243696

`A008472(n+1)-A005070(n+1)-3*A079978(n+1)`
-/

namespace A005074.P9342362923832243696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1) - A005070 (n + 1) - 3 * A079978 (n + 1)

end

end A005074.P9342362923832243696

noncomputable section

/-- A005074: Sum of primes = 2 mod 3 dividing n.

Offset 1, canonical program `A005074.P9342362923832243696`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005070, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A005074 (n : ℕ) : ℤ :=
  A005074.P9342362923832243696.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005070, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A005074.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A005082.P17471661904905945065

`A079978(A020639(n+1)%4)*A020639(n+1)+a(A028234(n+1)-1)` with `a(0)=0`
-/

namespace A005082.P17471661904905945065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A079978 (Int.tmod (A020639 (n + 1)) 4).toNat * A020639 (n + 1) + a (A028234 (n + 1) - 1).toNat

end

end A005082.P17471661904905945065

noncomputable section

/-- A005082: Sum of primes = 3 mod 4 dividing n.

Offset 1, canonical program `A005082.P17471661904905945065`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005082 (n : ℕ) : ℤ :=
  A005082.P17471661904905945065.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005082.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005084.P8221435788932631472

`∑{p}[n+1, #*A005083(#)]`
-/

namespace A005084.P8221435788932631472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (p : ℤ) * A005083 p

end

end A005084.P8221435788932631472

noncomputable section

/-- A005084: Sum of cubes of primes = 3 mod 4 dividing n.

Offset 1, canonical program `A005084.P8221435788932631472`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005084 (n : ℕ) : ℤ :=
  A005084.P8221435788932631472.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005084.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005085.P7019957591232448972

`∑{p}[1+n, A050455(#)]`
-/

namespace A005085.P7019957591232448972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A050455 p

end

end A005085.P7019957591232448972

noncomputable section

/-- A005085: Sum of 4th powers of primes = 3 mod 4 dividing n.

Offset 1, canonical program `A005085.P7019957591232448972`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005085 (n : ℕ) : ℤ :=
  A005085.P7019957591232448972.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005085.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005088.P5504344947796472089

`(A020639(n+1)%3)%2+a(A028234(n+1)-1)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=1`
-/

namespace A005088.P5504344947796472089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 0, 1] fun n a =>
  Int.tmod (Int.tmod (A020639 (n + 1)) 3) 2 + a (A028234 (n + 1) - 1).toNat

end

end A005088.P5504344947796472089

noncomputable section

/-- A005088: Number of primes = 1 mod 3 dividing n.

Offset 1, canonical program `A005088.P5504344947796472089`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005088 (n : ℕ) : ℤ :=
  A005088.P5504344947796472089.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005088.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005097.P2146150579650678334

`A130290(n+2)`
-/

namespace A005097.P2146150579650678334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (n + 2)

end

end A005097.P2146150579650678334

noncomputable section

/-- A005097: (Odd primes - 1)/2.

Offset 1, canonical program `A005097.P2146150579650678334`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005097 (n : ℕ) : ℤ :=
  A005097.P2146150579650678334.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005097.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005124.P2300659578680398789

`floor(A186296(1+n)/4)`
-/

namespace A005124.P2300659578680398789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A186296 (1 + n) : ℚ) / 4⌋

end

end A005124.P2300659578680398789

noncomputable section

/-- A005124: Numbers k such that 8k + 3 is prime.

Offset 1, canonical program `A005124.P2300659578680398789`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005124 (n : ℕ) : ℤ :=
  A005124.P2300659578680398789.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005124.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005182.P15554511706419880685

`A057428(xor(1, n))+A005181(n)`
-/

namespace A005182.P15554511706419880685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 (Nat.xor 1 n) + A005181 n

end

end A005182.P15554511706419880685

noncomputable section

/-- A005182: a(n) = floor(e^((n-1)/2)).

Offset 0, canonical program `A005182.P15554511706419880685`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 462 terms. -/
def A005182 (n : ℕ) : ℤ :=
  A005182.P15554511706419880685.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 462 terms. -/
def A005182.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005322.P12689377761904922101

`A002026(n+3)-A001006(n+3)`
-/

namespace A005322.P12689377761904922101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002026 (n + 3) - A001006 (n + 3)

end

end A005322.P12689377761904922101

noncomputable section

/-- A005322: Column of Motzkin triangle.

Offset 2, canonical program `A005322.P12689377761904922101`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005322 (n : ℕ) : ℤ :=
  A005322.P12689377761904922101.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005322.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005331.P12126804663840645572

`∑{#}[n, C(n, #)*A005321(#)]`
-/

namespace A005331.P12126804663840645572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A005321 k

end

end A005331.P12126804663840645572

noncomputable section

/-- A005331: Certain subgraphs of a directed graph (binomial transform of A005321).

Offset 0, canonical program `A005331.P12126804663840645572`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005331 (n : ℕ) : ℤ :=
  A005331.P12126804663840645572.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005331.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005351.P4664826526780043755

`A004514(lt[n, A088442(n)])-n`
-/

namespace A005351.P4664826526780043755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004514 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - (n : ℤ)

end

end A005351.P4664826526780043755

noncomputable section

/-- A005351: Base -2 representation for n regarded as base 2, then evaluated.

Offset 0, canonical program `A005351.P4664826526780043755`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5462 terms. -/
def A005351 (n : ℕ) : ℤ :=
  A005351.P4664826526780043755.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5462 terms. -/
def A005351.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005381.P16334453365373976889

`eq[1, A323162(n+1)]+1`
-/

namespace A005381.P16334453365373976889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A005381.P16334453365373976889

noncomputable section

/-- A005381: Numbers k such that k and k-1 are composite.

Offset 1, canonical program `A005381.P16334453365373976889`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005381 (n : ℕ) : ℤ :=
  (A005381.P16334453365373976889.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A005381.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005420.P17976102140661701259

`A006530(A000225(n+2))`
-/

namespace A005420.P17976102140661701259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000225 (n + 2)).toNat

end

end A005420.P17976102140661701259

noncomputable section

/-- A005420: Largest prime factor of 2^n - 1.

Offset 2, canonical program `A005420.P17976102140661701259`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005420 (n : ℕ) : ℤ :=
  A005420.P17976102140661701259.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005420.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005422.P10962967221910214508

`A006530(A002283(n+1))`
-/

namespace A005422.P10962967221910214508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A002283 (n + 1)).toNat

end

end A005422.P10962967221910214508

noncomputable section

/-- A005422: Largest prime factor of 10^n - 1.

Offset 1, canonical program `A005422.P10962967221910214508`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005422 (n : ℕ) : ℤ :=
  A005422.P10962967221910214508.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005422.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005498.P10281591895793247956

`A002054(n+1)+A001791(∑[n]%(n+1))`
-/

namespace A005498.P10281591895793247956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002054 (n + 1) + A001791 ((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1))

end

end A005498.P10281591895793247956

noncomputable section

/-- A005498: Triangulations of the disk G_{2,n}.

Offset 0, canonical program `A005498.P10281591895793247956`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A005498 (n : ℕ) : ℤ :=
  A005498.P10281591895793247956.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A005498.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005554.P9832709042548983027

`A102071(n-1)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A005554.P9832709042548983027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A102071 (n - 1) + a (n - 1)

end

end A005554.P9832709042548983027

noncomputable section

/-- A005554: Sums of successive Motzkin numbers.

Offset 1, canonical program `A005554.P9832709042548983027`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. -/
def A005554 (n : ℕ) : ℤ :=
  A005554.P9832709042548983027.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. -/
def A005554.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005592.P14150685278040946245

`A004146(n)+1`
-/

namespace A005592.P14150685278040946245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004146 n + 1

end

end A005592.P14150685278040946245

noncomputable section

/-- A005592: a(n) = F(2n+1) + F(2n-1) - 1.

Offset 0, canonical program `A005592.P14150685278040946245`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005592 (n : ℕ) : ℤ :=
  A005592.P14150685278040946245.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005592.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005631.P4425395577606863723

`A135401(2+n)/A135401(n)*a(n-1)` with `a(0)=1`
-/

namespace A005631.P4425395577606863723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A135401 (2 + n) : ℚ) / (A135401 n : ℚ) * a (n - 1)

end

end A005631.P4425395577606863723

noncomputable section

/-- A005631: Bishops on a 2n+1 X 2n+1 board (see Robinson paper for details).

Offset 0, canonical program `A005631.P4425395577606863723`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A005631 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A005631.P4425395577606863723.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A005631.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005811.P8696411420205566785

`A000120(A003188(n))`
-/

namespace A005811.P8696411420205566785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A003188 n).toNat

end

end A005811.P8696411420205566785

noncomputable section

/-- A005811: Number of runs in binary expansion of n (n>0); number of 1's in Gray code for n.

Offset 0, canonical program `A005811.P8696411420205566785`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005811 (n : ℕ) : ℤ :=
  A005811.P8696411420205566785.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005811.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A005817.P16626410066484048791

`A208355(n+1)*A208355(n)`
-/

namespace A005817.P16626410066484048791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 (n + 1) * A208355 n

end

end A005817.P16626410066484048791

noncomputable section

/-- A005817: a(n) = C(floor(n/2 + 1/2))*C(floor(n/2 + 1)) where C(i) = Catalan numbers A000108.

Offset 0, canonical program `A005817.P16626410066484048791`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 176 terms. -/
def A005817 (n : ℕ) : ℤ :=
  A005817.P16626410066484048791.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 176 terms. -/
def A005817.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A005879.P17126699458363166872

`4*A005880(n)`
-/

namespace A005879.P17126699458363166872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A005880 n

end

end A005879.P17126699458363166872

noncomputable section

/-- A005879: Theta series of D_4 lattice with respect to deep hole.

Offset 0, canonical program `A005879.P17126699458363166872`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005879 (n : ℕ) : ℤ :=
  A005879.P17126699458363166872.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A005879.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A006013.P4079729848362006556

`A024485(n+1)/3`
-/

namespace A006013.P4079729848362006556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024485 (n + 1) : ℚ) / 3

end

end A006013.P4079729848362006556

noncomputable section

/-- A006013: a(n) = binomial(3*n+1,n)/(n+1).

Offset 0, canonical program `A006013.P4079729848362006556`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006013 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A006013.P4079729848362006556.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006013.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A006073.P326677615052813534

`A006049(eq[1, Δ[A006049(n+1)]]+1)`
-/

namespace A006073.P326677615052813534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006049 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A006073.P326677615052813534

noncomputable section

/-- A006073: Numbers k such that k, k+1 and k+2 all have the same number of distinct prime divisors.

Offset 1, canonical program `A006073.P326677615052813534`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3156 terms. -/
def A006073 (n : ℕ) : ℤ :=
  A006073.P326677615052813534.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3156 terms. -/
def A006073.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006079.P2734483093089895560

`lcm(2, A007123(1+n))-A001405(n)`
-/

namespace A006079.P2734483093089895560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A007123 (1 + n)) : ℤ) - A001405 n

end

end A006079.P2734483093089895560

noncomputable section

/-- A006079: Number of asymmetric planted projective plane trees with n+1 nodes; bracelets (reversible necklaces) with n black beads and n-1 white beads.

Offset 1, canonical program `A006079.P2734483093089895560`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A006079 (n : ℕ) : ℤ :=
  A006079.P2734483093089895560.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A006079.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006132.P6393062103230644042

`lt[n, gcd(A003231(n+1), A003234(n+1))]+1`
-/

namespace A006132.P6393062103230644042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003231 (n + 1)) (A003234 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A006132.P6393062103230644042

noncomputable section

/-- A006132: Related to representations as sums of Fibonacci numbers.

Offset 1, canonical program `A006132.P6393062103230644042`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 275 terms. -/
def A006132 (n : ℕ) : ℤ :=
  (A006132.P6393062103230644042.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 275 terms. -/
def A006132.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006134.P14646737511889561180

`A100066(2*n+1)`
-/

namespace A006134.P14646737511889561180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100066 (2 * n + 1)

end

end A006134.P14646737511889561180

noncomputable section

/-- A006134: a(n) = Sum_{k=0..n} binomial(2*k,k).

Offset 0, canonical program `A006134.P14646737511889561180`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A100066, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A006134 (n : ℕ) : ℤ :=
  A006134.P14646737511889561180.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A100066, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A006134.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A006199.P11327570346036008242

`A000806(n+1)+n*A000806(n)`
-/

namespace A006199.P11327570346036008242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000806 (n + 1) + (n : ℤ) * A000806 n

end

end A006199.P11327570346036008242

noncomputable section

/-- A006199: Bessel polynomial {y_n}'(-1).

Offset 1, canonical program `A006199.P11327570346036008242`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006199 (n : ℕ) : ℤ :=
  A006199.P11327570346036008242.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006199.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A006264.P1728145935528236585

`∑[(5*n+3)%A293668(n)]`
-/

namespace A006264.P1728145935528236585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (5 * n + 3 : ℤ) (A293668 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A006264.P1728145935528236585

noncomputable section

/-- A006264: Diagonal length function.

Offset 0, canonical program `A006264.P1728145935528236585`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006264 (n : ℕ) : ℤ :=
  A006264.P1728145935528236585.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006264.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006307.P4950163620377502583

`A061358(2^n)`
-/

namespace A006307.P4950163620377502583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (2 ^ n)

end

end A006307.P4950163620377502583

noncomputable section

/-- A006307: Number of ways writing 2^n as unordered sums of 2 primes.

Offset 0, canonical program `A006307.P4950163620377502583`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006307 (n : ℕ) : ℤ :=
  A006307.P4950163620377502583.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006307.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A006320.P4908016192536168326

`Δ[Δ[A006318(n)]]-A006318(n+1)`
-/

namespace A006320.P4908016192536168326
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006318 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A006318 (n + 1)

end

end A006320.P4908016192536168326

noncomputable section

/-- A006320: Royal paths in a lattice.

Offset 0, canonical program `A006320.P4908016192536168326`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. -/
def A006320 (n : ℕ) : ℤ :=
  A006320.P4908016192536168326.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. -/
def A006320.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006333.P758461644222166681

`∑[n+1]/3*∑[A006332(n)]`
-/

namespace A006333.P758461644222166681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006332 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3 * ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ)

end

end A006333.P758461644222166681

noncomputable section

/-- A006333: From the enumeration of corners.

Offset 0, canonical program `A006333.P758461644222166681`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006333 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A006333.P758461644222166681.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006333.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006507.P10105666352366520478

`A062028(a(n-1))` with `a(0)=7`
-/

namespace A006507.P10105666352366520478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A062028 (a (n - 1)).toNat

end

end A006507.P10105666352366520478

noncomputable section

/-- A006507: a(n+1) = a(n) + sum of digits of a(n), with a(1)=7.

Offset 1, canonical program `A006507.P10105666352366520478`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006507 (n : ℕ) : ℤ :=
  A006507.P10105666352366520478.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006507.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A006519.P10435570611646570274

`A171977(n+1)/2`
-/

namespace A006519.P10435570611646570274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171977 (n + 1) : ℚ) / 2

end

end A006519.P10435570611646570274

noncomputable section

/-- A006519: Highest power of 2 dividing n.

Offset 1, canonical program `A006519.P10435570611646570274`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006519 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A006519.P10435570611646570274.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006519.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A006532.P9061832762431259574

`lt[A007913(A000203(n+1)), 2]+1`
-/

namespace A006532.P9061832762431259574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A000203 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A006532.P9061832762431259574

noncomputable section

/-- A006532: Numbers whose sum of divisors is a square.

Offset 1, canonical program `A006532.P9061832762431259574`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 564 terms. -/
def A006532 (n : ℕ) : ℤ :=
  (A006532.P9061832762431259574.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 564 terms. -/
def A006532.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006582.P15268451848719006347

`2*(∑[n+1]-A006581(n+2))`
-/

namespace A006582.P15268451848719006347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A006581 (n + 2))

end

end A006582.P15268451848719006347

noncomputable section

/-- A006582: a(n) = Sum_{k=1..n-1} k XOR n-k.

Offset 2, canonical program `A006582.P15268451848719006347`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006582 (n : ℕ) : ℤ :=
  A006582.P15268451848719006347.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006582.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006583.P17089448504759645171

`∑[2*(n+1)]-A006581(n+2)`
-/

namespace A006583.P17089448504759645171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A006581 (n + 2)

end

end A006583.P17089448504759645171

noncomputable section

/-- A006583: a(n) = Sum_{k=1..n-1} (k OR n-k).

Offset 2, canonical program `A006583.P17089448504759645171`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006583 (n : ℕ) : ℤ :=
  A006583.P17089448504759645171.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006583.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006605.P14742297344609024448

`A026302(n)/(n+1)`
-/

namespace A006605.P14742297344609024448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026302 n : ℚ) / (n + 1 : ℚ)

end

end A006605.P14742297344609024448

noncomputable section

/-- A006605: Number of modes of connections of 2n points.

Offset 0, canonical program `A006605.P14742297344609024448`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006605 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A006605.P14742297344609024448.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006605.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A006862.P2963727191997132236

`A002110(n)+1`
-/

namespace A006862.P2963727191997132236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n + 1

end

end A006862.P2963727191997132236

noncomputable section

/-- A006862: Euclid numbers: 1 + product of the first n primes.

Offset 0, canonical program `A006862.P2963727191997132236`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006862 (n : ℕ) : ℤ :=
  A006862.P2963727191997132236.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006862.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A006928.P15318589882780258543

`A000002(abs(1-n)+3)`
-/

namespace A006928.P15318589882780258543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (|1 - (n : ℤ)| + 3).toNat

end

end A006928.P15318589882780258543

noncomputable section

/-- A006928: a(n) = length of (n+1)st run, with initial terms 1, 2.

Offset 1, canonical program `A006928.P15318589882780258543`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006928 (n : ℕ) : ℤ :=
  A006928.P15318589882780258543.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A006928.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A006992.P17924041947650946870

`A151799(2*a(n-1))` with `a(0)=2`
-/

namespace A006992.P17924041947650946870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A151799 (2 * a (n - 1)).toNat

end

end A006992.P17924041947650946870

noncomputable section

/-- A006992: Bertrand primes: a(n) is largest prime < 2*a(n-1) for n > 1, with a(1) = 2.

Offset 1, canonical program `A006992.P17924041947650946870`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006992 (n : ℕ) : ℤ :=
  A006992.P17924041947650946870.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A006992.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007007.P15679075897862241062

`A037952((n+1)%(2*n+1))`
-/

namespace A007007.P15679075897862241062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037952 ((n + 1) % (2 * n + 1))

end

end A007007.P15679075897862241062

noncomputable section

/-- A007007: Valence of graph of maximal intersecting families of sets.

Offset 1, canonical program `A007007.P15679075897862241062`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A007007 (n : ℕ) : ℤ :=
  A007007.P15679075897862241062.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 336 terms. -/
def A007007.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007053.P11937930420977623127

`A060967(2*n)`
-/

namespace A007053.P11937930420977623127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060967 (2 * n)

end

end A007053.P11937930420977623127

noncomputable section

/-- A007053: Number of primes <= 2^n.

Offset 0, canonical program `A007053.P11937930420977623127`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007053 (n : ℕ) : ℤ :=
  A007053.P11937930420977623127.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007053.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007069.P6367508747812777610

`A001951(A001951(n+1))`
-/

namespace A007069.P6367508747812777610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 (A001951 (n + 1)).toNat

end

end A007069.P6367508747812777610

noncomputable section

/-- A007069: First column of spectral array W(sqrt 2).

Offset 1, canonical program `A007069.P6367508747812777610`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007069 (n : ℕ) : ℤ :=
  A007069.P6367508747812777610.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007069.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007071.P8319985616980367509

`∑[A188374(1+n)]+n`
-/

namespace A007071.P8319985616980367509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188374 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A007071.P8319985616980367509

noncomputable section

/-- A007071: First row of 2-shuffle of spectral array W( sqrt 2 ).

Offset 1, canonical program `A007071.P8319985616980367509`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007071 (n : ℕ) : ℤ :=
  A007071.P8319985616980367509.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007071.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007122.P1934921489793160333

`(A005043(n)-A005213(n))/2`
-/

namespace A007122.P1934921489793160333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005043 n - A005213 n : ℚ) / 2

end

end A007122.P1934921489793160333

noncomputable section

/-- A007122: Number of unlabeled identity connected unit interval graphs with n nodes.

Offset 1, canonical program `A007122.P1934921489793160333`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. -/
def A007122 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A007122.P1934921489793160333.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. -/
def A007122.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007238.P4543630219130600266

`floor((3*(n+1)-1)/2)-A000120(n+1)`
-/

namespace A007238.P4543630219130600266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((3 * (n + 1) : ℤ) - 1 : ℚ) / 2⌋ - A000120 (n + 1)

end

end A007238.P4543630219130600266

noncomputable section

/-- A007238: Length of longest chain of subgroups in S_n.

Offset 1, canonical program `A007238.P4543630219130600266`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007238 (n : ℕ) : ℤ :=
  A007238.P4543630219130600266.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007238.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007297.P10347937270819587121

`2*A078531(n)-A085614(n+1)`
-/

namespace A007297.P10347937270819587121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078531 n - A085614 (n + 1)

end

end A007297.P10347937270819587121

noncomputable section

/-- A007297: Number of connected graphs on n labeled nodes on a circle with straight-line edges that don't cross.

Offset 1, canonical program `A007297.P10347937270819587121`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A078531, A085614, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A007297 (n : ℕ) : ℤ :=
  A007297.P10347937270819587121.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A078531, A085614, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A007297.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A007302.P9391695390720510300

`A000120(xor(n, 3*n))`
-/

namespace A007302.P9391695390720510300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.xor n (3 * n))

end

end A007302.P9391695390720510300

noncomputable section

/-- A007302: Optimal cost function between two processors at distance n.

Offset 0, canonical program `A007302.P9391695390720510300`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007302 (n : ℕ) : ℤ :=
  A007302.P9391695390720510300.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007302.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007304.P11623887665286382750

`filter[1+floor(8*n/7), A354926(#)]`
-/

namespace A007304.P11623887665286382750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌊(8 * n : ℚ) / 7⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A007304.P11623887665286382750

noncomputable section

/-- A007304: Sphenic numbers: products of 3 distinct primes.

Offset 1, canonical program `A007304.P11623887665286382750`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007304 (n : ℕ) : ℤ :=
  A007304.P11623887665286382750.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007304.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007378.P6355740998360001155

`n+2+A060973(n+2)`
-/

namespace A007378.P6355740998360001155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) + A060973 (n + 2)

end

end A007378.P6355740998360001155

noncomputable section

/-- A007378: a(n), for n >= 2, is smallest positive integer which is consistent with sequence being monotonically increasing and satisfying a(a(n)) = 2n.

Offset 2, canonical program `A007378.P6355740998360001155`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007378 (n : ℕ) : ℤ :=
  A007378.P6355740998360001155.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007378.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007407.P9917299019007364596

`A001044(n+1)/gcd(A001819(n+1), A001044(n+1))`
-/

namespace A007407.P9917299019007364596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001044 (n + 1) : ℚ) / (Int.gcd (A001819 (n + 1)) (A001044 (n + 1)) : ℚ)

end

end A007407.P9917299019007364596

noncomputable section

/-- A007407: a(n) = denominator of Sum_{k=1..n} 1/k^2.

Offset 1, canonical program `A007407.P9917299019007364596`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007407 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A007407.P9917299019007364596.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007407.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007435.P9180709624338983869

`A245282(n+1)-A108046(n+1)`
-/

namespace A007435.P9180709624338983869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245282 (n + 1) - A108046 (n + 1)

end

end A007435.P9180709624338983869

noncomputable section

/-- A007435: Inverse Moebius transform of Fibonacci numbers 1,1,2,3,5,8,...

Offset 1, canonical program `A007435.P9180709624338983869`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007435 (n : ℕ) : ℤ :=
  A007435.P9180709624338983869.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007435.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007440.P17997219923662574142

`(-1)^n*A343773(n)`
-/

namespace A007440.P17997219923662574142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A343773 n

end

end A007440.P17997219923662574142

noncomputable section

/-- A007440: Reversion of g.f. for Fibonacci numbers 1, 1, 2, 3, 5, ....

Offset 1, canonical program `A007440.P17997219923662574142`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007440 (n : ℕ) : ℤ :=
  A007440.P17997219923662574142.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007440.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007457.P18152130644239980795

`A130130(n)*A345128(n+1)`
-/

namespace A007457.P18152130644239980795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130130 n * A345128 (n + 1)

end

end A007457.P18152130644239980795

noncomputable section

/-- A007457: Number of (j,k): j+k=n, (j,n)=(k,n)=1, j,k squarefree.

Offset 1, canonical program `A007457.P18152130644239980795`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007457 (n : ℕ) : ℤ :=
  A007457.P18152130644239980795.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007457.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007504.P14310834286015847203

`A014284(n+1)-1`
-/

namespace A007504.P14310834286015847203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014284 (n + 1) - 1

end

end A007504.P14310834286015847203

noncomputable section

/-- A007504: Sum of the first n primes.

Offset 0, canonical program `A007504.P14310834286015847203`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A007504.anchor (n : ℕ) : A007504 n = ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℤ)` in `Proof.A007.A007504`. -/
def A007504 (n : ℕ) : ℤ :=
  A007504.P14310834286015847203.a n

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A007504.anchor (n : ℕ) : A007504 n = ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℤ)` in `Proof.A007.A007504`. -/
def A007504.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A007595.P10207835623394486568

`A007123(n+2)-Δ[A001405(n)]`
-/

namespace A007595.P10207835623394486568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007123 (n + 2) - (f1 (n + 1) - f1 n)

end

end A007595.P10207835623394486568

noncomputable section

/-- A007595: a(n) = C_n / 2 if n is even or ( C_n + C_((n-1)/2) ) / 2 if n is odd, where C = Catalan numbers (A000108).

Offset 1, canonical program `A007595.P10207835623394486568`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A007595 (n : ℕ) : ℤ :=
  A007595.P10207835623394486568.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A007595.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007618.P6018863421737465196

`A062028(a(n-1))` with `a(0)=5`
-/

namespace A007618.P6018863421737465196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A062028 (a (n - 1)).toNat

end

end A007618.P6018863421737465196

noncomputable section

/-- A007618: a(n) = a(n-1) + sum of digits of a(n-1), a(1) = 5.

Offset 1, canonical program `A007618.P6018863421737465196`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007618 (n : ℕ) : ℤ :=
  A007618.P6018863421737465196.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007618.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007624.P2362214832513877708

`filter[A058080(n+1), A049240(#)]`
-/

namespace A007624.P2362214832513877708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A007624.P2362214832513877708

noncomputable section

/-- A007624: Numbers m such that the product of proper divisors of m = m^k, k>1.

Offset 1, canonical program `A007624.P2362214832513877708`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9905 terms. -/
def A007624 (n : ℕ) : ℤ :=
  A007624.P2362214832513877708.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9905 terms. -/
def A007624.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007634.P6553228669938596276

`eq[0, A102609(n+1)]`
-/

namespace A007634.P6553228669938596276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102609 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A007634.P6553228669938596276

noncomputable section

/-- A007634: Numbers k such that k^2 + k + 41 is composite.

Offset 1, canonical program `A007634.P6553228669938596276`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5850 terms. -/
def A007634 (n : ℕ) : ℤ :=
  (A007634.P6553228669938596276.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5850 terms. -/
def A007634.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007674.P4121978718907005715

`eq[A087049(n+1), A105570(n)]`
-/

namespace A007674.P4121978718907005715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A007674.P4121978718907005715

noncomputable section

/-- A007674: Numbers m such that m and m+1 are squarefree.

Offset 1, canonical program `A007674.P4121978718907005715`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007674 (n : ℕ) : ℤ :=
  (A007674.P4121978718907005715.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007674.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007676.P216389546419338185

`A113873(2+n)`
-/

namespace A007676.P216389546419338185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113873 (2 + n)

end

end A007676.P216389546419338185

noncomputable section

/-- A007676: Numerators of convergents to e.

Offset 0, canonical program `A007676.P216389546419338185`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 155 terms. -/
def A007676 (n : ℕ) : ℤ :=
  A007676.P216389546419338185.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 155 terms. -/
def A007676.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007677.P2199356504323934864

`A113874(n+2)`
-/

namespace A007677.P2199356504323934864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113874 (n + 2)

end

end A007677.P2199356504323934864

noncomputable section

/-- A007677: Denominators of convergents to e.

Offset 0, canonical program `A007677.P2199356504323934864`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 157 terms. -/
def A007677 (n : ℕ) : ℤ :=
  A007677.P2199356504323934864.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 157 terms. -/
def A007677.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007762.P10892315126186211912

`A006318(n)*A104550(n+1)`
-/

namespace A007762.P10892315126186211912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006318 n * A104550 (n + 1)

end

end A007762.P10892315126186211912

noncomputable section

/-- A007762: Number of domino tilings of a certain region.

Offset 1, canonical program `A007762.P10892315126186211912`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A104550, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A007762 (n : ℕ) : ℤ :=
  A007762.P10892315126186211912.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A104550, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A007762.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A007774.P15607117293274533101

`eq[2, A259936(n+1)]+1`
-/

namespace A007774.P15607117293274533101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259936 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A007774.P15607117293274533101

noncomputable section

/-- A007774: Numbers that are divisible by exactly 2 different primes; numbers n with omega(n) = A001221(n) = 2.

Offset 1, canonical program `A007774.P15607117293274533101`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7705 terms. -/
def A007774 (n : ℕ) : ℤ :=
  (A007774.P15607117293274533101.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7705 terms. -/
def A007774.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007857.P12156564883507010954

`A007226(n)-A000108(n)`
-/

namespace A007857.P12156564883507010954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007226 n - A000108 n

end

end A007857.P12156564883507010954

noncomputable section

/-- A007857: Number of independent sets in rooted plane trees on n nodes.

Offset 1, canonical program `A007857.P12156564883507010954`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007857 (n : ℕ) : ℤ :=
  A007857.P12156564883507010954.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007857.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007862.P16467955003588601730

`A129308(2*(n+1))`
-/

namespace A007862.P16467955003588601730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129308 (2 * (n + 1))

end

end A007862.P16467955003588601730

noncomputable section

/-- A007862: Number of triangular numbers that divide n.

Offset 1, canonical program `A007862.P16467955003588601730`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007862 (n : ℕ) : ℤ :=
  A007862.P16467955003588601730.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007862.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007880.P277093750328925867

`A130659(n)+A001492(n)`
-/

namespace A007880.P277093750328925867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130659 n + A001492 n

end

end A007880.P277093750328925867

noncomputable section

/-- A007880: Westminster chimes at 15-minute intervals (1).

Offset 0, canonical program `A007880.P277093750328925867`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007880 (n : ℕ) : ℤ :=
  A007880.P277093750328925867.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007880.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007884.P8538330166122526266

`A001492(n)+A010873(n)%3`
-/

namespace A007884.P8538330166122526266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001492 n + Int.tmod (A010873 n) 3

end

end A007884.P8538330166122526266

noncomputable section

/-- A007884: Chimes made by clock striking quarter-hours.

Offset 0, canonical program `A007884.P8538330166122526266`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007884 (n : ℕ) : ℤ :=
  A007884.P8538330166122526266.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007884.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007886.P6848228114351566746

`∑[A054243(abs(1-n))]`
-/

namespace A007886.P6848228114351566746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054243 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007886.P6848228114351566746

noncomputable section

/-- A007886: Number of cycles induced by iterating the Gray-coding of an n-bit number: a(n+1) = a(n) + 2^n/C_n, where C_n = least power of 2 >= n (C_n is the length of the cycle), with a(0) = 1.

Offset 0, canonical program `A007886.P6848228114351566746`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. -/
def A007886 (n : ℕ) : ℤ :=
  A007886.P6848228114351566746.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. -/
def A007886.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007895.P12215982180762358004

`A000120(A003714(n))`
-/

namespace A007895.P12215982180762358004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A003714 n).toNat

end

end A007895.P12215982180762358004

noncomputable section

/-- A007895: Number of terms in the Zeckendorf representation of n (write n as a sum of non-consecutive distinct Fibonacci numbers).

Offset 0, canonical program `A007895.P12215982180762358004`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A007895 (n : ℕ) : ℤ :=
  A007895.P12215982180762358004.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A007895.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A007912.P16337960636681677811

`A007911(n+3)%(n+3)`
-/

namespace A007912.P16337960636681677811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007911 (n + 3)) (n + 3 : ℤ)

end

end A007912.P16337960636681677811

noncomputable section

/-- A007912: Quantum factorials: (n-1)!! - (n-2)!! (mod n).

Offset 3, canonical program `A007912.P16337960636681677811`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A007912 (n : ℕ) : ℤ :=
  A007912.P16337960636681677811.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A007912.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007918.P9623913995348804173

`A000040(∑[char[A008864(n+1)]]+1)`
-/

namespace A007918.P9623913995348804173
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A007918.P9623913995348804173

noncomputable section

/-- A007918: Least prime >= n (version 1 of the "next prime" function).

Offset 0, canonical program `A007918.P9623913995348804173`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007918 (n : ℕ) : ℤ :=
  A007918.P9623913995348804173.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007918.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007929.P17074030191121949086

`∩[2*n+1, A007928(n+1)]`
-/

namespace A007929.P17074030191121949086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007928 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007929.P17074030191121949086

noncomputable section

/-- A007929: Odd numbers containing an even digit.

Offset 1, canonical program `A007929.P17074030191121949086`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4610 terms. -/
def A007929 (n : ℕ) : ℤ :=
  (A007929.P17074030191121949086.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4610 terms. -/
def A007929.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007948.P9205423498154585874

`A071773(n+1)*A007947(n+1)`
-/

namespace A007948.P9205423498154585874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071773 (n + 1) * A007947 (n + 1)

end

end A007948.P9205423498154585874

noncomputable section

/-- A007948: Largest cubefree number dividing n.

Offset 1, canonical program `A007948.P9205423498154585874`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007948 (n : ℕ) : ℤ :=
  A007948.P9205423498154585874.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A007948.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A007958.P16980940167034855960

`2*comp[A007091(n)]`
-/

namespace A007958.P16980940167034855960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A007958.P16980940167034855960

noncomputable section

/-- A007958: Even numbers with at least one odd digit.

Offset 1, canonical program `A007958.P16980940167034855960`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007958 (n : ℕ) : ℤ :=
  (A007958.P16980940167034855960.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A007958.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A007987.P16759890953873236555

`Δ[A005213(A004278(1+n))²]`
-/

namespace A007987.P16759890953873236555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005213 (A004278 (1 + n)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007987.P16759890953873236555

noncomputable section

/-- A007987: Number of irreducible words of length 2n in the free group with generators x,y such that the total degree of x and the total degree of y both equal zero.

Offset 0, canonical program `A007987.P16759890953873236555`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 108 terms. -/
def A007987 (n : ℕ) : ℤ :=
  A007987.P16759890953873236555.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 108 terms. -/
def A007987.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008310.P17268367655090345264

`A118800(A091995(n+1)-1)`
-/

namespace A008310.P17268367655090345264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118800 (A091995 (n + 1) - 1).toNat

end

end A008310.P17268367655090345264

noncomputable section

/-- A008310: Triangle of coefficients of Chebyshev polynomials T_n(x).

Offset 0, canonical program `A008310.P17268367655090345264`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5111 terms. -/
def A008310 (n : ℕ) : ℤ :=
  A008310.P17268367655090345264.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5111 terms. -/
def A008310.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008314.P17030209366717782596

`A034868(n)/A000034(A070824(n+1))`
-/

namespace A008314.P17030209366717782596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034868 n : ℚ) / (A000034 (A070824 (n + 1)).toNat : ℚ)

end

end A008314.P17030209366717782596

noncomputable section

/-- A008314: Irregular triangle read by rows: one half of the coefficients of the expansion of (2*x)^n in terms of Chebyshev T-polynomials.

Offset 0, canonical program `A008314.P17030209366717782596`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008314 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A008314.P17030209366717782596.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008314.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008315.P15103667333557069867

`2*A034868(n)-A014462(n+1)`
-/

namespace A008315.P15103667333557069867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A034868 n - A014462 (n + 1)

end

end A008315.P15103667333557069867

noncomputable section

/-- A008315: Catalan triangle read by rows. Also triangle of expansions of powers of x in terms of Chebyshev polynomials U_n(x).

Offset 0, canonical program `A008315.P15103667333557069867`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008315 (n : ℕ) : ℤ :=
  A008315.P15103667333557069867.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008315.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008332.P8248868211495396359

`A000203(A006093(n+1))`
-/

namespace A008332.P8248868211495396359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A006093 (n + 1)).toNat

end

end A008332.P8248868211495396359

noncomputable section

/-- A008332: Sum of divisors of p-1, p prime.

Offset 1, canonical program `A008332.P8248868211495396359`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008332 (n : ℕ) : ℤ :=
  A008332.P8248868211495396359.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008332.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A008333.P5442699997753752084

`A000203(A008864(n+1))`
-/

namespace A008333.P5442699997753752084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A008864 (n + 1)).toNat

end

end A008333.P5442699997753752084

noncomputable section

/-- A008333: Sum of divisors of p+1, p prime.

Offset 1, canonical program `A008333.P5442699997753752084`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008333 (n : ℕ) : ℤ :=
  A008333.P5442699997753752084.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008333.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A008335.P9126335808444534877

`A001221(A008864(n+1))`
-/

namespace A008335.P9126335808444534877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A008864 (n + 1)).toNat

end

end A008335.P9126335808444534877

noncomputable section

/-- A008335: Number of distinct primes dividing p+1 as p runs through the primes.

Offset 1, canonical program `A008335.P9126335808444534877`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008335 (n : ℕ) : ℤ :=
  A008335.P9126335808444534877.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008335.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A008365.P2847380916215750219

`∩[A008364(n+1), A236204(n+1)]`
-/

namespace A008365.P2847380916215750219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008364 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236204 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A008365.P2847380916215750219

noncomputable section

/-- A008365: 13-rough numbers: positive integers that have no prime factors less than 13.

Offset 1, canonical program `A008365.P2847380916215750219`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6857 terms. -/
def A008365 (n : ℕ) : ℤ :=
  (A008365.P2847380916215750219.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6857 terms. -/
def A008365.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008376.P8710974549002367927

`A035746(n)-9*A035602(n)`
-/

namespace A008376.P8710974549002367927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035746 n - 9 * A035602 n

end

end A008376.P8710974549002367927

noncomputable section

/-- A008376: Coordination sequence for D_9 lattice.

Offset 0, canonical program `A008376.P8710974549002367927`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008376 (n : ℕ) : ℤ :=
  A008376.P8710974549002367927.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008376.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008378.P205600606006481001

`A035747(n)-10*A035603(n)`
-/

namespace A008378.P205600606006481001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035747 n - 10 * A035603 n

end

end A008378.P205600606006481001

noncomputable section

/-- A008378: Coordination sequence for D_10 lattice.

Offset 0, canonical program `A008378.P205600606006481001`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008378 (n : ℕ) : ℤ :=
  A008378.P205600606006481001.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008378.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008416.P15332718079879402736

`A008415(n)+A008415(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A008416.P15332718079879402736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008415 n + A008415 (n - 1) + a (n - 1)

end

end A008416.P15332718079879402736

noncomputable section

/-- A008416: Coordination sequence for 8-dimensional cubic lattice.

Offset 0, canonical program `A008416.P15332718079879402736`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008416 (n : ℕ) : ℤ :=
  A008416.P15332718079879402736.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008416.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A008463.P8249291237443257325

`A000218(n+2)`
-/

namespace A008463.P8249291237443257325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000218 (n + 2)

end

end A008463.P8249291237443257325

noncomputable section

/-- A008463: Take sum of squares of digits of previous term; start with 9.

Offset 1, canonical program `A008463.P8249291237443257325`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000218, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A008463 (n : ℕ) : ℤ :=
  A008463.P8249291237443257325.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000218, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A008463.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A008578.P3639467937083264764

`A158611(n+2)`
-/

namespace A008578.P3639467937083264764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 2)

end

end A008578.P3639467937083264764

noncomputable section

/-- A008578: Prime numbers at the beginning of the 20th century (today 1 is no longer regarded as a prime).

Offset 1, canonical program `A008578.P3639467937083264764`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A008578.anchor (n : ℕ) (hn : 1 ≤ n) : A008578 n = if n = 1 then 1 else (Nat.nth Nat.Prime (n - 2) : ℤ)` in `Proof.A008.A008578`. -/
def A008578 (n : ℕ) : ℤ :=
  A008578.P3639467937083264764.a (n - 1)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A008578.anchor (n : ℕ) (hn : 1 ≤ n) : A008578 n = if n = 1 then 1 else (Nat.nth Nat.Prime (n - 2) : ℤ)` in `Proof.A008.A008578`. -/
def A008578.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A008638.P16102694251827673039

`a(n-9)+A008637(n)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=7, a(6)=11, a(7)=15, a(8)=22`
-/

namespace A008638.P16102694251827673039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 5, 7, 11, 15, 22] fun n a =>
  a (n - 9) + A008637 n

end

end A008638.P16102694251827673039

noncomputable section

/-- A008638: Number of partitions of n into at most 9 parts.

Offset 0, canonical program `A008638.P16102694251827673039`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008638 (n : ℕ) : ℤ :=
  A008638.P16102694251827673039.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008638.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A008644.P10444612600920938958

`A088932(floor(n/2))`
-/

namespace A008644.P10444612600920938958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088932 ⌊(n : ℚ) / 2⌋.toNat

end

end A008644.P10444612600920938958

noncomputable section

/-- A008644: Molien series of 5 X 5 upper triangular matrices over GF( 2 ).

Offset 0, canonical program `A008644.P10444612600920938958`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008644 (n : ℕ) : ℤ :=
  A008644.P10444612600920938958.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008644.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008875.P10416676355482975149

`A008874(n+2)`
-/

namespace A008875.P10416676355482975149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008874 (n + 2)

end

end A008875.P10416676355482975149

noncomputable section

/-- A008875: 3x+1 sequence starting at 95.

Offset 0, canonical program `A008875.P10416676355482975149`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008874, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A008875 (n : ℕ) : ℤ :=
  A008875.P10416676355482975149.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008874, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A008875.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A008888.P18166674682599614551

`A001065(a(n-1))` with `a(0)=138`
-/

namespace A008888.P18166674682599614551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [138] fun n a =>
  A001065 (a (n - 1)).toNat

end

end A008888.P18166674682599614551

noncomputable section

/-- A008888: Aliquot sequence starting at 138.

Offset 0, canonical program `A008888.P18166674682599614551`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008888 (n : ℕ) : ℤ :=
  A008888.P18166674682599614551.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A008888.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A008903.P196414134318317341

`A003124(A028310(n))*A054977(n)`
-/

namespace A008903.P196414134318317341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003124 (A028310 n).toNat * A054977 n

end

end A008903.P196414134318317341

noncomputable section

/-- A008903: x->x/2 if x even, x->3x-1 if x odd.

Offset 0, canonical program `A008903.P196414134318317341`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008903 (n : ℕ) : ℤ :=
  A008903.P196414134318317341.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008903.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008904.P9528914656138212503

`A000030(A251984(4*n*a(n-1)))` with `a(0)=1, a(1)=1`
-/

namespace A008904.P9528914656138212503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000030 (A251984 (4 * ((n : ℤ) * a (n - 1))).toNat).toNat

end

end A008904.P9528914656138212503

noncomputable section

/-- A008904: a(n) is the final nonzero digit of n!.

Offset 0, canonical program `A008904.P9528914656138212503`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 314 terms. -/
def A008904 (n : ℕ) : ℤ :=
  A008904.P9528914656138212503.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 314 terms. -/
def A008904.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008912.P182979477162641956

`lt[0, char[A008867(n+2)]]`
-/

namespace A008912.P182979477162641956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008867 (n + 2)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A008912.P182979477162641956

noncomputable section

/-- A008912: Truncated triangular numbers (of form n*(n-3)/2 - k^2+k*n+1 for 1<=k<n).

Offset 1, canonical program `A008912.P182979477162641956`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1520 terms. -/
def A008912 (n : ℕ) : ℤ :=
  (A008912.P182979477162641956.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1520 terms. -/
def A008912.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A008967.P14774573267252558167

`ceil(A004737(1+n)/2)`
-/

namespace A008967.P14774573267252558167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A004737 (1 + n) : ℚ) / 2⌉

end

end A008967.P14774573267252558167

noncomputable section

/-- A008967: Coefficients of Gaussian polynomials q_binomial(n-2, 2). Also triangle of distribution of rank sums: Wilcoxon's statistic. Irregular triangle read by rows.

Offset 4, canonical program `A008967.P14774573267252558167`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008967 (n : ℕ) : ℤ :=
  A008967.P14774573267252558167.a (n - 4)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A008967.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A009281.P16715583283193038702

`(-1)^n*A000387(n)+1`
-/

namespace A009281.P16715583283193038702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000387 n + 1

end

end A009281.P16715583283193038702

noncomputable section

/-- A009281: Expansion of e.g.f. exp(x)*cosh(log(1+x)).

Offset 0, canonical program `A009281.P16715583283193038702`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A009281 (n : ℕ) : ℤ :=
  A009281.P16715583283193038702.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A009281.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A010060.P3080921269106500717

`A000035(A000120(n))`
-/

namespace A010060.P3080921269106500717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A000120 n).toNat

end

end A010060.P3080921269106500717

noncomputable section

/-- A010060: Thue-Morse sequence: let A_k denote the first 2^k terms; then A_0 = 0 and for k >= 0, A_{k+1} = A_k B_k, where B_k is obtained from A_k by interchanging 0's and 1's.

Offset 0, canonical program `A010060.P3080921269106500717`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A010060.anchor (n : ℕ) : A010060 n = (((Nat.digits 2 n).sum % 2 : ℕ) : ℤ)` in `Proof.A010.A010060`. -/
def A010060 (n : ℕ) : ℤ :=
  A010060.P3080921269106500717.a n

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A010060.anchor (n : ℕ) : A010060 n = (((Nat.digits 2 n).sum % 2 : ℕ) : ℤ)` in `Proof.A010.A010060`. -/
def A010060.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A010068.P5749664514502212165

`A053827(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A010068.P5749664514502212165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053827 (a (n - 1)).toNat + a (n - 1)

end

end A010068.P5749664514502212165

noncomputable section

/-- A010068: a(n+1) = a(n) + sum of digits in base 6 representation of a(n).

Offset 0, canonical program `A010068.P5749664514502212165`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 862 terms. -/
def A010068 (n : ℕ) : ℤ :=
  A010068.P5749664514502212165.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 862 terms. -/
def A010068.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A010683.P1762741132413524874

`(A001003(n)+A001003(n+1))/2`
-/

namespace A010683.P1762741132413524874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001003 n + A001003 (n + 1) : ℚ) / 2

end

end A010683.P1762741132413524874

noncomputable section

/-- A010683: Let S(x,y) = number of lattice paths from (0,0) to (x,y) that use the step set { (0,1), (1,0), (2,0), (3,0), ...} and never pass below y = x. Sequence gives S(n-1,n) = number of 'Schröder' trees with n+1 leaves and root of degree 2.

Offset 0, canonical program `A010683.P1762741132413524874`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A010683 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A010683.P1762741132413524874.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A010683.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A010736.P2490338144400101786

`(A001003(n+2)+A001003(n))/4`
-/

namespace A010736.P2490338144400101786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001003 (n + 2) + A001003 n : ℚ) / 4

end

end A010736.P2490338144400101786

noncomputable section

/-- A010736: Let S(x,y) = number of lattice paths from (0,0) to (x,y) that use the step set { (0,1), (1,0), (2,0), (3,0), ....} and never pass below y = x. Sequence gives S(n-2,n).

Offset 0, canonical program `A010736.P2490338144400101786`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 134 terms. -/
def A010736 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A010736.P2490338144400101786.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 134 terms. -/
def A010736.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A010783.P12753590747771486457

`floor(A002024(n+1)/A004736(n+1))`
-/

namespace A010783.P12753590747771486457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002024 (n + 1) : ℚ) / (A004736 (n + 1) : ℚ)⌋

end

end A010783.P12753590747771486457

noncomputable section

/-- A010783: Triangle of numbers floor(n/(n-k)).

Offset 1, canonical program `A010783.P12753590747771486457`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A010783 (n : ℕ) : ℤ :=
  A010783.P12753590747771486457.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A010783.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A010816.P9990213171636561186

`A374157(A198954(n))`
-/

namespace A010816.P9990213171636561186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374157 (A198954 n).toNat

end

end A010816.P9990213171636561186

noncomputable section

/-- A010816: Expansion of Product_{k>=1} (1 - x^k)^3.

Offset 0, canonical program `A010816.P9990213171636561186`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A010816 (n : ℕ) : ℤ :=
  A010816.P9990213171636561186.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A010816.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A010848.P2527659660694357650

`n+1-A003557(n+1)`
-/

namespace A010848.P2527659660694357650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A003557 (n + 1)

end

end A010848.P2527659660694357650

noncomputable section

/-- A010848: Number of numbers k <= n such that at least one prime factor of n is not a prime factor of k.

Offset 1, canonical program `A010848.P2527659660694357650`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A010848 (n : ℕ) : ℤ :=
  A010848.P2527659660694357650.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A010848.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A011262.P4477044997236671341

`A007913(n+1)²*A003557(n+1)`
-/

namespace A011262.P4477044997236671341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1) ^ 2 * A003557 (n + 1)

end

end A011262.P4477044997236671341

noncomputable section

/-- A011262: In the prime factorization of n, increment odd powers and decrement even powers (multiplicative and self-inverse).

Offset 1, canonical program `A011262.P4477044997236671341`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A011262 (n : ℕ) : ℤ :=
  A011262.P4477044997236671341.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A011262.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011371.P12398255777927387864

`n-A000120(n)`
-/

namespace A011371.P12398255777927387864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A000120 n

end

end A011371.P12398255777927387864

noncomputable section

/-- A011371: a(n) = n minus (number of 1's in binary expansion of n). Also highest power of 2 dividing n!.

Offset 0, canonical program `A011371.P12398255777927387864`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A011371.anchor (n : ℕ) : A011371 n = (padicValNat 2 n.factorial : ℤ)` in `Proof.A011.A011371`. -/
def A011371 (n : ℕ) : ℤ :=
  A011371.P12398255777927387864.a n

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A011371.anchor (n : ℕ) : A011371 n = (padicValNat 2 n.factorial : ℤ)` in `Proof.A011.A011371`. -/
def A011371.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A011373.P9885912058039155787

`A000120(A000045(n))`
-/

namespace A011373.P9885912058039155787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000045 n).toNat

end

end A011373.P9885912058039155787

noncomputable section

/-- A011373: Number of 1's in binary expansion of Fibonacci(n).

Offset 0, canonical program `A011373.P9885912058039155787`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A011373 (n : ℕ) : ℤ :=
  A011373.P9885912058039155787.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A011373.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A011532.P8211375854146369303

`comp[A052404(n+1)]`
-/

namespace A011532.P8211375854146369303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A011532.P8211375854146369303

noncomputable section

/-- A011532: Numbers that contain a 2.

Offset 1, canonical program `A011532.P8211375854146369303`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5751 terms. -/
def A011532 (n : ℕ) : ℤ :=
  (A011532.P8211375854146369303.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5751 terms. -/
def A011532.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011604.P6985702735945846403

`A057428(n)^A036182(A233583(n+1))`
-/

namespace A011604.P6985702735945846403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057428 n : ℚ) ^ (A036182 (A233583 (n + 1)).toNat : ℤ)

end

end A011604.P6985702735945846403

noncomputable section

/-- A011604: Legendre symbol (n,103).

Offset 0, canonical program `A011604.P6985702735945846403`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 103 terms. -/
def A011604 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A011604.P6985702735945846403.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 103 terms. -/
def A011604.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011608.P4839551493510249839

`A057428(n)^A036186(A233583(n+1))`
-/

namespace A011608.P4839551493510249839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057428 n : ℚ) ^ (A036186 (A233583 (n + 1)).toNat : ℤ)

end

end A011608.P4839551493510249839

noncomputable section

/-- A011608: Legendre symbol (n,127).

Offset 0, canonical program `A011608.P4839551493510249839`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. -/
def A011608 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A011608.P4839551493510249839.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. -/
def A011608.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011617.P17493928698056913007

`(floor(acot(n))-1)^A036195(abs(1-n)+1)`
-/

namespace A011617.P17493928698056913007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1 : ℚ) ^ (A036195 (|1 - (n : ℤ)| + 1).toNat : ℤ)

end

end A011617.P17493928698056913007

noncomputable section

/-- A011617: Legendre symbol (n,173).

Offset 0, canonical program `A011617.P17493928698056913007`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A011617 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A011617.P17493928698056913007.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A011617.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011670.P18416274354301599814

`A011666(5*(n+2))`
-/

namespace A011670.P18416274354301599814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011666 (5 * (n + 2))

end

end A011670.P18416274354301599814

noncomputable section

/-- A011670: A binary m-sequence: expansion of reciprocal of x^6+x^4+x^3+x+1.

Offset 0, canonical program `A011670.P18416274354301599814`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1998 terms. -/
def A011670 (n : ℕ) : ℤ :=
  A011670.P18416274354301599814.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1998 terms. -/
def A011670.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011676.P9974092402822361500

`A011686(2+3*n)`
-/

namespace A011676.P9974092402822361500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011686 (2 + 3 * n)

end

end A011676.P9974092402822361500

noncomputable section

/-- A011676: A binary m-sequence: expansion of reciprocal of x^7+x^6+x^4+x^2+1.

Offset 0, canonical program `A011676.P9974092402822361500`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3333 terms. -/
def A011676 (n : ℕ) : ℤ :=
  A011676.P9974092402822361500.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3333 terms. -/
def A011676.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011683.P10419445935259758250

`A011686(7*n)`
-/

namespace A011683.P10419445935259758250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011686 (7 * n)

end

end A011683.P10419445935259758250

noncomputable section

/-- A011683: A binary m-sequence: expansion of reciprocal of x^7+x^5+x^4+x^3+x^2+x+1.

Offset 0, canonical program `A011683.P10419445935259758250`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1429 terms. -/
def A011683 (n : ℕ) : ℤ :=
  A011683.P10419445935259758250.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1429 terms. -/
def A011683.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011687.P13285816270447604644

`A011675(A341016(1+n)-n)`
-/

namespace A011687.P13285816270447604644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011675 (A341016 (1 + n) - (n : ℤ)).toNat

end

end A011687.P13285816270447604644

noncomputable section

/-- A011687: A binary m-sequence: expansion of reciprocal of x^7 + x^6 + x^5 + x^4 + 1.

Offset 0, canonical program `A011687.P13285816270447604644`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3338 terms. -/
def A011687 (n : ℕ) : ℤ :=
  A011687.P13285816270447604644.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3338 terms. -/
def A011687.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011705.P3683713482488942018

`A011706(A017437(n))`
-/

namespace A011705.P3683713482488942018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011706 (A017437 n).toNat

end

end A011705.P3683713482488942018

noncomputable section

/-- A011705: A binary m-sequence: expansion of reciprocal of x^8+x^7+x^3+x^2+1.

Offset 0, canonical program `A011705.P3683713482488942018`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 909 terms. -/
def A011705 (n : ℕ) : ℤ :=
  A011705.P3683713482488942018.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 909 terms. -/
def A011705.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011712.P106707747986143613

`A011711(A017377(n))`
-/

namespace A011712.P106707747986143613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011711 (A017377 n).toNat

end

end A011712.P106707747986143613

noncomputable section

/-- A011712: A binary m-sequence: expansion of reciprocal of x^8+x^7+x^5+x^4+1.

Offset 0, canonical program `A011712.P106707747986143613`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A011712 (n : ℕ) : ℤ :=
  A011712.P106707747986143613.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. -/
def A011712.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011717.P12242161465727066106

`A011711(A008607(n)+3+n)`
-/

namespace A011717.P12242161465727066106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011711 (A008607 n + 3 + (n : ℤ)).toNat

end

end A011717.P12242161465727066106

noncomputable section

/-- A011717: A binary m-sequence: expansion of reciprocal of x^8+x^5+x^3+x^2+1.

Offset 0, canonical program `A011717.P12242161465727066106`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 385 terms. -/
def A011717 (n : ℕ) : ℤ :=
  A011717.P12242161465727066106.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 385 terms. -/
def A011717.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011720.P14986846634546280868

`A011706(A113127(n)+n)`
-/

namespace A011720.P14986846634546280868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011706 (A113127 n + (n : ℤ)).toNat

end

end A011720.P14986846634546280868

noncomputable section

/-- A011720: A binary m-sequence: expansion of reciprocal of x^8+x^7+x^4+x^3+x^2+x+1.

Offset 0, canonical program `A011720.P14986846634546280868`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2001 terms. -/
def A011720 (n : ℕ) : ℤ :=
  A011720.P14986846634546280868.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2001 terms. -/
def A011720.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011794.P10538726268991914883

`A046854(n)+(1-A010054(n))*a(n-1)` with `a(0)=1`
-/

namespace A011794.P10538726268991914883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A046854 n + (1 - A010054 n) * a (n - 1)

end

end A011794.P10538726268991914883

noncomputable section

/-- A011794: Triangle defined by T(n+1, k) = T(n, k-1) + T(n-1, k), T(n,1) = 1, T(1,k) = 1, T(2,k) = min(2,k).

Offset 1, canonical program `A011794.P10538726268991914883`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A011794 (n : ℕ) : ℤ :=
  A011794.P10538726268991914883.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A011794.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011947.P14935983523207937062

`A179781(Δ[n²])`
-/

namespace A011947.P14935983523207937062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179781 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A011947.P14935983523207937062

noncomputable section

/-- A011947: Number of Barlow packings with group P63/mmc(O) that repeat after 4n+2 layers.

Offset 0, canonical program `A011947.P14935983523207937062`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. -/
def A011947 (n : ℕ) : ℤ :=
  A011947.P14935983523207937062.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. -/
def A011947.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A011974.P2665693327137284562

`A001043(n%a(n-1))` with `a(0)=2`
-/

namespace A011974.P2665693327137284562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A001043 (Int.tmod (n : ℤ) (a (n - 1))).toNat

end

end A011974.P2665693327137284562

noncomputable section

/-- A011974: 2 followed by the numbers that are the sum of 2 successive primes.

Offset 1, canonical program `A011974.P2665693327137284562`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A011974 (n : ℕ) : ℤ :=
  A011974.P2665693327137284562.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A011974.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A013597.P2064454081418839404

`A013632(2^n)`
-/

namespace A013597.P2064454081418839404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (2 ^ n)

end

end A013597.P2064454081418839404

noncomputable section

/-- A013597: a(n) = nextprime(2^n) - 2^n.

Offset 0, canonical program `A013597.P2064454081418839404`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013632, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A013597 (n : ℕ) : ℤ :=
  A013597.P2064454081418839404.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013632, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A013597.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A013635.P15269542047157353855

`A151799(n+3)+n+3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A013635.P15269542047157353855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (n + 3) + (n + 3 : ℤ)

end

end A013635.P15269542047157353855

noncomputable section

/-- A013635: a(n) = prevprime(n) + n.

Offset 3, canonical program `A013635.P15269542047157353855`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A151799(n+3)+n+3` (program `A013635.P15269542047157353855`, by `A013635.P15269542047157353855.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A013635 (n : ℕ) : ℤ :=
  A013635.P15269542047157353855.a (n - 3)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A151799(n+3)+n+3` (program `A013635.P15269542047157353855`, by `A013635.P15269542047157353855.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A013635.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A013637.P13716135956787034616

`(n+3)*A151799(n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A013637.P13716135956787034616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A151799 (n + 3)

end

end A013637.P13716135956787034616

noncomputable section

/-- A013637: n*prevprime(n).

Offset 3, canonical program `A013637.P13716135956787034616`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+3)*A151799(n+3)` (program `A013637.P13716135956787034616`, by `A013637.P13716135956787034616.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A013637 (n : ℕ) : ℤ :=
  A013637.P13716135956787034616.a (n - 3)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+3)*A151799(n+3)` (program `A013637.P13716135956787034616`, by `A013637.P13716135956787034616.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A013637.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A013942.P4361914383121615099

`A091453(comp[n²])`
-/

namespace A013942.P4361914383121615099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091453 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A013942.P4361914383121615099

noncomputable section

/-- A013942: Triangle of numbers T(n,k) = floor(2n/k), k=1..2n, read by rows.

Offset 1, canonical program `A013942.P4361914383121615099`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A013942 (n : ℕ) : ℤ :=
  A013942.P4361914383121615099.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A013942.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A013946.P5517598004296153502

`A007913((n+1)²+4)`
-/

namespace A013946.P5517598004296153502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 ((n + 1) ^ 2 + 4)

end

end A013946.P5517598004296153502

noncomputable section

/-- A013946: Least d for which the number with continued fraction [n,n,n,n...] is in Q(sqrt(d)).

Offset 1, canonical program `A013946.P5517598004296153502`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A013946 (n : ℕ) : ℤ :=
  A013946.P5517598004296153502.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A013946.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A013947.P11385183315367073616

`∪[A156242(n+1)+1, A156243(n+1)]`
-/

namespace A013947.P11385183315367073616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156242 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A013947.P11385183315367073616

noncomputable section

/-- A013947: Positions of 1's in Kolakoski sequence (A000002).

Offset 1, canonical program `A013947.P11385183315367073616`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A013947 (n : ℕ) : ℤ :=
  (A013947.P11385183315367073616.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A013947.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014022.P13529364460648374080

`A014035(n)*A033999(n)`
-/

namespace A014022.P13529364460648374080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014035 n * A033999 n

end

end A014022.P13529364460648374080

noncomputable section

/-- A014022: Inverse of 13th cyclotomic polynomial.

Offset 0, canonical program `A014022.P13529364460648374080`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014022 (n : ℕ) : ℤ :=
  A014022.P13529364460648374080.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014022.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014061.P12385080731141190968

`A014035(A026741(n)+A014035(n))`
-/

namespace A014061.P12385080731141190968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014035 (A026741 n + A014035 n).toNat

end

end A014061.P12385080731141190968

noncomputable section

/-- A014061: Inverse of 52nd cyclotomic polynomial.

Offset 0, canonical program `A014061.P12385080731141190968`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014061 (n : ℕ) : ℤ :=
  A014061.P12385080731141190968.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014061.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014143.P8427011930097872107

`∑[A014138(1+n)]`
-/

namespace A014143.P8427011930097872107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014138 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014143.P8427011930097872107

noncomputable section

/-- A014143: Partial sums of A014138.

Offset 0, canonical program `A014143.P8427011930097872107`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. -/
def A014143 (n : ℕ) : ℤ :=
  A014143.P8427011930097872107.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. -/
def A014143.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014173.P200820526183461542

`∑[A014172(n)]`
-/

namespace A014173.P200820526183461542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014173.P200820526183461542

noncomputable section

/-- A014173: Apply partial sum operator thrice to Stern's sequence.

Offset 0, canonical program `A014173.P200820526183461542`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A014173 (n : ℕ) : ℤ :=
  A014173.P200820526183461542.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. -/
def A014173.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014201.P10815389346971354780

`A038589(n)-1`
-/

namespace A014201.P10815389346971354780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038589 n - 1

end

end A014201.P10815389346971354780

noncomputable section

/-- A014201: Number of solutions to x^2 + x*y + y^2 <= n excluding (0,0).

Offset 0, canonical program `A014201.P10815389346971354780`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A038589, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014201 (n : ℕ) : ℤ :=
  A014201.P10815389346971354780.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A038589, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014201.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014234.P7397263339337845476

`A151799(2^(n+1)+1)`
-/

namespace A014234.P7397263339337845476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (2 ^ (n + 1) + 1)

end

end A014234.P7397263339337845476

noncomputable section

/-- A014234: Largest prime <= 2^n.

Offset 1, canonical program `A014234.P7397263339337845476`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014234 (n : ℕ) : ℤ :=
  A014234.P7397263339337845476.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014234.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A014242.P916885412522519883

`A000071(n+3)-comp[A000071(n+3)]`
-/

namespace A014242.P916885412522519883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A014242.P916885412522519883

noncomputable section

/-- A014242: (n-th Fibonacci number that is not 1) - (n-th number that is 1 or not a Fibonacci number).

Offset 1, canonical program `A014242.P916885412522519883`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. -/
def A014242 (n : ℕ) : ℤ :=
  A014242.P916885412522519883.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. -/
def A014242.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014243.P4267779412180644665

`A000032(n+2)-A057854(n+1)`
-/

namespace A014243.P4267779412180644665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 2) - A057854 (n + 1)

end

end A014243.P4267779412180644665

noncomputable section

/-- A014243: a(n) = ((n+1)-st Lucas number) - (n-th non-Lucas number).

Offset 1, canonical program `A014243.P4267779412180644665`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A057854, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014243 (n : ℕ) : ℤ :=
  A014243.P4267779412180644665.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A057854, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014243.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014251.P12711182458160669696

`A000071(n+4)-comp[A000071(n+4)]`
-/

namespace A014251.P12711182458160669696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 4) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A014251.P12711182458160669696

noncomputable section

/-- A014251: a(n) = b(n) - c(n) where b(n) is the n-th Fibonacci number greater than 2 and c(n) is the n-th number not in sequence b( ).

Offset 1, canonical program `A014251.P12711182458160669696`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. -/
def A014251 (n : ℕ) : ℤ :=
  A014251.P12711182458160669696.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. -/
def A014251.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014263.P10138940668023476278

`2*A007091(n)`
-/

namespace A014263.P10138940668023476278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007091 n

end

end A014263.P10138940668023476278

noncomputable section

/-- A014263: Numbers that contain even digits only.

Offset 1, canonical program `A014263.P10138940668023476278`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014263 (n : ℕ) : ℤ :=
  A014263.P10138940668023476278.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014263.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014346.P3586364160332068111

`A014345(n)/2`
-/

namespace A014346.P3586364160332068111
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014345 n : ℚ) / 2

end

end A014346.P3586364160332068111

noncomputable section

/-- A014346: Exponential convolution of primes with themselves (divided by 2).

Offset 0, canonical program `A014346.P3586364160332068111`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014346 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A014346.P3586364160332068111.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014346.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A014410.P12420516935091573692

`C(A003057(n+2), A004736(n+1))`
-/

namespace A014410.P12420516935091573692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003057 (n + 2)).toNat (A004736 (n + 1)).toNat

end

end A014410.P12420516935091573692

noncomputable section

/-- A014410: Elements in Pascal's triangle (by row) that are not 1.

Offset 2, canonical program `A014410.P12420516935091573692`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014410 (n : ℕ) : ℤ :=
  (A014410.P12420516935091573692.a (n - 2) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014410.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A014413.P15091523655481802005

`A178300(A091995(n+1))`
-/

namespace A014413.P15091523655481802005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178300 (A091995 (n + 1)).toNat

end

end A014413.P15091523655481802005

noncomputable section

/-- A014413: Triangular array formed from elements to right of middle of Pascal's triangle.

Offset 1, canonical program `A014413.P15091523655481802005`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5111 terms. -/
def A014413 (n : ℕ) : ℤ :=
  A014413.P15091523655481802005.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5111 terms. -/
def A014413.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014420.P10947574684232609405

`1+a(n-A081290(n))` with `a(0)=0`
-/

namespace A014420.P10947574684232609405
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a ((n : ℤ) - A081290 n).toNat

end

end A014420.P10947574684232609405

noncomputable section

/-- A014420: Minimal number of Catalan numbers that sum to n.

Offset 0, canonical program `A014420.P10947574684232609405`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A081290, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014420 (n : ℕ) : ℤ :=
  (A014420.P10947574684232609405.a n : ℤ)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A081290, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014420.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014442.P5459533592084316320

`A006530(1+(n+1)²)`
-/

namespace A014442.P5459533592084316320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (1 + (n + 1) ^ 2)

end

end A014442.P5459533592084316320

noncomputable section

/-- A014442: Largest prime factor of n^2 + 1.

Offset 1, canonical program `A014442.P5459533592084316320`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014442 (n : ℕ) : ℤ :=
  A014442.P5459533592084316320.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014442.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A014499.P9770580101482900462

`A000120(A000040(n+1))`
-/

namespace A014499.P9770580101482900462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000040 (n + 1)).toNat

end

end A014499.P9770580101482900462

noncomputable section

/-- A014499: Number of 1's in binary representation of n-th prime.

Offset 1, canonical program `A014499.P9770580101482900462`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014499 (n : ℕ) : ℤ :=
  A014499.P9770580101482900462.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014499.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A014528.P14309397987583269711

`∪[A061346(n+1), A359375(n+1)]`
-/

namespace A014528.P14309397987583269711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061346 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A014528.P14309397987583269711

noncomputable section

/-- A014528: Neither == 0 (mod 4) nor a power of 3.

Offset 0, canonical program `A014528.P14309397987583269711`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014528 (n : ℕ) : ℤ :=
  (A014528.P14309397987583269711.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014528.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014550.P7447914877292264794

`A007088(xor(floor(n/2), n))`
-/

namespace A014550.P7447914877292264794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)).toNat

end

end A014550.P7447914877292264794

noncomputable section

/-- A014550: Binary reflected Gray code.

Offset 0, canonical program `A014550.P7447914877292264794`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014550 (n : ℕ) : ℤ :=
  A014550.P7447914877292264794.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014550.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014673.P576224215439312496

`A020639(A032742(n+1))`
-/

namespace A014673.P576224215439312496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A032742 (n + 1)).toNat

end

end A014673.P576224215439312496

noncomputable section

/-- A014673: Smallest prime factor of greatest proper divisor of n.

Offset 1, canonical program `A014673.P576224215439312496`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014673 (n : ℕ) : ℤ :=
  A014673.P576224215439312496.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014673.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A014684.P14857736222881351984

`A005171(n+1)+n`
-/

namespace A014684.P14857736222881351984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1) + (n : ℤ)

end

end A014684.P14857736222881351984

noncomputable section

/-- A014684: In the sequence of positive integers subtract 1 from each prime number.

Offset 1, canonical program `A014684.P14857736222881351984`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014684 (n : ℕ) : ℤ :=
  A014684.P14857736222881351984.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014684.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A014685.P10217966057519400827

`A062157(A049084(n+1))+1+n`
-/

namespace A014685.P10217966057519400827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A049084 (n + 1)).toNat + 1 + (n : ℤ)

end

end A014685.P10217966057519400827

noncomputable section

/-- A014685: In sequence of positive integers add 1 to first prime and subtract 1 from 2nd prime; add 1 to 3rd prime and subtract 1 from 4th prime and so on.

Offset 1, canonical program `A014685.P10217966057519400827`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014685 (n : ℕ) : ℤ :=
  A014685.P10217966057519400827.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014685.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014693.P14298585154032015368

`abs(floor((n+2)/2)-A273960(n+1))`
-/

namespace A014693.P14298585154032015368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(n + 2 : ℚ) / 2⌋ - A273960 (n + 1)|

end

end A014693.P14298585154032015368

noncomputable section

/-- A014693: In sequence of prime numbers add 1 to first number, 2 to 3rd number, 3 to 5th number, ... then subtract 1 from 2nd number, 2 from 4th number, 3 from 6th number and so on.

Offset 1, canonical program `A014693.P14298585154032015368`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014693 (n : ℕ) : ℤ :=
  A014693.P14298585154032015368.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A014693.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014725.P11893219493432893868

`A014414(n+1)²`
-/

namespace A014725.P11893219493432893868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014414 (n + 1) ^ 2

end

end A014725.P11893219493432893868

noncomputable section

/-- A014725: Squares of odd elements in Pascal triangle that are not 1.

Offset 1, canonical program `A014725.P11893219493432893868`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014414, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014725 (n : ℕ) : ℤ :=
  A014725.P11893219493432893868.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014414, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014725.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014729.P12363565627862594585

`A014445(n)²`
-/

namespace A014729.P12363565627862594585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014445 n ^ 2

end

end A014729.P12363565627862594585

noncomputable section

/-- A014729: Squares of even Fibonacci numbers.

Offset 0, canonical program `A014729.P12363565627862594585`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014729 (n : ℕ) : ℤ :=
  A014729.P12363565627862594585.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A014729.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A014732.P7709679231101198463

`A014449(n+1)²`
-/

namespace A014732.P7709679231101198463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014449 (n + 1) ^ 2

end

end A014732.P7709679231101198463

noncomputable section

/-- A014732: Squares of numbers in triangle of Eulerian numbers that are not 1.

Offset 1, canonical program `A014732.P7709679231101198463`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014449, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014732 (n : ℕ) : ℤ :=
  A014732.P7709679231101198463.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014449, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014732.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014733.P14996875845063408463

`A014450(n+1)²`
-/

namespace A014733.P14996875845063408463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014450 (n + 1) ^ 2

end

end A014733.P14996875845063408463

noncomputable section

/-- A014733: Squares of even numbers in triangle of Eulerian numbers.

Offset 1, canonical program `A014733.P14996875845063408463`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014450, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014733 (n : ℕ) : ℤ :=
  A014733.P14996875845063408463.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014450, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014733.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014748.P6580484843925837837

`A014467(n+1)²`
-/

namespace A014748.P6580484843925837837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014467 (n + 1) ^ 2

end

end A014748.P6580484843925837837

noncomputable section

/-- A014748: Squares of numbers in array formed from elements to the right of middle of rows of triangle of Eulerian numbers.

Offset 0, canonical program `A014748.P6580484843925837837`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014467, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014748 (n : ℕ) : ℤ :=
  A014748.P6580484843925837837.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014467, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014748.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014749.P4666569862553936166

`A014468(n+1)²`
-/

namespace A014749.P4666569862553936166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014468 (n + 1) ^ 2

end

end A014749.P4666569862553936166

noncomputable section

/-- A014749: Squares of numbers in array formed from elements to the right of middle of rows of triangle of Eulerian numbers that are not 1.

Offset 1, canonical program `A014749.P4666569862553936166`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014468, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014749 (n : ℕ) : ℤ :=
  A014749.P4666569862553936166.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014468, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014749.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014765.P12920244275266672313

`A173018(eq[A010054(n), A026729(n)])²`
-/

namespace A014765.P12920244275266672313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173018 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n) ^ 2

end

end A014765.P12920244275266672313

noncomputable section

/-- A014765: Squares of distinct elements in triangle of Eulerian numbers.

Offset 1, canonical program `A014765.P12920244275266672313`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 418 terms. -/
def A014765 (n : ℕ) : ℤ :=
  A014765.P12920244275266672313.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 418 terms. -/
def A014765.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014766.P2786208359917650886

`filter[A231960(3+n), A152822(#)]`
-/

namespace A014766.P2786208359917650886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231960 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A014766.P2786208359917650886

noncomputable section

/-- A014766: Numbers k such that the 3k shuffle group does not accomplish a perfect shuffle.

Offset 1, canonical program `A014766.P2786208359917650886`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5003 terms. -/
def A014766 (n : ℕ) : ℤ :=
  A014766.P2786208359917650886.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5003 terms. -/
def A014766.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014803.P6482634091243957279

`A015226(n)²`
-/

namespace A014803.P6482634091243957279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015226 n ^ 2

end

end A014803.P6482634091243957279

noncomputable section

/-- A014803: Squares of even hexagonal pyramidal numbers.

Offset 0, canonical program `A014803.P6482634091243957279`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A015226, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014803 (n : ℕ) : ℤ :=
  A014803.P6482634091243957279.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A015226, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A014803.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A014957.P9072266665745834225

`record[A000265(A014866(1+n))]`
-/

namespace A014957.P9072266665745834225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A014866 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014957.P9072266665745834225

noncomputable section

/-- A014957: Positive integers k that divide 16^k - 1.

Offset 1, canonical program `A014957.P9072266665745834225`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 810 terms. -/
def A014957 (n : ℕ) : ℤ :=
  A014957.P9072266665745834225.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 810 terms. -/
def A014957.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014962.P17732096782003241198

`record[A000265(A067946(1+n))]`
-/

namespace A014962.P17732096782003241198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A067946 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014962.P17732096782003241198

noncomputable section

/-- A014962: Odd numbers k that divide 25^k - 1.

Offset 1, canonical program `A014962.P17732096782003241198`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. -/
def A014962 (n : ℕ) : ℤ :=
  A014962.P17732096782003241198.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. -/
def A014962.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A014981.P11963563921865860456

`A113788(p?[xor(1, n)])`
-/

namespace A014981.P11963563921865860456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113788 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A014981.P11963563921865860456

noncomputable section

/-- A014981: a(n) = c(prime(n))/prime(n), where c = Perrin sequence A001608 (starting 0,2,3,...) and prime(n) is the n-th prime.

Offset 1, canonical program `A014981.P11963563921865860456`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. -/
def A014981 (n : ℕ) : ℤ :=
  A014981.P11963563921865860456.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. -/
def A014981.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A015634.P18351167299989976467

`∑[A117108(1+n)]`
-/

namespace A015634.P18351167299989976467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117108 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015634.P18351167299989976467

noncomputable section

/-- A015634: Number of ordered quadruples of integers from [ 1..n ] with no global factor.

Offset 1, canonical program `A015634.P18351167299989976467`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A015634 (n : ℕ) : ℤ :=
  A015634.P18351167299989976467.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A015634.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A015650.P8158287924043614291

`∑[∑{d}[n+1, A007427(#)*A073570((n+1)/#)]]`
-/

namespace A015650.P8158287924043614291
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A007427 d * A073570 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A015650.P8158287924043614291

noncomputable section

/-- A015650: Number of ordered 5-tuples of integers from [ 1..n ] with no global factor.

Offset 1, canonical program `A015650.P8158287924043614291`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A015650 (n : ℕ) : ℤ :=
  A015650.P8158287924043614291.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A015650.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A015914.P16999400420647426476

`eq[A281006(n+1), A281006(n+7)]+1`
-/

namespace A015914.P16999400420647426476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281006 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281006 (n + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A015914.P16999400420647426476

noncomputable section

/-- A015914: Numbers k such that sigma(k) + 6 = sigma(k+6).

Offset 1, canonical program `A015914.P16999400420647426476`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1425 terms. -/
def A015914 (n : ℕ) : ℤ :=
  (A015914.P16999400420647426476.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1425 terms. -/
def A015914.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A015915.P7648696316371349775

`A005408(eq[A054024(2*n+1), A054024(2*n+9)])`
-/

namespace A015915.P7648696316371349775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054024 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054024 (2 * n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A015915.P7648696316371349775

noncomputable section

/-- A015915: Numbers k such that sigma(k) + 8 = sigma(k+8).

Offset 1, canonical program `A015915.P7648696316371349775`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 356 terms. -/
def A015915 (n : ℕ) : ℤ :=
  A015915.P7648696316371349775.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 356 terms. -/
def A015915.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A015919.P3585954114832443963

`filter[A176176(n+1), A008966(#)]`
-/

namespace A015919.P3585954114832443963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A015919.P3585954114832443963

noncomputable section

/-- A015919: Positive integers k such that 2^k == 2 (mod k).

Offset 1, canonical program `A015919.P3585954114832443963`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9671 terms. -/
def A015919 (n : ℕ) : ℤ :=
  A015919.P3585954114832443963.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9671 terms. -/
def A015919.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A015921.P682807466615567953

`record[gcd(A082494(n+1)+4, n+1)]`
-/

namespace A015921.P682807466615567953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A082494 (n + 1) + 4) (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A015921.P682807466615567953

noncomputable section

/-- A015921: Positive integers n such that 2^n == 4 (mod n).

Offset 1, canonical program `A015921.P682807466615567953`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 710 terms. -/
def A015921 (n : ℕ) : ℤ :=
  (A015921.P682807466615567953.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 710 terms. -/
def A015921.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A015978.P5896666385813148863

`A063524(A103378(n+1))`
-/

namespace A015978.P5896666385813148863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A103378 (n + 1)).toNat

end

end A015978.P5896666385813148863

noncomputable section

/-- A015978: Inverse of 1969th cyclotomic polynomial.

Offset 0, canonical program `A015978.P5896666385813148863`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 179 terms. -/
def A015978 (n : ℕ) : ℤ :=
  A015978.P5896666385813148863.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 179 terms. -/
def A015978.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A015995.P845519996712568226

`(2+A048785(n+1))/3`
-/

namespace A015995.P845519996712568226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + A048785 (n + 1) : ℚ) / 3

end

end A015995.P845519996712568226

noncomputable section

/-- A015995: a(n) = (tau(n^3)+2)/3.

Offset 1, canonical program `A015995.P845519996712568226`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A015995 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A015995.P845519996712568226.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A015995.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A016001.P16954826442227612215

`floor(A344329(n+1)/3)/2+1`
-/

namespace A016001.P16954826442227612215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(A344329 (n + 1) : ℚ) / 3⌋ : ℚ) / 2 + 1

end

end A016001.P16954826442227612215

noncomputable section

/-- A016001: a(n) = (tau(n^6)+5)/6.

Offset 1, canonical program `A016001.P16954826442227612215`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A016001 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A016001.P16954826442227612215.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A016001.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A016003.P15596064281964697989

`ceil(A344335(1+n)/8)`
-/

namespace A016003.P15596064281964697989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A344335 (1 + n) : ℚ) / 8⌉

end

end A016003.P15596064281964697989

noncomputable section

/-- A016003: a(n) = (tau(n^8)+7)/8.

Offset 1, canonical program `A016003.P15596064281964697989`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A016003 (n : ℕ) : ℤ :=
  A016003.P15596064281964697989.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A016003.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A016005.P14973226146040033123

`ceil(A344336(1+n)/9)`
-/

namespace A016005.P14973226146040033123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A344336 (1 + n) : ℚ) / 9⌉

end

end A016005.P14973226146040033123

noncomputable section

/-- A016005: a(n) = (tau(n^9)+8)/9.

Offset 1, canonical program `A016005.P14973226146040033123`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A016005 (n : ℕ) : ℤ :=
  A016005.P14973226146040033123.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A016005.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A016047.P6449722243398759847

`A020639(A001348(n+1))`
-/

namespace A016047.P6449722243398759847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001348 (n + 1)).toNat

end

end A016047.P6449722243398759847

noncomputable section

/-- A016047: Smallest prime factor of Mersenne numbers 2^p-1, where p is prime.

Offset 1, canonical program `A016047.P6449722243398759847`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A016047 (n : ℕ) : ℤ :=
  A016047.P6449722243398759847.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A016047.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A016052.P16387825715003404480

`A062028(a(n-1))` with `a(0)=3`
-/

namespace A016052.P16387825715003404480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A062028 (a (n - 1)).toNat

end

end A016052.P16387825715003404480

noncomputable section

/-- A016052: a(1) = 3; for n >= 1, a(n+1) = a(n) + sum of its digits.

Offset 1, canonical program `A016052.P16387825715003404480`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A016052 (n : ℕ) : ℤ :=
  A016052.P16387825715003404480.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A016052.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A016096.P6894083767046586145

`A062028(a(n-1))` with `a(0)=9`
-/

namespace A016096.P6894083767046586145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  A062028 (a (n - 1)).toNat

end

end A016096.P6894083767046586145

noncomputable section

/-- A016096: a(n+1) = a(n) + sum of its digits, with a(1) = 9.

Offset 1, canonical program `A016096.P6894083767046586145`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A016096 (n : ℕ) : ℤ :=
  A016096.P6894083767046586145.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A016096.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A016128.P1838991919088230119

`C(A051159(A096304(n+1)), A210631(n+1))`
-/

namespace A016128.P1838991919088230119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A051159 (A096304 (n + 1)).toNat).toNat (A210631 (n + 1)).toNat

end

end A016128.P1838991919088230119

noncomputable section

/-- A016128: Inverse of 2119th cyclotomic polynomial.

Offset 0, canonical program `A016128.P1838991919088230119`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 163 terms. -/
def A016128 (n : ℕ) : ℤ :=
  (A016128.P1838991919088230119.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 163 terms. -/
def A016128.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A016156.P1939154745242253673

`A154272(A111897(n+1)!)`
-/

namespace A016156.P1939154745242253673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (Nat.factorial (A111897 (n + 1)).toNat)

end

end A016156.P1939154745242253673

noncomputable section

/-- A016156: Inverse of 2147th cyclotomic polynomial.

Offset 0, canonical program `A016156.P1939154745242253673`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A016156 (n : ℕ) : ℤ :=
  A016156.P1939154745242253673.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A016156.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A017670.P10675654441448400355

`(n+1)^3/gcd(A001158(n+1), A276634(n+1))`
-/

namespace A017670.P10675654441448400355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℚ) / (Int.gcd (A001158 (n + 1)) (A276634 (n + 1)) : ℚ)

end

end A017670.P10675654441448400355

noncomputable section

/-- A017670: Denominator of sum of -3rd powers of divisors of n.

Offset 1, canonical program `A017670.P10675654441448400355`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A017670 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A017670.P10675654441448400355.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A017670.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A017671.P13542887879619195653

`A001159(n+1)/gcd(A001159(n+1), A279363(n+1))`
-/

namespace A017671.P13542887879619195653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001159 (n + 1) : ℚ) / (Int.gcd (A001159 (n + 1)) (A279363 (n + 1)) : ℚ)

end

end A017671.P13542887879619195653

noncomputable section

/-- A017671: Numerator of sum of -4th powers of divisors of n.

Offset 1, canonical program `A017671.P13542887879619195653`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A017671 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A017671.P13542887879619195653.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A017671.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A017929.P8245764009525421864

`A017911(3*n)`
-/

namespace A017929.P8245764009525421864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017911 (3 * n)

end

end A017929.P8245764009525421864

noncomputable section

/-- A017929: Powers of sqrt(8) rounded to nearest integer.

Offset 0, canonical program `A017929.P8245764009525421864`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A017911, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A017929 (n : ℕ) : ℤ :=
  A017929.P8245764009525421864.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A017911, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A017929.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A017980.P8070788069916850451

`A017979(n+3)-A017979(n)`
-/

namespace A017980.P8070788069916850451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017979 (n + 3) - A017979 n

end

end A017980.P8070788069916850451

noncomputable section

/-- A017980: Powers of cube root of 2 rounded to nearest integer.

Offset 0, canonical program `A017980.P8070788069916850451`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 994 terms. -/
def A017980 (n : ℕ) : ℤ :=
  A017980.P8070788069916850451.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 994 terms. -/
def A017980.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018002.P8127039911767979249

`A017984(2*n)`
-/

namespace A018002.P8127039911767979249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017984 (2 * n)

end

end A018002.P8127039911767979249

noncomputable section

/-- A018002: Powers of cube root of 9 rounded up.

Offset 0, canonical program `A018002.P8127039911767979249`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 315 terms. -/
def A018002 (n : ℕ) : ℤ :=
  A018002.P8127039911767979249.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 315 terms. -/
def A018002.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018011.P4444572748357274726

`A018009(n)+Δ[floor(2*n/3)]`
-/

namespace A018011.P4444572748357274726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018009 n + (f1 (n + 1) - f1 n)

end

end A018011.P4444572748357274726

noncomputable section

/-- A018011: Powers of cube root of 12 rounded up.

Offset 0, canonical program `A018011.P4444572748357274726`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 278 terms. -/
def A018011 (n : ℕ) : ℤ :=
  A018011.P4444572748357274726.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 278 terms. -/
def A018011.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018014.P17107100277226627898

`A018012(n)+n²%3`
-/

namespace A018014.P17107100277226627898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018012 n + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018014.P17107100277226627898

noncomputable section

/-- A018014: Powers of cube root of 13 rounded up.

Offset 0, canonical program `A018014.P17107100277226627898`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. -/
def A018014 (n : ℕ) : ℤ :=
  A018014.P17107100277226627898.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. -/
def A018014.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018021.P7508653445478068740

`A017985(2*n)`
-/

namespace A018021.P7508653445478068740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017985 (2 * n)

end

end A018021.P7508653445478068740

noncomputable section

/-- A018021: Powers of cube root of 16 rounded down.

Offset 0, canonical program `A018021.P7508653445478068740`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. -/
def A018021 (n : ℕ) : ℤ :=
  A018021.P7508653445478068740.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. -/
def A018021.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018023.P2764851076062228804

`A017987(2*n)`
-/

namespace A018023.P2764851076062228804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017987 (2 * n)

end

end A018023.P2764851076062228804

noncomputable section

/-- A018023: Powers of cube root of 16 rounded up.

Offset 0, canonical program `A018023.P2764851076062228804`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. -/
def A018023 (n : ℕ) : ℤ :=
  A018023.P2764851076062228804.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. -/
def A018023.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018118.P12109557609516531110

`floor((A018117(n+5)+1)/2)`
-/

namespace A018118.P12109557609516531110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018117 (n + 5) + 1 : ℚ) / 2⌋

end

end A018118.P12109557609516531110

noncomputable section

/-- A018118: Powers of fifth root of 2 rounded to nearest integer.

Offset 0, canonical program `A018118.P12109557609516531110`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1656 terms. -/
def A018118 (n : ℕ) : ℤ :=
  A018118.P12109557609516531110.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1656 terms. -/
def A018118.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018119.P8742798569925089374

`A018117(n)+A011558(n)`
-/

namespace A018119.P8742798569925089374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018117 n + A011558 n

end

end A018119.P8742798569925089374

noncomputable section

/-- A018119: Powers of fifth root of 2 rounded up.

Offset 0, canonical program `A018119.P8742798569925089374`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1661 terms. -/
def A018119 (n : ℕ) : ℤ :=
  A018119.P8742798569925089374.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1661 terms. -/
def A018119.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018120.P6271314406010207698

`floor(sqrt(A018138(n)))`
-/

namespace A018120.P6271314406010207698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A018138 n)

end

end A018120.P6271314406010207698

noncomputable section

/-- A018120: Powers of fifth root of 3 rounded down.

Offset 0, canonical program `A018120.P6271314406010207698`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 524 terms. -/
def A018120 (n : ℕ) : ℤ :=
  A018120.P6271314406010207698.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 524 terms. -/
def A018120.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018126.P18140258307609111398

`A018128(n)-A011558(n)`
-/

namespace A018126.P18140258307609111398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018128 n - A011558 n

end

end A018126.P18140258307609111398

noncomputable section

/-- A018126: Powers of fifth root of 5 rounded down.

Offset 0, canonical program `A018126.P18140258307609111398`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 716 terms. -/
def A018126 (n : ℕ) : ℤ :=
  A018126.P18140258307609111398.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 716 terms. -/
def A018126.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018145.P3977841845538844577

`ceil(A018146(2*n)/A018146(n))`
-/

namespace A018145.P3977841845538844577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018146 (2 * n) : ℚ) / (A018146 n : ℚ)⌉

end

end A018145.P3977841845538844577

noncomputable section

/-- A018145: Powers of fifth root of 11 rounded to nearest integer.

Offset 0, canonical program `A018145.P3977841845538844577`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. -/
def A018145 (n : ℕ) : ℤ :=
  A018145.P3977841845538844577.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. -/
def A018145.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018149.P13010487118839459935

`A018147(n)+A011558(n)`
-/

namespace A018149.P13010487118839459935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018147 n + A011558 n

end

end A018149.P13010487118839459935

noncomputable section

/-- A018149: Powers of fifth root of 12 rounded up.

Offset 0, canonical program `A018149.P13010487118839459935`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 464 terms. -/
def A018149 (n : ℕ) : ℤ :=
  A018149.P13010487118839459935.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 464 terms. -/
def A018149.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018152.P17244962921930450128

`ceil(A018151(2*n)/A018151(n))`
-/

namespace A018152.P17244962921930450128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018151 (2 * n) : ℚ) / (A018151 n : ℚ)⌉

end

end A018152.P17244962921930450128

noncomputable section

/-- A018152: Powers of fifth root of 13 rounded up.

Offset 0, canonical program `A018152.P17244962921930450128`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 225 terms. -/
def A018152 (n : ℕ) : ℤ :=
  A018152.P17244962921930450128.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 225 terms. -/
def A018152.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018155.P10237962941858563623

`A018153(n)+A011558(n)`
-/

namespace A018155.P10237962941858563623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018153 n + A011558 n

end

end A018155.P10237962941858563623

noncomputable section

/-- A018155: Powers of fifth root of 14 rounded up.

Offset 0, canonical program `A018155.P10237962941858563623`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 437 terms. -/
def A018155 (n : ℕ) : ℤ :=
  A018155.P10237962941858563623.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 437 terms. -/
def A018155.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018156.P7569426342522992677

`A018158(n)-A011558(n)`
-/

namespace A018156.P7569426342522992677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018158 n - A011558 n

end

end A018156.P7569426342522992677

noncomputable section

/-- A018156: Powers of fifth root of 15 rounded down.

Offset 0, canonical program `A018156.P7569426342522992677`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 426 terms. -/
def A018156 (n : ℕ) : ℤ :=
  A018156.P7569426342522992677.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 426 terms. -/
def A018156.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018161.P6356870683678075885

`A018125(2*n)`
-/

namespace A018161.P6356870683678075885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018125 (2 * n)

end

end A018161.P6356870683678075885

noncomputable section

/-- A018161: Powers of fifth root of 16 rounded up.

Offset 0, canonical program `A018161.P6356870683678075885`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 416 terms. -/
def A018161 (n : ℕ) : ℤ :=
  A018161.P6356870683678075885.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 416 terms. -/
def A018161.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018176.P918138688999406290

`A018174(n)+A011558(n)`
-/

namespace A018176.P918138688999406290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018174 n + A011558 n

end

end A018176.P918138688999406290

noncomputable section

/-- A018176: Powers of fifth root of 21 rounded up.

Offset 0, canonical program `A018176.P918138688999406290`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 379 terms. -/
def A018176 (n : ℕ) : ℤ :=
  A018176.P918138688999406290.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 379 terms. -/
def A018176.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018182.P9553968348427495281

`ceil(sqrt(A018181(2*n)))`
-/

namespace A018182.P9553968348427495281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A018181 (2 * n) : ℝ)⌉

end

end A018182.P9553968348427495281

noncomputable section

/-- A018182: Powers of fifth root of 23 rounded up.

Offset 0, canonical program `A018182.P9553968348427495281`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 184 terms. -/
def A018182 (n : ℕ) : ℤ :=
  A018182.P9553968348427495281.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 184 terms. -/
def A018182.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018243.P17464429358905942594

`A113788(1+n)-A063524(n)`
-/

namespace A018243.P17464429358905942594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113788 (1 + n) - A063524 n

end

end A018243.P17464429358905942594

noncomputable section

/-- A018243: Inverse Euler transform of A000931.

Offset 1, canonical program `A018243.P17464429358905942594`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 842 terms. -/
def A018243 (n : ℕ) : ℤ :=
  A018243.P17464429358905942594.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 842 terms. -/
def A018243.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018252.P12209368398324920531

`A141468(2+n)`
-/

namespace A018252.P12209368398324920531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (2 + n)

end

end A018252.P12209368398324920531

noncomputable section

/-- A018252: The nonprime numbers: 1 together with the composite numbers, A002808.

Offset 1, canonical program `A018252.P12209368398324920531`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A018252.anchor (n : ℕ) (hn : 1 ≤ n) : A018252 n = (Nat.nth (fun k => ¬ k.Prime) n : ℤ)` in `Proof.A018.A018252`. -/
def A018252 (n : ℕ) : ℤ :=
  A018252.P12209368398324920531.a (n - 1)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A018252.anchor (n : ℕ) (hn : 1 ≤ n) : A018252 n = (Nat.nth (fun k => ¬ k.Prime) n : ℤ)` in `Proof.A018.A018252`. -/
def A018252.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A018823.P12096141700946058092

`A000414(A011760(n+1)+7)`
-/

namespace A018823.P12096141700946058092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000414 (A011760 (n + 1) + 7).toNat

end

end A018823.P12096141700946058092

noncomputable section

/-- A018823: n is the sum of k nonzero squares for all 4 <= k <= n-14.

Offset 1, canonical program `A018823.P12096141700946058092`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9992 terms. -/
def A018823 (n : ℕ) : ℤ :=
  A018823.P12096141700946058092.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9992 terms. -/
def A018823.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A018824.P9558934617660757255

`A047700(8+n)`
-/

namespace A018824.P9558934617660757255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047700 (8 + n)

end

end A018824.P9558934617660757255

noncomputable section

/-- A018824: n is the sum of k nonzero squares for all 5 <= k <= n-14 (contains all integers >= 19 except 33).

Offset 1, canonical program `A018824.P9558934617660757255`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9993 terms. -/
def A018824 (n : ℕ) : ℤ :=
  A018824.P9558934617660757255.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9993 terms. -/
def A018824.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A019445.P1138879738432013410

`(n+1)*A019446(n+1)`
-/

namespace A019445.P1138879738432013410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A019446 (n + 1)

end

end A019445.P1138879738432013410

noncomputable section

/-- A019445: Form a permutation of the positive integers, p_1, p_2, ..., such that the average of each initial segment is an integer, using the greedy algorithm to define p_n; sequence gives p_1 + ... + p_n.

Offset 1, canonical program `A019445.P1138879738432013410`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019445 (n : ℕ) : ℤ :=
  A019445.P1138879738432013410.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019445.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A019463.P7413512839023386045

`A081123(n)+A019461(n)`
-/

namespace A019463.P7413512839023386045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081123 n + A019461 n

end

end A019463.P7413512839023386045

noncomputable section

/-- A019463: Add 1, multiply by 1, add 2, multiply by 2, etc., start with 1.

Offset 0, canonical program `A019463.P7413512839023386045`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. -/
def A019463 (n : ℕ) : ℤ :=
  A019463.P7413512839023386045.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. -/
def A019463.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A019467.P17540180294228994165

`A008486(eq[1, A039969(n)]+1)`
-/

namespace A019467.P17540180294228994165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039969 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A019467.P17540180294228994165

noncomputable section

/-- A019467: (n-2)nd Catalan number is congruent to n/3 mod n.

Offset 1, canonical program `A019467.P17540180294228994165`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 383 terms. -/
def A019467 (n : ℕ) : ℤ :=
  A019467.P17540180294228994165.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 383 terms. -/
def A019467.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A019523.P11857034925577887048

`a(n-1)*10^A055642(A000045(n+1))+A000045(n+1)` with `a(0)=1`
-/

namespace A019523.P11857034925577887048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * (10 : ℚ) ^ (A055642 (A000045 (n + 1)).toNat : ℤ) + (A000045 (n + 1) : ℚ)

end

end A019523.P11857034925577887048

noncomputable section

/-- A019523: Concatenation of Fibonacci(1) through Fibonacci(n).

Offset 1, canonical program `A019523.P11857034925577887048`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019523 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A019523.P11857034925577887048.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019523.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A019552.P234428209897043585

`A248422(2*(n+1))/4+3*(n+1)`
-/

namespace A019552.P234428209897043585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248422 (2 * (n + 1)) : ℚ) / 4 + (3 * (n + 1) : ℚ)

end

end A019552.P234428209897043585

noncomputable section

/-- A019552: a(n) is the concatenation of n and 4n.

Offset 1, canonical program `A019552.P234428209897043585`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A019552 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A019552.P234428209897043585.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A019552.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A019554.P934973065694448032

`sqrt((n+1)*A007913(n+1))`
-/

namespace A019554.P934973065694448032
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((n + 1 : ℤ) * A007913 (n + 1) : ℝ)

end

end A019554.P934973065694448032

noncomputable section

/-- A019554: Smallest number whose square is divisible by n.

Offset 1, canonical program `A019554.P934973065694448032`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019554 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A019554.P934973065694448032.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019554.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A019560.P6308997098226011224

`A008412(2*n)`
-/

namespace A019560.P6308997098226011224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008412 (2 * n)

end

end A019560.P6308997098226011224

noncomputable section

/-- A019560: Coordination sequence for C_4 lattice.

Offset 0, canonical program `A019560.P6308997098226011224`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019560 (n : ℕ) : ℤ :=
  A019560.P6308997098226011224.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019560.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A019563.P17268323509037775158

`A008415(2*n)`
-/

namespace A019563.P17268323509037775158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008415 (2 * n)

end

end A019563.P17268323509037775158

noncomputable section

/-- A019563: Coordination sequence for C_7 lattice.

Offset 0, canonical program `A019563.P17268323509037775158`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019563 (n : ℕ) : ℤ :=
  A019563.P17268323509037775158.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A019563.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A019594.P5449280343673325443

`A004956(n+1)-A019587(n+1)`
-/

namespace A019594.P5449280343673325443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004956 (n + 1) - A019587 (n + 1)

end

end A019594.P5449280343673325443

noncomputable section

/-- A019594: Conway's "para-budding" sequence.

Offset 0, canonical program `A019594.P5449280343673325443`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A019594 (n : ℕ) : ℤ :=
  A019594.P5449280343673325443.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A019594.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020647.P16804199709605710012

`A043529(2*n)*A046699(3*n+1)`
-/

namespace A020647.P16804199709605710012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043529 (2 * n) * A046699 (3 * n + 1)

end

end A020647.P16804199709605710012

noncomputable section

/-- A020647: Least positive integer k for which 8^n divides k!.

Offset 0, canonical program `A020647.P16804199709605710012`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. -/
def A020647 (n : ℕ) : ℤ :=
  A020647.P16804199709605710012.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. -/
def A020647.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020648.P9373385446498543105

`A007844(2*n)`
-/

namespace A020648.P9373385446498543105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007844 (2 * n)

end

end A020648.P9373385446498543105

noncomputable section

/-- A020648: Least positive integer k for which 9^n divides k!.

Offset 0, canonical program `A020648.P9373385446498543105`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A020648 (n : ℕ) : ℤ :=
  A020648.P9373385446498543105.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A020648.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020672.P16459092017734974211

`eq[A164848(n+1), A229062(n)]`
-/

namespace A020672.P16459092017734974211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164848 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229062 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A020672.P16459092017734974211

noncomputable section

/-- A020672: Numbers of form x^2 + 9 y^2.

Offset 1, canonical program `A020672.P16459092017734974211`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7030 terms. -/
def A020672 (n : ℕ) : ℤ :=
  (A020672.P16459092017734974211.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7030 terms. -/
def A020672.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020677.P12141878767396730342

`filter[floor((n+2)/3+n), A353816(#)]`
-/

namespace A020677.P12141878767396730342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 3 + (n : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353816 (f1 j).toNat = 1) n)

end

end A020677.P12141878767396730342

noncomputable section

/-- A020677: Numbers of form 3*x^2 + 4*y^2.

Offset 1, canonical program `A020677.P12141878767396730342`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A020677 (n : ℕ) : ℤ :=
  A020677.P12141878767396730342.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A020677.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020717.P17284353324538551803

`A020706(n+1)`
-/

namespace A020717.P17284353324538551803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020706 (n + 1)

end

end A020717.P17284353324538551803

noncomputable section

/-- A020717: Pisot sequences L(6,9), E(6,9).

Offset 0, canonical program `A020717.P17284353324538551803`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A020717 (n : ℕ) : ℤ :=
  A020717.P17284353324538551803.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A020717.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A020900.P12967914466540950521

`A000720(A100484(n+1))`
-/

namespace A020900.P12967914466540950521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A100484 (n + 1)).toNat

end

end A020900.P12967914466540950521

noncomputable section

/-- A020900: Greatest k such that k-th prime < twice n-th prime.

Offset 1, canonical program `A020900.P12967914466540950521`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A020900 (n : ℕ) : ℤ :=
  A020900.P12967914466540950521.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A020900.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A020912.P8194692202757889230

`ceil(A020909(1+n)/2)`
-/

namespace A020912.P8194692202757889230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A020909 (1 + n) : ℚ) / 2⌉

end

end A020912.P8194692202757889230

noncomputable section

/-- A020912: Number of terms in base 4 representation of n-th Fibonacci number.

Offset 1, canonical program `A020912.P8194692202757889230`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A020912 (n : ℕ) : ℤ :=
  A020912.P8194692202757889230.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A020912.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020934.P9339839976458675404

`A000720(A001749(1+n))`
-/

namespace A020934.P9339839976458675404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A001749 (1 + n)).toNat

end

end A020934.P9339839976458675404

noncomputable section

/-- A020934: Greatest k such that (k-th prime) < (4 times n-th prime).

Offset 1, canonical program `A020934.P9339839976458675404`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2762 terms. -/
def A020934 (n : ℕ) : ℤ :=
  A020934.P9339839976458675404.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2762 terms. -/
def A020934.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020936.P15313159851543403046

`A000720(A138636(1+n))`
-/

namespace A020936.P15313159851543403046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A138636 (1 + n)).toNat

end

end A020936.P15313159851543403046

noncomputable section

/-- A020936: Greatest k such that (k-th prime) < (6 times n-th prime).

Offset 1, canonical program `A020936.P15313159851543403046`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1928 terms. -/
def A020936 (n : ℕ) : ℤ :=
  A020936.P15313159851543403046.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1928 terms. -/
def A020936.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020937.P6390950352906221461

`A000720(A272470(1+n))`
-/

namespace A020937.P6390950352906221461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A272470 (1 + n)).toNat

end

end A020937.P6390950352906221461

noncomputable section

/-- A020937: Greatest k such that (k-th prime) < (7 times n-th prime).

Offset 1, canonical program `A020937.P6390950352906221461`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1676 terms. -/
def A020937 (n : ℕ) : ℤ :=
  A020937.P6390950352906221461.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1676 terms. -/
def A020937.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020967.P16043501372584787749

`A184922(1+n)+A020965(n+1)`
-/

namespace A020967.P16043501372584787749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184922 (1 + n) + A020965 (n + 1)

end

end A020967.P16043501372584787749

noncomputable section

/-- A020967: a(n) = Sum_{k >=1} floor(n*sqrt(2)^(3-k)).

Offset 1, canonical program `A020967.P16043501372584787749`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A020967 (n : ℕ) : ℤ :=
  A020967.P16043501372584787749.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A020967.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A020991.P15902919447336606549

`A020988(floor(log2(n+1)))+A000695(n)`
-/

namespace A020991.P15902919447336606549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020988 (Nat.log 2 (n + 1)) + A000695 n

end

end A020991.P15902919447336606549

noncomputable section

/-- A020991: Largest value of k for which Golay-Rudin-Shapiro sequence A020986(k) = n.

Offset 1, canonical program `A020991.P15902919447336606549`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A020991 (n : ℕ) : ℤ :=
  A020991.P15902919447336606549.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A020991.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A021409.P17093460775978934110

`A289207(A007095(2*n))%10`
-/

namespace A021409.P17093460775978934110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289207 (A007095 (2 * n)).toNat) 10

end

end A021409.P17093460775978934110

noncomputable section

/-- A021409: Decimal expansion of 1/405.

Offset 0, canonical program `A021409.P17093460775978934110`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3281 terms. -/
def A021409 (n : ℕ) : ℤ :=
  A021409.P17093460775978934110.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3281 terms. -/
def A021409.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022166.P334113423595562006

`A157638(n)/A007318(n)`
-/

namespace A022166.P334113423595562006
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157638 n : ℚ) / (A007318 n : ℚ)

end

end A022166.P334113423595562006

noncomputable section

/-- A022166: Triangle of Gaussian binomial coefficients (or q-binomial coefficients) [n,k] for q = 2.

Offset 0, canonical program `A022166.P334113423595562006`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 645 terms. -/
def A022166 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A022166.P334113423595562006.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 645 terms. -/
def A022166.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022290.P8838379397811908335

`n-∑[A000071(val(A288534(n), 2)+1)]`
-/

namespace A022290.P8838379397811908335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (SequenceMachineLib.valuation (A288534 n).toNat 2 + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022290.P8838379397811908335

noncomputable section

/-- A022290: Replace 2^k in binary expansion of n with Fibonacci(k+2).

Offset 0, canonical program `A022290.P8838379397811908335`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022290 (n : ℕ) : ℤ :=
  A022290.P8838379397811908335.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022290.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022292.P4350502724997210221

`eq[A071054(n), A216345(n+1)]`
-/

namespace A022292.P4350502724997210221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071054 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P4350502724997210221

noncomputable section

/-- A022292: Exactly half of first a(n) terms of Kolakoski sequence A000002 are 1's (not known to be infinite).

Offset 0, canonical program `A022292.P4350502724997210221`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 659 terms. -/
def A022292 (n : ℕ) : ℤ :=
  (A022292.P4350502724997210221.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 659 terms. -/
def A022292.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022330.P2680287908115974667

`A071521(A000244(n))`
-/

namespace A022330.P2680287908115974667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071521 (A000244 n).toNat

end

end A022330.P2680287908115974667

noncomputable section

/-- A022330: Index of 3^n within sequence of numbers of form 2^i*3^j (A003586).

Offset 0, canonical program `A022330.P2680287908115974667`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022330 (n : ℕ) : ℤ :=
  A022330.P2680287908115974667.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022330.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A022331.P8664898724011485179

`A071521(A000079(n))`
-/

namespace A022331.P8664898724011485179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071521 (A000079 n).toNat

end

end A022331.P8664898724011485179

noncomputable section

/-- A022331: Index of 2^n within sequence of numbers of form 2^i*3^j (A003586).

Offset 0, canonical program `A022331.P8664898724011485179`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022331 (n : ℕ) : ℤ :=
  A022331.P8664898724011485179.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022331.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A022340.P3334581410869230776

`A003714(A022342(n+1))`
-/

namespace A022340.P3334581410869230776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 (A022342 (n + 1)).toNat

end

end A022340.P3334581410869230776

noncomputable section

/-- A022340: Even Fibbinary numbers (A003714); also a(n) = 2*Fibbinary(n).

Offset 0, canonical program `A022340.P3334581410869230776`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A022340 (n : ℕ) : ℤ :=
  A022340.P3334581410869230776.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A022340.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A022341.P2847779761458071812

`4*A003714(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022341.P2847779761458071812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A003714 n + 1

end

end A022341.P2847779761458071812

noncomputable section

/-- A022341: a(n) = 4*A003714(n) + 1; the odd Fibbinary numbers.

Offset 0, canonical program `A022341.P2847779761458071812`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A022341 (n : ℕ) : ℤ :=
  A022341.P2847779761458071812.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003714, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A022341.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A022420.P1787372392333794855

`A374359(1+n)+A022418(n)`
-/

namespace A022420.P1787372392333794855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374359 (1 + n) + A022418 n

end

end A022420.P1787372392333794855

noncomputable section

/-- A022420: Kim-sums: "Kimberling sums" K_n + K_9.

Offset 0, canonical program `A022420.P1787372392333794855`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022420 (n : ℕ) : ℤ :=
  A022420.P1787372392333794855.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022420.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022442.P624374322279820883

`6*n+3-A022441(n)`
-/

namespace A022442.P624374322279820883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * n + 3 : ℤ) - A022441 n

end

end A022442.P624374322279820883

noncomputable section

/-- A022442: a(n) = c(n) + c(n-1) where c is the sequence of numbers not in a.

Offset 0, canonical program `A022442.P624374322279820883`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022442 (n : ℕ) : ℤ :=
  A022442.P624374322279820883.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022442.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022447.P13400589638145703350

`A062298(A288469(n+1)+A000007(n))`
-/

namespace A022447.P13400589638145703350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062298 (A288469 (n + 1) + A000007 n).toNat

end

end A022447.P13400589638145703350

noncomputable section

/-- A022447: Fractal sequence of the dispersion of the primes.

Offset 1, canonical program `A022447.P13400589638145703350`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022447 (n : ℕ) : ℤ :=
  A022447.P13400589638145703350.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022447.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022461.P17113546120949204048

`A006094(n+2)%A000040(n+1)`
-/

namespace A022461.P17113546120949204048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006094 (n + 2)) (A000040 (n + 1))

end

end A022461.P17113546120949204048

noncomputable section

/-- A022461: a(n) = prime(n+1)*prime(n+2) mod prime(n).

Offset 1, canonical program `A022461.P17113546120949204048`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022461 (n : ℕ) : ℤ :=
  A022461.P17113546120949204048.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022461.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A022544.P10438858882280228119

`eq[0, A229062(n)]`
-/

namespace A022544.P10438858882280228119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229062 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022544.P10438858882280228119

noncomputable section

/-- A022544: Numbers that are not the sum of 2 squares.

Offset 1, canonical program `A022544.P10438858882280228119`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022544 (n : ℕ) : ℤ :=
  (A022544.P10438858882280228119.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022544.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022758.P3596448552410962417

`A005099(n+1)+floor(p?[2*n+2*n+1]/4)`
-/

namespace A022758.P3596448552410962417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005099 (n + 1) + ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 4⌋

end

end A022758.P3596448552410962417

noncomputable section

/-- A022758: (n-th 4k+1 prime plus n-th 4k+3 prime)/4.

Offset 1, canonical program `A022758.P3596448552410962417`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022758 (n : ℕ) : ℤ :=
  A022758.P3596448552410962417.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022758.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022762.P18043620693348096952

`A005123(n+1)+A005122(n+1)`
-/

namespace A022762.P18043620693348096952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005123 (n + 1) + A005122 (n + 1)

end

end A022762.P18043620693348096952

noncomputable section

/-- A022762: (n-th 8k+1 prime plus n-th 8k+7 prime)/8.

Offset 1, canonical program `A022762.P18043620693348096952`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022762 (n : ℕ) : ℤ :=
  A022762.P18043620693348096952.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022762.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022764.P10146463565592433614

`A022763(n+1)/8`
-/

namespace A022764.P10146463565592433614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022763 (n + 1) : ℚ) / 8

end

end A022764.P10146463565592433614

noncomputable section

/-- A022764: (n-th 8k+3 prime plus n-th 8k+5 prime)/8.

Offset 1, canonical program `A022764.P10146463565592433614`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022764 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A022764.P10146463565592433614.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022764.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A022784.P14648871505611230013

`a(n-1)+A277644(n)+1` with `a(0)=1`
-/

namespace A022784.P14648871505611230013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A277644 n + 1)

end

end A022784.P14648871505611230013

noncomputable section

/-- A022784: Place where n-th 1 occurs in A023122.

Offset 1, canonical program `A022784.P14648871505611230013`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3301 terms. -/
def A022784 (n : ℕ) : ℤ :=
  A022784.P14648871505611230013.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3301 terms. -/
def A022784.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022806.P955735887301753164

`A022843(n+1)+A054385(n+1)`
-/

namespace A022806.P955735887301753164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022843 (n + 1) + A054385 (n + 1)

end

end A022806.P955735887301753164

noncomputable section

/-- A022806: a(n) = B(n) + c(n) where B(n) is Beatty sequence [ n*e ] and c is the complement of B.

Offset 1, canonical program `A022806.P955735887301753164`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054385, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A022806 (n : ℕ) : ℤ :=
  A022806.P955735887301753164.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054385, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A022806.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A022810.P14713839583043034836

`A023499(n)+A020701(n)`
-/

namespace A022810.P14713839583043034836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023499 n + A020701 n

end

end A022810.P14713839583043034836

noncomputable section

/-- A022810: a(n) = L(n+2) + c(n) where L(k) is the k-th Lucas number and c(n) is the n-th number that is 1 or 3 or is not a Lucas number.

Offset 1, canonical program `A022810.P14713839583043034836`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 476 terms. -/
def A022810 (n : ℕ) : ℤ :=
  A022810.P14713839583043034836.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 476 terms. -/
def A022810.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022819.P904472946109126390

`floor(A006675(n)/A000142(n))`
-/

namespace A022819.P904472946109126390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006675 n : ℚ) / (A000142 n : ℚ)⌋

end

end A022819.P904472946109126390

noncomputable section

/-- A022819: a(n) = floor(1/(n-1) + 2/(n-2) + 3/(n-3) + ... + (n-1)/1).

Offset 0, canonical program `A022819.P904472946109126390`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022819 (n : ℕ) : ℤ :=
  A022819.P904472946109126390.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A022819.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A022823.P17386922899225614177

`A022822(2+n)+1+n`
-/

namespace A022823.P17386922899225614177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022822 (2 + n) + 1 + (n : ℤ)

end

end A022823.P17386922899225614177

noncomputable section

/-- A022823: a(n) = [ (2n+1)/(n-1) ] + [ (2n+2)/(n-2) ] + ... + [ (3n-1)/1 ].

Offset 2, canonical program `A022823.P17386922899225614177`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022823 (n : ℕ) : ℤ :=
  A022823.P17386922899225614177.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022823.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022879.P16818398562923498573

`A005614(n)*A159876(∑[A005614(n)])`
-/

namespace A022879.P16818398562923498573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 n * A159876 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A022879.P16818398562923498573

noncomputable section

/-- A022879: The number of numbers [ [ ix ]jx ] that equal n, where i >= 1, j >= 1 and x=(1+sqrt(5))/2. a(n)=0 iff n is in Beatty sequence A001950.

Offset 1, canonical program `A022879.P16818398562923498573`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022879 (n : ℕ) : ℤ :=
  A022879.P16818398562923498573.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022879.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022884.P12664025452067953784

`eq[A001223(n+1), A001223(n+3)]+1`
-/

namespace A022884.P12664025452067953784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A022884.P12664025452067953784

noncomputable section

/-- A022884: Numbers k such that prime(k) + prime(k+3) = prime(k+1) + prime(k+2).

Offset 1, canonical program `A022884.P12664025452067953784`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4572 terms. -/
def A022884 (n : ℕ) : ℤ :=
  (A022884.P12664025452067953784.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4572 terms. -/
def A022884.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A022933.P6027182554612349794

`A265133(n+1)-A265133(A028310(n))`
-/

namespace A022933.P6027182554612349794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265133 (n + 1) - A265133 (A028310 n).toNat

end

end A022933.P6027182554612349794

noncomputable section

/-- A022933: Number of e^m between 2^n and 2^(n+1).

Offset 0, canonical program `A022933.P6027182554612349794`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022933 (n : ℕ) : ℤ :=
  A022933.P6027182554612349794.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A022933.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023162.P291127662282880267

`eq[n, A132634(n+1)%(n+1)]+1`
-/

namespace A023162.P291127662282880267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A132634 (n + 1)) (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A023162.P291127662282880267

noncomputable section

/-- A023162: Numbers k such that F(k) == -1 (mod k), where F(n) = A000045(n) is the n-th Fibonacci number.

Offset 1, canonical program `A023162.P291127662282880267`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1767 terms. -/
def A023162 (n : ℕ) : ℤ :=
  (A023162.P291127662282880267.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1767 terms. -/
def A023162.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023163.P11434462362626889777

`eq[A002708(n+1), A014681(n)]+1`
-/

namespace A023163.P11434462362626889777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A023163.P11434462362626889777

noncomputable section

/-- A023163: Numbers k such that Fibonacci(k) == -2 (mod k).

Offset 1, canonical program `A023163.P11434462362626889777`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. -/
def A023163 (n : ℕ) : ℤ :=
  (A023163.P11434462362626889777.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. -/
def A023163.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023173.P5299766691977123693

`eq[n, n*A002708(n+1)]+1`
-/

namespace A023173.P5299766691977123693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A002708 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A023173.P5299766691977123693

noncomputable section

/-- A023173: Numbers k such that Fibonacci(k) == 1 (mod k).

Offset 1, canonical program `A023173.P5299766691977123693`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 947 terms. -/
def A023173 (n : ℕ) : ℤ :=
  (A023173.P5299766691977123693.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 947 terms. -/
def A023173.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023174.P10020655540075246063

`eq[2-A000038(n), A002708(n+1)]+1`
-/

namespace A023174.P10020655540075246063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002708 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A023174.P10020655540075246063

noncomputable section

/-- A023174: Numbers k such that Fibonacci(k) == 2 (mod k).

Offset 1, canonical program `A023174.P10020655540075246063`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 130 terms. -/
def A023174 (n : ℕ) : ℤ :=
  (A023174.P10020655540075246063.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 130 terms. -/
def A023174.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023176.P13506540630945294316

`record[gcd(n+1, 5-A002708(n+1))]`
-/

namespace A023176.P13506540630945294316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (5 - A002708 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023176.P13506540630945294316

noncomputable section

/-- A023176: Numbers k such that Fibonacci(k) == 5 (mod k).

Offset 1, canonical program `A023176.P13506540630945294316`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 179 terms. -/
def A023176 (n : ℕ) : ℤ :=
  (A023176.P13506540630945294316.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 179 terms. -/
def A023176.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023206.P13975797796772789515

`p?[A006254(n+2)-4]`
-/

namespace A023206.P13975797796772789515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 2) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A023206.P13975797796772789515

noncomputable section

/-- A023206: Numbers m such that m and 2*m + 7 both prime.

Offset 1, canonical program `A023206.P13975797796772789515`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 840 terms. -/
def A023206 (n : ℕ) : ℤ :=
  A023206.P13975797796772789515.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 840 terms. -/
def A023206.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023217.P2024308431007413825

`p?[floor(A030432(n+1)/5)]`
-/

namespace A023217.P2024308431007413825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A030432 (n + 1) : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A023217.P2024308431007413825

noncomputable section

/-- A023217: Primes p such that 5*p + 2 is also prime.

Offset 1, canonical program `A023217.P2024308431007413825`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9573 terms. -/
def A023217 (n : ℕ) : ℤ :=
  A023217.P2024308431007413825.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9573 terms. -/
def A023217.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023220.P13118839527709711084

`p?[A087505(n+1)-1]`
-/

namespace A023220.P13118839527709711084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087505 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A023220.P13118839527709711084

noncomputable section

/-- A023220: Primes p such that 5*p + 8 is also prime.

Offset 1, canonical program `A023220.P13118839527709711084`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1360 terms. -/
def A023220 (n : ℕ) : ℤ :=
  A023220.P13118839527709711084.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1360 terms. -/
def A023220.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023235.P14625549228110075040

`floor(A136073(1+n)/9)`
-/

namespace A023235.P14625549228110075040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A136073 (1 + n) : ℚ) / 9⌋

end

end A023235.P14625549228110075040

noncomputable section

/-- A023235: Primes p such that 9*p + 8 is also prime.

Offset 1, canonical program `A023235.P14625549228110075040`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023235 (n : ℕ) : ℤ :=
  A023235.P14625549228110075040.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023235.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023239.P3515851609114574213

`p?[floor(A030432(n+1)/10)]`
-/

namespace A023239.P3515851609114574213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A030432 (n + 1) : ℚ) / 10⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A023239.P3515851609114574213

noncomputable section

/-- A023239: Primes p such that 10*p + 7 is also prime.

Offset 1, canonical program `A023239.P3515851609114574213`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6997 terms. -/
def A023239 (n : ℕ) : ℤ :=
  A023239.P3515851609114574213.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6997 terms. -/
def A023239.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023240.P429049588978761065

`floor(A055784(1+n)/10)`
-/

namespace A023240.P429049588978761065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A055784 (1 + n) : ℚ) / 10⌋

end

end A023240.P429049588978761065

noncomputable section

/-- A023240: Primes p such that 10*p + 9 is also prime.

Offset 1, canonical program `A023240.P429049588978761065`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023240 (n : ℕ) : ℤ :=
  A023240.P429049588978761065.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023240.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023416.P8124303482289229133

`A070939(n)-A000120(n)`
-/

namespace A023416.P8124303482289229133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n - A000120 n

end

end A023416.P8124303482289229133

noncomputable section

/-- A023416: Number of 0's in binary expansion of n.

Offset 0, canonical program `A023416.P8124303482289229133`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A023416.anchor (n : ℕ) : A023416 n = if n = 0 then 1 else (((Nat.digits 2 n).count 0 : ℕ) : ℤ)` in `Proof.A023.A023416`. -/
def A023416 (n : ℕ) : ℤ :=
  A023416.P8124303482289229133.a n

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A023416.anchor (n : ℕ) : A023416 n = if n = 0 then 1 else (((Nat.digits 2 n).count 0 : ℕ) : ℤ)` in `Proof.A023.A023416`. -/
def A023416.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A023495.P16408796884081559699

`A022802(2+n)`
-/

namespace A023495.P16408796884081559699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022802 (2 + n)

end

end A023495.P16408796884081559699

noncomputable section

/-- A023495: a(n) = b(n) + d(n), where b(n) = (n-th Lucas number > 3) and d(n) = (n-th non-Lucas number).

Offset 0, canonical program `A023495.P16408796884081559699`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 476 terms. -/
def A023495 (n : ℕ) : ℤ :=
  A023495.P16408796884081559699.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 476 terms. -/
def A023495.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023496.P11314521432678208606

`A022802(1+n)+A000045(n)`
-/

namespace A023496.P11314521432678208606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022802 (1 + n) + A000045 n

end

end A023496.P11314521432678208606

noncomputable section

/-- A023496: a(n) = b(n) + d(n), where b(n) = (n-th Fibonacci number > 2) and d(n) = (n-th number that is 1 or is not a Lucas number).

Offset 0, canonical program `A023496.P11314521432678208606`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. -/
def A023496 (n : ℕ) : ℤ :=
  A023496.P11314521432678208606.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. -/
def A023496.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023500.P6704142718453384351

`A023499(n)+A000045(n+1)`
-/

namespace A023500.P6704142718453384351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023499 n + A000045 (n + 1)

end

end A023500.P6704142718453384351

noncomputable section

/-- A023500: a(n) = b(n) + d(n), where b(n) = (n-th Fibonacci number > 1) and d(n) = (n-th number that is 1, 2, or 3, or is not a Lucas number).

Offset 0, canonical program `A023500.P6704142718453384351`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. -/
def A023500 (n : ℕ) : ℤ :=
  A023500.P6704142718453384351.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. -/
def A023500.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023501.P14554855581393115018

`A023499(n)+∑[A118658(n)]`
-/

namespace A023501.P14554855581393115018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023499 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023501.P14554855581393115018

noncomputable section

/-- A023501: a(n) = b(n) + d(n), where b(n) = (n-th Lucas number > 1) and d(n) = (n-th number that is 1, 2, or 3, or is not a Lucas number).

Offset 0, canonical program `A023501.P14554855581393115018`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. -/
def A023501 (n : ℕ) : ℤ :=
  A023501.P14554855581393115018.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. -/
def A023501.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023503.P1741513283774222757

`A006530(A006093(n+2))`
-/

namespace A023503.P1741513283774222757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A006093 (n + 2)).toNat

end

end A023503.P1741513283774222757

noncomputable section

/-- A023503: Greatest prime divisor of prime(n) - 1.

Offset 2, canonical program `A023503.P1741513283774222757`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023503 (n : ℕ) : ℤ :=
  A023503.P1741513283774222757.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023503.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023505.P2479297012446176422

`A078701(A006093(n+1))`
-/

namespace A023505.P2479297012446176422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078701 (A006093 (n + 1)).toNat

end

end A023505.P2479297012446176422

noncomputable section

/-- A023505: Least odd prime divisor of prime(n) - 1, or 1 if prime(n) - 1 is a power of 2.

Offset 1, canonical program `A023505.P2479297012446176422`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023505 (n : ℕ) : ℤ :=
  A023505.P2479297012446176422.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023505.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023507.P330678373377985328

`A008472(A006093(n+1))`
-/

namespace A023507.P330678373377985328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A006093 (n + 1)).toNat

end

end A023507.P330678373377985328

noncomputable section

/-- A023507: a(n) = sum of distinct prime divisors of prime(n) - 1.

Offset 1, canonical program `A023507.P330678373377985328`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023507 (n : ℕ) : ℤ :=
  A023507.P330678373377985328.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023507.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023508.P14059105083037945661

`A001222(A006093(n+1))`
-/

namespace A023508.P14059105083037945661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A006093 (n + 1)).toNat

end

end A023508.P14059105083037945661

noncomputable section

/-- A023508: Sum of exponents in prime-power factorization of n-th prime - 1.

Offset 1, canonical program `A023508.P14059105083037945661`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023508 (n : ℕ) : ℤ :=
  A023508.P14059105083037945661.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023508.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023509.P11626369917524831244

`A006530(A008864(n+1))`
-/

namespace A023509.P11626369917524831244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A008864 (n + 1)).toNat

end

end A023509.P11626369917524831244

noncomputable section

/-- A023509: Greatest prime divisor of prime(n) + 1.

Offset 1, canonical program `A023509.P11626369917524831244`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023509 (n : ℕ) : ℤ :=
  A023509.P11626369917524831244.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023509.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023511.P8838373315280343944

`A078701(A008864(n+1))`
-/

namespace A023511.P8838373315280343944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078701 (A008864 (n + 1)).toNat

end

end A023511.P8838373315280343944

noncomputable section

/-- A023511: Least odd prime divisor of prime(n) + 1, or 1 if prime(n) + 1 is a power of 2.

Offset 1, canonical program `A023511.P8838373315280343944`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023511 (n : ℕ) : ℤ :=
  A023511.P8838373315280343944.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023511.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023513.P5210691341000387774

`∑{p}[A008864(1+n), #]`
-/

namespace A023513.P5210691341000387774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A023513.P5210691341000387774

noncomputable section

/-- A023513: a(n) = sum of distinct prime divisors of prime(n) + 1.

Offset 1, canonical program `A023513.P5210691341000387774`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023513 (n : ℕ) : ℤ :=
  (A023513.P5210691341000387774.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023513.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023531.P13036811505051547859

`A010054(n+1)`
-/

namespace A023531.P13036811505051547859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 1)

end

end A023531.P13036811505051547859

noncomputable section

/-- A023531: a(n) = 1 if n is of the form m(m+3)/2, otherwise 0.

Offset 0, canonical program `A023531.P13036811505051547859`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023531 (n : ℕ) : ℤ :=
  A023531.P13036811505051547859.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023531.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023542.P10811798520758156809

`∑[∑[A003622(n+1)]+n]+n+1`
-/

namespace A023542.P10811798520758156809
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) + 1

end

end A023542.P10811798520758156809

noncomputable section

/-- A023542: Convolution of natural numbers with Beatty sequence for tau^2 A001950.

Offset 1, canonical program `A023542.P10811798520758156809`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023542 (n : ℕ) : ℤ :=
  A023542.P10811798520758156809.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023542.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023546.P15832084740815402753

`∑[A028242(∑[A097806(n)])]`
-/

namespace A023546.P15832084740815402753
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023546.P15832084740815402753

noncomputable section

/-- A023546: Convolution of natural numbers >= 2 and A023531.

Offset 1, canonical program `A023546.P15832084740815402753`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023546 (n : ℕ) : ℤ :=
  A023546.P15832084740815402753.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023546.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023562.P8681614604525983552

`∑[∑[A097806(n)]-1]`
-/

namespace A023562.P8681614604525983552
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023562.P8681614604525983552

noncomputable section

/-- A023562: Convolution of A023531 and odd numbers.

Offset 1, canonical program `A023562.P8681614604525983552`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023562 (n : ℕ) : ℤ :=
  A023562.P8681614604525983552.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023562.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023568.P14714875499586096405

`A157928(n)+A039737(n+1)`
-/

namespace A023568.P14714875499586096405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n + A039737 (n + 1)

end

end A023568.P14714875499586096405

noncomputable section

/-- A023568: Number of distinct prime divisors of prime(n)-3.

Offset 1, canonical program `A023568.P14714875499586096405`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023568 (n : ℕ) : ℤ :=
  A023568.P14714875499586096405.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023568.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023569.P13251674062579295552

`A006530(∑[abs(Δ[p?[2*n+1]])])`
-/

namespace A023569.P13251674062579295552
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A023569.P13251674062579295552

noncomputable section

/-- A023569: Greatest prime divisor of prime(n) - 3.

Offset 3, canonical program `A023569.P13251674062579295552`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9591 terms. -/
def A023569 (n : ℕ) : ℤ :=
  A023569.P13251674062579295552.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9591 terms. -/
def A023569.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023571.P18024354631601997627

`A078701(∏{p}[A086801(1+n), #])`
-/

namespace A023571.P18024354631601997627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078701 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A023571.P18024354631601997627

noncomputable section

/-- A023571: Least odd prime divisor of p(n)-3, or 1 if p(n)-3 is a power of 2.

Offset 1, canonical program `A023571.P18024354631601997627`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1230 terms. -/
def A023571 (n : ℕ) : ℤ :=
  A023571.P18024354631601997627.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1230 terms. -/
def A023571.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023573.P15283443448773359350

`∑{p}[2-A006093(n+1), #]`
-/

namespace A023573.P15283443448773359350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A006093 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A023573.P15283443448773359350

noncomputable section

/-- A023573: Sum of distinct prime divisors of prime(n)-3.

Offset 1, canonical program `A023573.P15283443448773359350`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023573 (n : ℕ) : ℤ :=
  (A023573.P15283443448773359350.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023573.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023574.P2983709186287046523

`∑{e}[A086801(1+n), #]`
-/

namespace A023574.P2983709186287046523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A023574.P2983709186287046523

noncomputable section

/-- A023574: Sum of exponents in prime-power factorization of prime(n)-3; a(1) = a(2) = 0.

Offset 1, canonical program `A023574.P2983709186287046523`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023574 (n : ℕ) : ℤ :=
  (A023574.P2983709186287046523.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023574.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023576.P7935691990157790967

`A006530(A113935(n+1))`
-/

namespace A023576.P7935691990157790967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A113935 (n + 1)).toNat

end

end A023576.P7935691990157790967

noncomputable section

/-- A023576: Greatest prime divisor of prime(n)+3.

Offset 1, canonical program `A023576.P7935691990157790967`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023576 (n : ℕ) : ℤ :=
  A023576.P7935691990157790967.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023576.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023578.P6383508699796060734

`A078701(A113935(n+1))`
-/

namespace A023578.P6383508699796060734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078701 (A113935 (n + 1)).toNat

end

end A023578.P6383508699796060734

noncomputable section

/-- A023578: Least odd prime divisor of prime(n)+3, or 1 if prime(n)+3 is a power of 2.

Offset 1, canonical program `A023578.P6383508699796060734`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023578 (n : ℕ) : ℤ :=
  A023578.P6383508699796060734.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023578.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023580.P3856719567750778929

`A008472(A113935(n+1))`
-/

namespace A023580.P3856719567750778929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A113935 (n + 1)).toNat

end

end A023580.P3856719567750778929

noncomputable section

/-- A023580: Sum of distinct prime divisors of prime(n)+3.

Offset 1, canonical program `A023580.P3856719567750778929`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023580 (n : ℕ) : ℤ :=
  A023580.P3856719567750778929.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023580.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023581.P13752346375982736493

`A001222(A113935(n+1))`
-/

namespace A023581.P13752346375982736493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A113935 (n + 1)).toNat

end

end A023581.P13752346375982736493

noncomputable section

/-- A023581: Sum of exponents in prime-power factorization of p(n)+3.

Offset 1, canonical program `A023581.P13752346375982736493`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023581 (n : ℕ) : ℤ :=
  A023581.P13752346375982736493.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023581.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023590.P10993388026348196137

`A006530(A072055(n+1))`
-/

namespace A023590.P10993388026348196137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A072055 (n + 1)).toNat

end

end A023590.P10993388026348196137

noncomputable section

/-- A023590: Greatest prime divisor of 2*prime(n)+1.

Offset 1, canonical program `A023590.P10993388026348196137`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023590 (n : ℕ) : ℤ :=
  A023590.P10993388026348196137.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023590.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023592.P910677965372020091

`A020639(A072055(1+n))`
-/

namespace A023592.P910677965372020091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A072055 (1 + n)).toNat

end

end A023592.P910677965372020091

noncomputable section

/-- A023592: Least odd prime divisor of 2*prime(n)+1.

Offset 1, canonical program `A023592.P910677965372020091`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5133 terms. -/
def A023592 (n : ℕ) : ℤ :=
  A023592.P910677965372020091.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5133 terms. -/
def A023592.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023593.P8732283848075249249

`A067029(A072055(n+1))`
-/

namespace A023593.P8732283848075249249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A072055 (n + 1)).toNat

end

end A023593.P8732283848075249249

noncomputable section

/-- A023593: Exponent of least prime factor of 2*prime(n)+1.

Offset 1, canonical program `A023593.P8732283848075249249`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023593 (n : ℕ) : ℤ :=
  A023593.P8732283848075249249.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023593.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A023595.P12575028106917296871

`A001222(A072055(n+1))`
-/

namespace A023595.P12575028106917296871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A072055 (n + 1)).toNat

end

end A023595.P12575028106917296871

noncomputable section

/-- A023595: a(n) = sum of exponents in prime-power factorization of 2*prime(n)+1.

Offset 1, canonical program `A023595.P12575028106917296871`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023595 (n : ℕ) : ℤ :=
  A023595.P12575028106917296871.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023595.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023612.P3484570344473562160

`A023611(n)+Δ[A014162(n)]`
-/

namespace A023612.P3484570344473562160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023611 n + (f1 (n + 1) - f1 n)

end

end A023612.P3484570344473562160

noncomputable section

/-- A023612: Convolution of Fibonacci numbers and A001950.

Offset 0, canonical program `A023612.P3484570344473562160`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. -/
def A023612 (n : ℕ) : ℤ :=
  A023612.P3484570344473562160.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. -/
def A023612.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023628.P2110802593740284488

`A023608(n+1)-p?[A001057(n)]`
-/

namespace A023628.P2110802593740284488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023608 (n + 1) - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A023628.P2110802593740284488

noncomputable section

/-- A023628: Convolution of (1, p(1), p(2), ...) and (F(2), F(3), F(4), ...).

Offset 1, canonical program `A023628.P2110802593740284488`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. -/
def A023628 (n : ℕ) : ℤ :=
  A023628.P2110802593740284488.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. -/
def A023628.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023653.P8982485491075407413

`∑[Δ[A023611(n)]-A014675(n)]`
-/

namespace A023653.P8982485491075407413
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023611 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A014675 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023653.P8982485491075407413

noncomputable section

/-- A023653: Convolution of (F(2), F(3), F(4), ...) and A000201.

Offset 1, canonical program `A023653.P8982485491075407413`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. -/
def A023653 (n : ℕ) : ℤ :=
  A023653.P8982485491075407413.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. -/
def A023653.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023655.P6384079610618005436

`∑{#}[n, A000045(#+2)*A023533(n+1-#)]`
-/

namespace A023655.P6384079610618005436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000045 (k + 2) * A023533 (n + 1 - k)

end

end A023655.P6384079610618005436

noncomputable section

/-- A023655: Convolution of (F(2), F(3), F(4), ...) and A023533.

Offset 1, canonical program `A023655.P6384079610618005436`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023655 (n : ℕ) : ℤ :=
  A023655.P6384079610618005436.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023655.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A023657.P7268910839977161681

`A023615(n+1)-A000040(n+2)`
-/

namespace A023657.P7268910839977161681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023615 (n + 1) - A000040 (n + 2)

end

end A023657.P7268910839977161681

noncomputable section

/-- A023657: Convolution of (F(2), F(3), F(4), ...) and primes.

Offset 1, canonical program `A023657.P7268910839977161681`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 473 terms. -/
def A023657 (n : ℕ) : ℤ :=
  A023657.P7268910839977161681.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 473 terms. -/
def A023657.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023660.P1251202512230707182

`∑{#}[n, (2*#+1)*A023533(n+1-#)]`
-/

namespace A023660.P1251202512230707182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 * k + 1 : ℤ) * A023533 (n + 1 - k)

end

end A023660.P1251202512230707182

noncomputable section

/-- A023660: Convolution of odd numbers and A023533.

Offset 1, canonical program `A023660.P1251202512230707182`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023660 (n : ℕ) : ℤ :=
  A023660.P1251202512230707182.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023660.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A023665.P11747771566844430041

`∑{#}[n, A000201(#+1)*A023533(n+1-#)]`
-/

namespace A023665.P11747771566844430041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000201 (k + 1) * A023533 (n + 1 - k)

end

end A023665.P11747771566844430041

noncomputable section

/-- A023665: Convolution of A000201 and A023533.

Offset 1, canonical program `A023665.P11747771566844430041`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023665 (n : ℕ) : ℤ :=
  A023665.P11747771566844430041.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023665.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A023668.P16326127041379991942

`∑{#}[n, A001950(#+1)*A023533(n+1-#)]`
-/

namespace A023668.P16326127041379991942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A001950 (k + 1) * A023533 (n + 1 - k)

end

end A023668.P16326127041379991942

noncomputable section

/-- A023668: Convolution of A001950 and A023533.

Offset 1, canonical program `A023668.P16326127041379991942`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023668 (n : ℕ) : ℤ :=
  A023668.P16326127041379991942.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023668.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A023670.P10821021282852008312

`∑{#}[n, A023533(#+1)*A023533(n+1-#)]`
-/

namespace A023670.P10821021282852008312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A023533 (k + 1) * A023533 (n + 1 - k)

end

end A023670.P10821021282852008312

noncomputable section

/-- A023670: Convolution of A023533 with itself.

Offset 1, canonical program `A023670.P10821021282852008312`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023670 (n : ℕ) : ℤ :=
  A023670.P10821021282852008312.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023670.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A023672.P13553816855810075101

`∑{#}[n, A000040(#+1)*A023533(n+1-#)]`
-/

namespace A023672.P13553816855810075101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000040 (k + 1) * A023533 (n + 1 - k)

end

end A023672.P13553816855810075101

noncomputable section

/-- A023672: Convolution of A023533 and primes.

Offset 1, canonical program `A023672.P13553816855810075101`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023672 (n : ℕ) : ℤ :=
  A023672.P13553816855810075101.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023672.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A023718.P1915974529752254209

`eq[1, A139351(n-A292272(n))]`
-/

namespace A023718.P1915974529752254209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 ((n : ℤ) - A292272 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023718.P1915974529752254209

noncomputable section

/-- A023718: Numbers with a single 3 in their base 4 expansion.

Offset 1, canonical program `A023718.P1915974529752254209`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5103 terms. -/
def A023718 (n : ℕ) : ℤ :=
  (A023718.P1915974529752254209.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5103 terms. -/
def A023718.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023719.P8815918029191661790

`eq[2, A139351(n-A292272(n))]`
-/

namespace A023719.P8815918029191661790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 ((n : ℤ) - A292272 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023719.P8815918029191661790

noncomputable section

/-- A023719: Numbers with exactly two 3's in their base 4 expansion.

Offset 1, canonical program `A023719.P8815918029191661790`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5103 terms. -/
def A023719 (n : ℕ) : ℤ :=
  (A023719.P8815918029191661790.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5103 terms. -/
def A023719.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023720.P16655095517904487501

`eq[3, A000120(A292373(n))]`
-/

namespace A023720.P16655095517904487501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A292373 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023720.P16655095517904487501

noncomputable section

/-- A023720: Numbers with exactly 3 3's in base 4 expansion.

Offset 1, canonical program `A023720.P16655095517904487501`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8700 terms. -/
def A023720 (n : ℕ) : ℤ :=
  (A023720.P16655095517904487501.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8700 terms. -/
def A023720.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023726.P14118374530120351635

`eq[1, A268643(A007091(n))]`
-/

namespace A023726.P14118374530120351635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 (A007091 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023726.P14118374530120351635

noncomputable section

/-- A023726: Numbers with a single 1 in their base 5 expansion.

Offset 1, canonical program `A023726.P14118374530120351635`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 257 terms. -/
def A023726 (n : ℕ) : ℤ :=
  (A023726.P14118374530120351635.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 257 terms. -/
def A023726.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023741.P5980700938535329966

`∩[A023692(n+1), A023699(n+1)]`
-/

namespace A023741.P5980700938535329966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023692 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023699 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023741.P5980700938535329966

noncomputable section

/-- A023741: Ternary expansion uses each positive digit just once.

Offset 1, canonical program `A023741.P5980700938535329966`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A023741 (n : ℕ) : ℤ :=
  (A023741.P5980700938535329966.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A023741.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023806.P3856621330274670461

`comp[13*A008480(3*n+4)]`
-/

namespace A023806.P3856621330274670461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A008480 (3 * n + 4)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P3856621330274670461

noncomputable section

/-- A023806: Xenodromes: all digits in base 12 are different.

Offset 1, canonical program `A023806.P3856621330274670461`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. -/
def A023806 (n : ℕ) : ℤ :=
  (A023806.P3856621330274670461.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. -/
def A023806.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023807.P955337341818787670

`lt[A247555(2*n), A087508(A109048(9*n+14))]`
-/

namespace A023807.P955337341818787670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247555 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087508 (A109048 (9 * n + 14)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023807.P955337341818787670

noncomputable section

/-- A023807: Xenodromes: all digits in base 13 are different.

Offset 1, canonical program `A023807.P955337341818787670`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. -/
def A023807 (n : ℕ) : ℤ :=
  (A023807.P955337341818787670.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. -/
def A023807.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023810.P2950296800096099102

`record[A106618(n)%A309002(n+1)]`
-/

namespace A023810.P2950296800096099102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106618 n) (A309002 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023810.P2950296800096099102

noncomputable section

/-- A023810: Xenodromes: all digits in base 16 are different.

Offset 1, canonical program `A023810.P2950296800096099102`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. -/
def A023810 (n : ℕ) : ℤ :=
  A023810.P2950296800096099102.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. -/
def A023810.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023816.P10013856517239639057

`A022559(2*n)-2*A022559(n)`
-/

namespace A023816.P10013856517239639057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (2 * n) - 2 * A022559 n

end

end A023816.P10013856517239639057

noncomputable section

/-- A023816: Sum of exponents in prime-power factorization of C(2n,n).

Offset 0, canonical program `A023816.P10013856517239639057`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023816 (n : ℕ) : ℤ :=
  A023816.P10013856517239639057.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023816.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023818.P1614633070137310882

`A022559(2*(n+2))-(A022559(n+4)+A022559(n))`
-/

namespace A023818.P1614633070137310882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (2 * (n + 2)) - (A022559 (n + 4) + A022559 n)

end

end A023818.P1614633070137310882

noncomputable section

/-- A023818: Sum of exponents in prime-power factorization of C(2n,n-2).

Offset 2, canonical program `A023818.P1614633070137310882`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023818 (n : ℕ) : ℤ :=
  A023818.P1614633070137310882.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023818.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023819.P15358664152866393371

`A022559(3*n)-A022559(2*n)-A022559(n)`
-/

namespace A023819.P15358664152866393371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (3 * n) - A022559 (2 * n) - A022559 n

end

end A023819.P15358664152866393371

noncomputable section

/-- A023819: Sum of exponents in prime-power factorization of C(3n,n).

Offset 0, canonical program `A023819.P15358664152866393371`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023819 (n : ℕ) : ℤ :=
  A023819.P15358664152866393371.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023819.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023826.P15834259250542609692

`A022559(4*n)-A022559(3*n)-A022559(n)`
-/

namespace A023826.P15834259250542609692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (4 * n) - A022559 (3 * n) - A022559 n

end

end A023826.P15834259250542609692

noncomputable section

/-- A023826: Sum of exponents in prime-power factorization of C(4n,n).

Offset 0, canonical program `A023826.P15834259250542609692`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023826 (n : ℕ) : ℤ :=
  A023826.P15834259250542609692.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023826.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023834.P16787518251000114194

`A022559(4*n)-2*A022559(2*n)`
-/

namespace A023834.P16787518251000114194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (4 * n) - 2 * A022559 (2 * n)

end

end A023834.P16787518251000114194

noncomputable section

/-- A023834: Sum of exponents in prime-power factorization of C(4n,2n).

Offset 0, canonical program `A023834.P16787518251000114194`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023834 (n : ℕ) : ℤ :=
  A023834.P16787518251000114194.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023834.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023847.P14275358432901394298

`A022559(5*n)-(A022559(2*n)+A022559(3*n))`
-/

namespace A023847.P14275358432901394298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (5 * n) - (A022559 (2 * n) + A022559 (3 * n))

end

end A023847.P14275358432901394298

noncomputable section

/-- A023847: Sum of exponents in prime-power factorization of binomial(5n, 2n).

Offset 0, canonical program `A023847.P14275358432901394298`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023847 (n : ℕ) : ℤ :=
  A023847.P14275358432901394298.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A023847.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023852.P8552689552939452037

`A022559(6*n)-A022559(5*n)-A022559(n)`
-/

namespace A023852.P8552689552939452037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (6 * n) - A022559 (5 * n) - A022559 n

end

end A023852.P8552689552939452037

noncomputable section

/-- A023852: Sum of exponents in prime-power factorization of binomial(6n, n).

Offset 0, canonical program `A023852.P8552689552939452037`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023852 (n : ℕ) : ℤ :=
  A023852.P8552689552939452037.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023852.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023853.P3578139371174769499

`A022559(6*n)-A022559(4*n)-A022559(2*n)`
-/

namespace A023853.P3578139371174769499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (6 * n) - A022559 (4 * n) - A022559 (2 * n)

end

end A023853.P3578139371174769499

noncomputable section

/-- A023853: Sum of exponents in prime-power factorization of binomial(6n, 2n).

Offset 0, canonical program `A023853.P3578139371174769499`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023853 (n : ℕ) : ℤ :=
  A023853.P3578139371174769499.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023853.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023854.P5029670943387420428

`A022559(6*n)-2*A022559(3*n)`
-/

namespace A023854.P5029670943387420428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (6 * n) - 2 * A022559 (3 * n)

end

end A023854.P5029670943387420428

noncomputable section

/-- A023854: Sum of exponents in prime-power factorization of binomial(6n, 3n).

Offset 0, canonical program `A023854.P5029670943387420428`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023854 (n : ℕ) : ℤ :=
  A023854.P5029670943387420428.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023854.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023860.P8444578760860381817

`∑[A129361(n)]-A014286(A110654(n))`
-/

namespace A023860.P8444578760860381817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129361 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A014286 (A110654 n).toNat

end

end A023860.P8444578760860381817

noncomputable section

/-- A023860: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2), t = A000045 (Fibonacci numbers).

Offset 1, canonical program `A023860.P8444578760860381817`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 476 terms. -/
def A023860 (n : ℕ) : ℤ :=
  A023860.P8444578760860381817.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 476 terms. -/
def A023860.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A023868.P15173891525963247729

`∑{#}[floor((n+2)/2)-1, (#+1)*A023533(n+1-#)]`
-/

namespace A023868.P15173891525963247729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1 : ℤ) * A023533 (n + 1 - k)

end

end A023868.P15173891525963247729

noncomputable section

/-- A023868: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2) and t is A023533.

Offset 1, canonical program `A023868.P15173891525963247729`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023868 (n : ℕ) : ℤ :=
  A023868.P15173891525963247729.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A023868.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A023891.P8679455862173637145

`A023890(n+1)-1`
-/

namespace A023891.P8679455862173637145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023890 (n + 1) - 1

end

end A023891.P8679455862173637145

noncomputable section

/-- A023891: Sum of composite divisors of n.

Offset 1, canonical program `A023891.P8679455862173637145`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023891 (n : ℕ) : ℤ :=
  A023891.P8679455862173637145.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023891.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023978.P11474590108139116730

`A022559(3*n)-3*A022559(n)`
-/

namespace A023978.P11474590108139116730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (3 * n) - 3 * A022559 n

end

end A023978.P11474590108139116730

noncomputable section

/-- A023978: Sum of exponents in prime-power factorization of multinomial coefficient M(3n; n,n,n).

Offset 0, canonical program `A023978.P11474590108139116730`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023978 (n : ℕ) : ℤ :=
  A023978.P11474590108139116730.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023978.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023979.P10012353997069429693

`A022559(4*n)-4*A022559(n)`
-/

namespace A023979.P10012353997069429693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (4 * n) - 4 * A022559 n

end

end A023979.P10012353997069429693

noncomputable section

/-- A023979: Sum of exponents in prime-power factorization of multinomial coefficient M(4n; n,n,n,n).

Offset 0, canonical program `A023979.P10012353997069429693`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023979 (n : ℕ) : ℤ :=
  A023979.P10012353997069429693.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023979.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023980.P13035758360106054050

`A022559(4*n)-A022559(2*n)-2*A022559(n)`
-/

namespace A023980.P13035758360106054050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (4 * n) - A022559 (2 * n) - 2 * A022559 n

end

end A023980.P13035758360106054050

noncomputable section

/-- A023980: Sum of exponents in prime-power factorization of multinomial coefficient M(4n;2n,n,n).

Offset 0, canonical program `A023980.P13035758360106054050`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023980 (n : ℕ) : ℤ :=
  A023980.P13035758360106054050.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023980.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023981.P8513506632808306074

`A022559(5*n)-5*A022559(n)`
-/

namespace A023981.P8513506632808306074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (5 * n) - 5 * A022559 n

end

end A023981.P8513506632808306074

noncomputable section

/-- A023981: Sum of exponents in prime-power factorization of multinomial coefficient M(5n; n,n,n,n,n).

Offset 0, canonical program `A023981.P8513506632808306074`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023981 (n : ℕ) : ℤ :=
  A023981.P8513506632808306074.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023981.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023982.P10936420451098235543

`A022559(5*n)-A022559(3*n)-2*A022559(n)`
-/

namespace A023982.P10936420451098235543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (5 * n) - A022559 (3 * n) - 2 * A022559 n

end

end A023982.P10936420451098235543

noncomputable section

/-- A023982: Sum of exponents in prime-power factorization of multinomial coefficient M(5n;3n,n,n).

Offset 0, canonical program `A023982.P10936420451098235543`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023982 (n : ℕ) : ℤ :=
  A023982.P10936420451098235543.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023982.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023983.P6771169843760342550

`A022559(5*n)-2*A022559(2*n)-A022559(n)`
-/

namespace A023983.P6771169843760342550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (5 * n) - 2 * A022559 (2 * n) - A022559 n

end

end A023983.P6771169843760342550

noncomputable section

/-- A023983: Sum of exponents in prime-power factorization of multinomial coefficient M(5n;2n,2n,n).

Offset 0, canonical program `A023983.P6771169843760342550`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023983 (n : ℕ) : ℤ :=
  A023983.P6771169843760342550.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023983.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023984.P15441145881468557615

`A022559(6*n)-6*A022559(n)`
-/

namespace A023984.P15441145881468557615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (6 * n) - 6 * A022559 n

end

end A023984.P15441145881468557615

noncomputable section

/-- A023984: Sum of exponents in prime-power factorization of multinomial coefficient M(6n; n,n,n,n,n,n).

Offset 0, canonical program `A023984.P15441145881468557615`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023984 (n : ℕ) : ℤ :=
  A023984.P15441145881468557615.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023984.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023985.P1168665927109515625

`A022559(6*n)-3*A022559(2*n)`
-/

namespace A023985.P1168665927109515625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (6 * n) - 3 * A022559 (2 * n)

end

end A023985.P1168665927109515625

noncomputable section

/-- A023985: Sum of exponents in prime-power factorization of multinomial coefficient M(6n,2n,2n,2n).

Offset 0, canonical program `A023985.P1168665927109515625`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023985 (n : ℕ) : ℤ :=
  A023985.P1168665927109515625.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023985.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023992.P14069554627008389637

`A022559(4*(n+2))-A022559(2*(n+2))-A022559(n+4)-A022559(n)`
-/

namespace A023992.P14069554627008389637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (4 * (n + 2)) - A022559 (2 * (n + 2)) - A022559 (n + 4) - A022559 n

end

end A023992.P14069554627008389637

noncomputable section

/-- A023992: Sum of exponents of primes in multinomial coefficient M(4n; n+2,2n,n-2).

Offset 2, canonical program `A023992.P14069554627008389637`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023992 (n : ℕ) : ℤ :=
  A023992.P14069554627008389637.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023992.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A023993.P237544004253746633

`A022559(3*(n+1))-A022559(n+3)-2*A022559(n)`
-/

namespace A023993.P237544004253746633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (3 * (n + 1)) - A022559 (n + 3) - 2 * A022559 n

end

end A023993.P237544004253746633

noncomputable section

/-- A023993: Sum of exponents of primes in multinomial coefficient M(3n; n+2,n-1,n-1).

Offset 1, canonical program `A023993.P237544004253746633`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023993 (n : ℕ) : ℤ :=
  A023993.P237544004253746633.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A023993.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024203.P5902371013324500065

`floor(A024198(n+1)/(n+4)²)`
-/

namespace A024203.P5902371013324500065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A024198 (n + 1) : ℚ) / ((n + 4) ^ 2 : ℚ)⌋

end

end A024203.P5902371013324500065

noncomputable section

/-- A024203: [ (4th elementary symmetric function of S(n))/(first elementary symmetric function of S(n)) ], where S(n) = {first n+3 odd positive integers}.

Offset 1, canonical program `A024203.P5902371013324500065`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024203 (n : ℕ) : ℤ :=
  A024203.P5902371013324500065.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024203.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024205.P3824833347384216472

`floor(A024198(n+1)/A024196(n+3))`
-/

namespace A024205.P3824833347384216472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A024198 (n + 1) : ℚ) / (A024196 (n + 3) : ℚ)⌋

end

end A024205.P3824833347384216472

noncomputable section

/-- A024205: [ (4th elementary symmetric function of S(n))/(2nd elementary symmetric function of S(n)) ], where S(n) = {first n+3 odd positive integers}.

Offset 1, canonical program `A024205.P3824833347384216472`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024205 (n : ℕ) : ℤ :=
  A024205.P3824833347384216472.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024205.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024221.P8985371235332592130

`floor(A024214(n+1)/A000326(n+4))`
-/

namespace A024221.P8985371235332592130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A024214 (n + 1) : ℚ) / (A000326 (n + 4) : ℚ)⌋

end

end A024221.P8985371235332592130

noncomputable section

/-- A024221: [ (4th elementary symmetric function of S(n))/(first elementary symmetric function of S(n)) ], where S(n) = {first n+3 positive integers congruent to 1 mod 3}.

Offset 1, canonical program `A024221.P8985371235332592130`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024214, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024221 (n : ℕ) : ℤ :=
  A024221.P8985371235332592130.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024214, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024221.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024223.P3771646496982917147

`floor(A024214(n+1)/A024212(n+3))`
-/

namespace A024223.P3771646496982917147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A024214 (n + 1) : ℚ) / (A024212 (n + 3) : ℚ)⌋

end

end A024223.P3771646496982917147

noncomputable section

/-- A024223: [ (4th elementary symmetric function of S(n))/(2nd elementary symmetric function of S(n)) ], where S(n) = {first n+3 positive integers congruent to 1 mod 3}.

Offset 1, canonical program `A024223.P3771646496982917147`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024214, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024223 (n : ℕ) : ℤ :=
  A024223.P3771646496982917147.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A024214, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024223.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024361.P2504190704601925330

`floor(abs(A317528(n+1))/2)`
-/

namespace A024361.P2504190704601925330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(|A317528 (n + 1)| : ℚ) / 2⌋

end

end A024361.P2504190704601925330

noncomputable section

/-- A024361: Number of primitive Pythagorean triangles with leg n.

Offset 1, canonical program `A024361.P2504190704601925330`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024361 (n : ℕ) : ℤ :=
  A024361.P2504190704601925330.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024361.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024375.P8968274172437245695

`∑{#}[floor((n+2)/2)-1, A023532(#+1)*A023533(n+1-#)]`
-/

namespace A024375.P8968274172437245695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A023532 (k + 1) * A023533 (n + 1 - k)

end

end A024375.P8968274172437245695

noncomputable section

/-- A024375: a(n) = s(1)*t(n) + s(2)*t(n-1) + ... + s(k)*t(n+1-k), where k = floor((n+1)/2), s = A023532, t = A023533.

Offset 1, canonical program `A024375.P8968274172437245695`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A024375 (n : ℕ) : ℤ :=
  A024375.P8968274172437245695.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. -/
def A024375.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024451.P12203805704166071334

`a(n-1)*A000040(n)+A002110(n-1)` with `a(0)=0`
-/

namespace A024451.P12203805704166071334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) * A000040 n + A002110 (n - 1)

end

end A024451.P12203805704166071334

noncomputable section

/-- A024451: a(n) is the numerator of Sum_{i = 1..n} 1/prime(i).

Offset 0, canonical program `A024451.P12203805704166071334`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024451 (n : ℕ) : ℤ :=
  A024451.P12203805704166071334.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024451.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024459.P3562080791943648036

`2*A025078(n+1)-A024458(n+1)`
-/

namespace A024459.P3562080791943648036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025078 (n + 1) - A024458 (n + 1)

end

end A024459.P3562080791943648036

noncomputable section

/-- A024459: a(n) = s(1)*t(n) + s(2)*t(n-1) + ... + s(k)*t(n+1-k), where k = [ (n+1)/2 ], s = (Fibonacci numbers), t = (Lucas numbers).

Offset 1, canonical program `A024459.P3562080791943648036`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 467 terms. -/
def A024459 (n : ℕ) : ℤ :=
  A024459.P3562080791943648036.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 467 terms. -/
def A024459.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024469.P6946807686841820033

`∪[A027980(n), A061171(n)]`
-/

namespace A024469.P6946807686841820033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027980 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061171 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A024469.P6946807686841820033

noncomputable section

/-- A024469: a(n) = s(1)s(n) + s(2)s(n-1) + ... + s(k)s(n+1-k), where k = [ (n+1)/2 ], s = (Lucas numbers).

Offset 1, canonical program `A024469.P6946807686841820033`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 465 terms. -/
def A024469 (n : ℕ) : ℤ :=
  (A024469.P6946807686841820033.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 465 terms. -/
def A024469.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024476.P7891551801599751011

`∑{#}[floor((n+2)/2)-1, A000032(#+1)*A023533(n+1-#)]`
-/

namespace A024476.P7891551801599751011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A000032 (k + 1) * A023533 (n + 1 - k)

end

end A024476.P7891551801599751011

noncomputable section

/-- A024476: a(n) = s(1)*t(n) + s(2)*t(n-1) + ... + s(k)*t(n+1-k), where k = floor((n+1)/2), s = (Lucas numbers), t = A023533.

Offset 1, canonical program `A024476.P7891551801599751011`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024476 (n : ℕ) : ℤ :=
  A024476.P7891551801599751011.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024476.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024486.P14309275763816620096

`A006480(n)/(2*n+1)`
-/

namespace A024486.P14309275763816620096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006480 n : ℚ) / (2 * n + 1 : ℚ)

end

end A024486.P14309275763816620096

noncomputable section

/-- A024486: a(n) = (1/(2n+1))*Multinomial(3n; n,n,n).

Offset 0, canonical program `A024486.P14309275763816620096`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024486 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A024486.P14309275763816620096.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024486.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024487.P10819537129561088428

`A006480(n+1)/(4*(n+1)+2)`
-/

namespace A024487.P10819537129561088428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006480 (n + 1) : ℚ) / (4 * (n + 1) + 2 : ℚ)

end

end A024487.P10819537129561088428

noncomputable section

/-- A024487: a(n) = (1/(4n+2))*M(3n; n,n,n).

Offset 1, canonical program `A024487.P10819537129561088428`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024487 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A024487.P10819537129561088428.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024487.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024488.P3098859233003656087

`A006480(n+1)/(3*(n+1)-1)`
-/

namespace A024488.P3098859233003656087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006480 (n + 1) : ℚ) / ((3 * (n + 1) : ℤ) - 1 : ℚ)

end

end A024488.P3098859233003656087

noncomputable section

/-- A024488: a(n) = (1/(3n-1))*M(3n; n,n,n), where M(...) is a multinomial coefficient.

Offset 1, canonical program `A024488.P3098859233003656087`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024488 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A024488.P3098859233003656087.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024488.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024528.P11729440654111446191

`A000040(n)*a(n-1)+A002110(n-1)` with `a(0)=1`
-/

namespace A024528.P11729440654111446191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 n * a (n - 1) + A002110 (n - 1)

end

end A024528.P11729440654111446191

noncomputable section

/-- A024528: a(n) = n-th elementary symmetric function of {1, prime(1), prime(2), ..., prime(n)}.

Offset 0, canonical program `A024528.P11729440654111446191`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024528 (n : ℕ) : ℤ :=
  A024528.P11729440654111446191.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024528.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024540.P7446613021566148018

`∑[A024539(1+n)]`
-/

namespace A024540.P7446613021566148018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024539 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A024540.P7446613021566148018

noncomputable section

/-- A024540: a(n) = Sum_{k=1..n} floor( 1/{k*sqrt(2)} ), where {x} := x - floor(x).

Offset 1, canonical program `A024540.P7446613021566148018`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024540 (n : ℕ) : ℤ :=
  A024540.P7446613021566148018.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024540.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024549.P8846934129898170331

`∑[A024548(1+n)]`
-/

namespace A024549.P8846934129898170331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024548 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A024549.P8846934129898170331

noncomputable section

/-- A024549: Sum of [ 1/{k*sqrt(3)} ], k = 1,2,...,n, where {x} := x - [ x ].

Offset 1, canonical program `A024549.P8846934129898170331`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024549 (n : ℕ) : ℤ :=
  A024549.P8846934129898170331.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024549.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024552.P6712482124133438401

`floor(A024568(2*(1+n))/2)`
-/

namespace A024552.P6712482124133438401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A024568 (2 * (1 + n)) : ℚ) / 2⌋

end

end A024552.P6712482124133438401

noncomputable section

/-- A024552: a(n) = [ n/{n*sqrt(5)} ], where {x} := x - [ x ].

Offset 1, canonical program `A024552.P6712482124133438401`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A024552 (n : ℕ) : ℤ :=
  A024552.P6712482124133438401.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A024552.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024569.P1182552740229390554

`floor(A024568(n+1)/(n+1))`
-/

namespace A024569.P1182552740229390554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A024568 (n + 1) : ℚ) / (n + 1 : ℚ)⌋

end

end A024569.P1182552740229390554

noncomputable section

/-- A024569: [ 1/{n*r} ], where r = (1 + sqrt(5))/2 and {x} := x - [ x ].

Offset 1, canonical program `A024569.P1182552740229390554`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024569 (n : ℕ) : ℤ :=
  A024569.P1182552740229390554.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024569.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024615.P11486751984374187627

`eq[0, A024614(1+n)%2]+1`
-/

namespace A024615.P11486751984374187627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024614 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A024615.P11486751984374187627

noncomputable section

/-- A024615: Positions of even numbers in A024614.

Offset 1, canonical program `A024615.P11486751984374187627`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2683 terms. -/
def A024615 (n : ℕ) : ℤ :=
  (A024615.P11486751984374187627.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2683 terms. -/
def A024615.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024616.P14388881286082067580

`eq[1, A024614(1+n)%2]+1`
-/

namespace A024616.P14388881286082067580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024614 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A024616.P14388881286082067580

noncomputable section

/-- A024616: Positions of odd numbers in A024614.

Offset 1, canonical program `A024616.P14388881286082067580`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7317 terms. -/
def A024616 (n : ℕ) : ℤ :=
  (A024616.P14388881286082067580.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7317 terms. -/
def A024616.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024618.P5749676377506554357

`eq[1, A001222(A024614(1+n))]+1`
-/

namespace A024618.P5749676377506554357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A024614 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A024618.P5749676377506554357

noncomputable section

/-- A024618: Positions of primes in A024614.

Offset 1, canonical program `A024618.P5749676377506554357`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2481 terms. -/
def A024618 (n : ℕ) : ℤ :=
  (A024618.P5749676377506554357.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2481 terms. -/
def A024618.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024622.P7610113690782019861

`A025528(2^n)+1`
-/

namespace A024622.P7610113690782019861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (2 ^ n) + 1

end

end A024622.P7610113690782019861

noncomputable section

/-- A024622: Position of 2^n among the powers of primes (A000961).

Offset 0, canonical program `A024622.P7610113690782019861`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024622 (n : ℕ) : ℤ :=
  A024622.P7610113690782019861.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024622.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024628.P14360975281112832861

`A061346(eq[2, A061346(n+2)-A061346(n+1)]+1)`
-/

namespace A024628.P14360975281112832861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061346 (n + 2) - A061346 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061346 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A024628.P14360975281112832861

noncomputable section

/-- A024628: Odd numbers k such that neither k nor k + 2 is a power of a prime.

Offset 1, canonical program `A024628.P14360975281112832861`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7553 terms. -/
def A024628 (n : ℕ) : ℤ :=
  A024628.P14360975281112832861.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7553 terms. -/
def A024628.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024630.P17423776978083074999

`2*A007088(floor(n/2))+n%2`
-/

namespace A024630.P17423776978083074999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007088 ⌊(n : ℚ) / 2⌋.toNat + ((n % 2 : ℕ) : ℤ)

end

end A024630.P17423776978083074999

noncomputable section

/-- A024630: n written in fractional base 4/2.

Offset 0, canonical program `A024630.P17423776978083074999`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024630 (n : ℕ) : ℤ :=
  A024630.P17423776978083074999.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024630.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024675.P1773648843625354992

`A001043(n+2)/2`
-/

namespace A024675.P1773648843625354992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001043 (n + 2) : ℚ) / 2

end

end A024675.P1773648843625354992

noncomputable section

/-- A024675: Average of two consecutive odd primes.

Offset 1, canonical program `A024675.P1773648843625354992`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024675 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A024675.P1773648843625354992.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024675.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024687.P11388823209778334331

`∑{#}[floor((n+2)/2)-1, A000201(#+1)*A023533(n+1-#)]`
-/

namespace A024687.P11388823209778334331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A000201 (k + 1) * A023533 (n + 1 - k)

end

end A024687.P11388823209778334331

noncomputable section

/-- A024687: a(n) = s(1)*t(n) + s(2)*t(n-1) + ... + s(k)*t(n+1-k), where k = floor((n+1)/2), s = A000201 (lower Wythoff sequence), t = A023533.

Offset 1, canonical program `A024687.P11388823209778334331`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024687 (n : ℕ) : ℤ :=
  A024687.P11388823209778334331.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024687.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024692.P6612811208840403360

`∑{#}[floor((n+2)/2)-1, A023533(#+1)*A023533(n+1-#)]`
-/

namespace A024692.P6612811208840403360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A023533 (k + 1) * A023533 (n + 1 - k)

end

end A024692.P6612811208840403360

noncomputable section

/-- A024692: a(n) = s(1)s(n) + s(2)s(n-1) + ... + s(k)s(n+1-k), where k = floor((n+1)/2), s = A023533.

Offset 1, canonical program `A024692.P6612811208840403360`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024692 (n : ℕ) : ℤ :=
  A024692.P6612811208840403360.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024692.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024693.P15760696109278092012

`∑{#}[floor((n+1)/2)-1, A023533(#+1)*A014306(n+1-#)]`
-/

namespace A024693.P15760696109278092012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A023533 (k + 1) * A014306 (n + 1 - k)

end

end A024693.P15760696109278092012

noncomputable section

/-- A024693: a(n) = s(1)*t(n) + s(2)*t(n-1) + ... + s(k)*t(n+1-k), where k = floor((n+1)/2), s = A023533, t = A014306.

Offset 1, canonical program `A024693.P15760696109278092012`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014306, A023533, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A024693 (n : ℕ) : ℤ :=
  A024693.P15760696109278092012.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014306, A023533, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A024693.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024700.P4547345291719890790

`(A001248(n+3)-1)/3`
-/

namespace A024700.P4547345291719890790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001248 (n + 3) - 1 : ℚ) / 3

end

end A024700.P4547345291719890790

noncomputable section

/-- A024700: a(n) = (prime(n+2)^2 - 1)/3.

Offset 1, canonical program `A024700.P4547345291719890790`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024700 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A024700.P4547345291719890790.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024700.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024702.P4190128006520251285

`(A001248(n+3)-1)/24`
-/

namespace A024702.P4190128006520251285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001248 (n + 3) - 1 : ℚ) / 24

end

end A024702.P4190128006520251285

noncomputable section

/-- A024702: a(n) = (prime(n)^2 - 1)/24.

Offset 3, canonical program `A024702.P4190128006520251285`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024702 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A024702.P4190128006520251285.a (n - 3))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024702.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024703.P14754064723573950428

`A239669(n+3)-4`
-/

namespace A024703.P14754064723573950428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239669 (n + 3) - 4

end

end A024703.P14754064723573950428

noncomputable section

/-- A024703: Prime divisors, including repetitions, of n-th term of A024702.

Offset 3, canonical program `A024703.P14754064723573950428`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. -/
def A024703 (n : ℕ) : ℤ :=
  A024703.P14754064723573950428.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. -/
def A024703.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024819.P3600700701335777342

`∑{#}[2, C(A122797(2*(n+1)), #)]`
-/

namespace A024819.P3600700701335777342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (A122797 (2 * (n + 1))).toNat k

end

end A024819.P3600700701335777342

noncomputable section

/-- A024819: a(n) = least m such that if r and s in {1/1, 1/3, 1/5,..., 1/(2n-1)} satisfy r < s, then r < k/m < s for some integer k.

Offset 2, canonical program `A024819.P3600700701335777342`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 901 terms. -/
def A024819 (n : ℕ) : ℤ :=
  (A024819.P3600700701335777342.a (n - 2) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 901 terms. -/
def A024819.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024825.P3901423815680093123

`2*A024820(2+n)-1`
-/

namespace A024825.P3901423815680093123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A024820 (2 + n) - 1

end

end A024825.P3901423815680093123

noncomputable section

/-- A024825: a(n) = least m such that if r and s in {1/4, 1/8, 1/12,..., 1/4n} satisfy r < s, then r < k/m < s for some integer k.

Offset 2, canonical program `A024825.P3901423815680093123`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 727 terms. -/
def A024825 (n : ℕ) : ℤ :=
  A024825.P3901423815680093123.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 727 terms. -/
def A024825.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024895.P8770717407085360078

`A111223(1+n)+1`
-/

namespace A024895.P8770717407085360078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111223 (1 + n) + 1

end

end A024895.P8770717407085360078

noncomputable section

/-- A024895: Numbers k such that 5*k - 3 is prime.

Offset 1, canonical program `A024895.P8770717407085360078`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024895 (n : ℕ) : ℤ :=
  A024895.P8770717407085360078.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024895.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024897.P12840462309774775136

`A111230(1+n)+2`
-/

namespace A024897.P12840462309774775136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111230 (1 + n) + 2

end

end A024897.P12840462309774775136

noncomputable section

/-- A024897: Numbers k such that 5*k + 4 is prime.

Offset 1, canonical program `A024897.P12840462309774775136`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024897 (n : ℕ) : ℤ :=
  A024897.P12840462309774775136.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024897.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024900.P16158529172735019555

`floor(A045473(1+n)/7)`
-/

namespace A024900.P16158529172735019555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A045473 (1 + n) : ℚ) / 7⌋

end

end A024900.P16158529172735019555

noncomputable section

/-- A024900: Numbers k such that 7*k + 6 is prime.

Offset 1, canonical program `A024900.P16158529172735019555`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024900 (n : ℕ) : ℤ :=
  A024900.P16158529172735019555.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024900.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024912.P17686755528931629700

`(A081759(n+1)+1)/2`
-/

namespace A024912.P17686755528931629700
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081759 (n + 1) + 1 : ℚ) / 2

end

end A024912.P17686755528931629700

noncomputable section

/-- A024912: Numbers k such that 10*k + 1 is prime.

Offset 1, canonical program `A024912.P17686755528931629700`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A081759, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024912 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A024912.P17686755528931629700.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A081759, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A024912.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A024926.P13186295668396310759

`∑[A038605(1+n)]`
-/

namespace A024926.P13186295668396310759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038605 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A024926.P13186295668396310759

noncomputable section

/-- A024926: a(n) = Sum_{k=1..n} floor(prime(k)/k).

Offset 1, canonical program `A024926.P13186295668396310759`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024926 (n : ℕ) : ℤ :=
  A024926.P13186295668396310759.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A024926.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A024930.P12887729101472218413

`A093005(n+1)-A078471(n+1)`
-/

namespace A024930.P12887729101472218413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093005 (n + 1) - A078471 (n + 1)

end

end A024930.P12887729101472218413

noncomputable section

/-- A024930: a(n) = sum of remainders of n mod 1,3,5,...,2k-1, where k = [ (n+1)/2 ].

Offset 1, canonical program `A024930.P12887729101472218413`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024930 (n : ℕ) : ℤ :=
  A024930.P12887729101472218413.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024930.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024934.P986363156688133824

`a(n-1)+A000720(n-1)-A105221(n)` with `a(0)=0, a(1)=0`
-/

namespace A024934.P986363156688133824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 1) + A000720 (n - 1) - A105221 n

end

end A024934.P986363156688133824

noncomputable section

/-- A024934: Sum of remainders n mod p, over all primes p < n.

Offset 0, canonical program `A024934.P986363156688133824`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024934 (n : ℕ) : ℤ :=
  A024934.P986363156688133824.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A024934.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A024998.P14380382889770153470

`Δ[A005773(n)-A005043(n)]`
-/

namespace A024998.P14380382889770153470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005773 n - A005043 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A024998.P14380382889770153470

noncomputable section

/-- A024998: a(n) = number of (s(0), s(1), ..., s(n)) such that every s(i) is an integer, s(0) = 0, |s(i) - s(i-1)| = 1 for i = 1,2; |s(i) - s(i-1)| <= 1 for i >= 3, s(n) = 1. Also a(n) = T(n,n-1), where T is the array defined in A024996.

Offset 1, canonical program `A024998.P14380382889770153470`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A024998 (n : ℕ) : ℤ :=
  A024998.P14380382889770153470.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A024998.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025045.P14600346781029126425

`record[A171435(2*n-a(n-1))]` with `a(0)=0`
-/

namespace A025045.P14600346781029126425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A171435 ((2 * n : ℤ) - f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025045.P14600346781029126425

noncomputable section

/-- A025045: a(n) not of form prime +- a(k), k < n.

Offset 1, canonical program `A025045.P14600346781029126425`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A025045 (n : ℕ) : ℤ :=
  A025045.P14600346781029126425.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A025045.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025082.P11802128794640137597

`A024591(n+1)+A006498(n)`
-/

namespace A025082.P11802128794640137597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024591 (n + 1) + A006498 n

end

end A025082.P11802128794640137597

noncomputable section

/-- A025082: a(n) = s(1)t(n) + s(2)t(n-1) + ... + s(k)t(n-k+1), where k = [ n/2 ], s = (Fibonacci numbers), t = (F(2), F(3), F(4), ...).

Offset 1, canonical program `A025082.P11802128794640137597`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 467 terms. -/
def A025082 (n : ℕ) : ℤ :=
  A025082.P11802128794640137597.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 467 terms. -/
def A025082.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025086.P16903440233397299530

`∑{#}[floor((n+2)/2)-1, A000045(#+1)*A023533(n+2-#)]`
-/

namespace A025086.P16903440233397299530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A000045 (k + 1) * A023533 (n + 2 - k)

end

end A025086.P16903440233397299530

noncomputable section

/-- A025086: a(n) = s(1)*t(n) + s(2)*t(n-1) + ... + s(k)*t(n-k+1), where k = floor(n/2), s = A000045, t = A023533.

Offset 2, canonical program `A025086.P16903440233397299530`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 960 terms. -/
def A025086 (n : ℕ) : ℤ :=
  A025086.P16903440233397299530.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 960 terms. -/
def A025086.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025105.P5336838899730898867

`round(ϕ*A024591(n+1))`
-/

namespace A025105.P5336838899730898867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (A024591 (n + 1) : ℝ))

end

end A025105.P5336838899730898867

noncomputable section

/-- A025105: a(n) = s(1)s(n) + s(2)s(n-1) + ... + s(k)s(n-k+1), where k = [ n/2 ], s = (F(2), F(3), F(4), ...).

Offset 1, canonical program `A025105.P5336838899730898867`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 466 terms. -/
def A025105 (n : ℕ) : ℤ :=
  A025105.P5336838899730898867.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 466 terms. -/
def A025105.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025180.P7299662419470437156

`record[A005773(n)-A005043(n+1)]`
-/

namespace A025180.P7299662419470437156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005773 n - A005043 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025180.P7299662419470437156

noncomputable section

/-- A025180: a(n) = number of (s(0), s(1), ..., s(n)) such that s(i) is an integer, s(0) = 0, |s(1)| = 1, |s(i) - s(i-1)| <= 1 for i >= 2, s(n) = 2. Also a(n) = T(n,n-2), where T is the array defined in A025177.

Offset 2, canonical program `A025180.P7299662419470437156`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. -/
def A025180 (n : ℕ) : ℤ :=
  A025180.P7299662419470437156.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. -/
def A025180.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025191.P11209338438160243111

`A002426(n)+2*A003462(n)+1-A025578(n+1)`
-/

namespace A025191.P11209338438160243111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002426 n + 2 * A003462 n + 1 - A025578 (n + 1)

end

end A025191.P11209338438160243111

noncomputable section

/-- A025191: a(n) = Sum_{k=0..n} T(n,k), where T is the array defined in A025177.

Offset 0, canonical program `A025191.P11209338438160243111`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A025191 (n : ℕ) : ℤ :=
  A025191.P11209338438160243111.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A025191.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025230.P8130540588628655003

`A104498(1+n)+2*A104497(n)`
-/

namespace A025230.P8130540588628655003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104498 (1 + n) + 2 * A104497 n

end

end A025230.P8130540588628655003

noncomputable section

/-- A025230: a(n) = a(1)*a(n-1) + a(2)*a(n-2) + ...+ a(n-1)*a(1) for n >= 3, with initial terms 3,1.

Offset 1, canonical program `A025230.P8130540588628655003`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A025230 (n : ℕ) : ℤ :=
  A025230.P8130540588628655003.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A025230.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025231.P3025805724805601143

`A047891(n+1)+A000007(n)`
-/

namespace A025231.P3025805724805601143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047891 (n + 1) + A000007 n

end

end A025231.P3025805724805601143

noncomputable section

/-- A025231: a(n) = a(1)*a(n-1) + a(2)*a(n-2) + ...+ a(n-1)*a(1) for n >= 3, with initial terms 2,3.

Offset 1, canonical program `A025231.P3025805724805601143`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A025231 (n : ℕ) : ℤ :=
  A025231.P3025805724805601143.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A025231.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025237.P15797820771418730532

`A025235(n)/A374487(n)*A374488(n)`
-/

namespace A025237.P15797820771418730532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025235 n : ℚ) / (A374487 n : ℚ) * (A374488 n : ℚ)

end

end A025237.P15797820771418730532

noncomputable section

/-- A025237: Expansion of (1 -x -sqrt(1-2*x-11*x^2))/(6*x^2).

Offset 0, canonical program `A025237.P15797820771418730532`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. -/
def A025237 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A025237.P15797820771418730532.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. -/
def A025237.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025238.P1280932143530357673

`A002212(n)+A000038(n)`
-/

namespace A025238.P1280932143530357673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n + A000038 n

end

end A025238.P1280932143530357673

noncomputable section

/-- A025238: a(n) = a(1)*a(n-1) + a(2)*a(n-2) + ...+ a(n-2)*a(2) for n >= 3.

Offset 1, canonical program `A025238.P1280932143530357673`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 149 terms. -/
def A025238 (n : ℕ) : ℤ :=
  A025238.P1280932143530357673.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 149 terms. -/
def A025238.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025240.P15418065983883315172

`A000007(n)+2*A001003(n)`
-/

namespace A025240.P15418065983883315172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A001003 n

end

end A025240.P15418065983883315172

noncomputable section

/-- A025240: a(n) = a(1)*a(n-1) + a(2)*a(n-2) + ...+ a(n-2)*a(2) for n >= 3.

Offset 1, canonical program `A025240.P15418065983883315172`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. -/
def A025240 (n : ℕ) : ℤ :=
  A025240.P15418065983883315172.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. -/
def A025240.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025246.P6960212370066679788

`A005171(∑[n+1])*A023431(abs(2-n))`
-/

namespace A025246.P6960212370066679788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (∑ j ∈ Finset.range (n + 1), f1 j) * A023431 |2 - (n : ℤ)|.toNat

end

end A025246.P6960212370066679788

noncomputable section

/-- A025246: a(n) = a(1)*a(n-1) + a(2)*a(n-2) + ... + a(n-3)*a(3) for n >= 4, with initial terms 1, 0, 1, 1.

Offset 1, canonical program `A025246.P6960212370066679788`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. -/
def A025246 (n : ℕ) : ℤ :=
  A025246.P6960212370066679788.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. -/
def A025246.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025262.P5460591092272534395

`A157002(abs(1-n))+A157002(n)`
-/

namespace A025262.P5460591092272534395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157002 |1 - (n : ℤ)|.toNat + A157002 n

end

end A025262.P5460591092272534395

noncomputable section

/-- A025262: a(n) = a(1)*a(n-1) + a(2)*a(n-2) + ... + a(n-1)*a(1) for n >= 4.

Offset 1, canonical program `A025262.P5460591092272534395`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 183 terms. -/
def A025262 (n : ℕ) : ℤ :=
  A025262.P5460591092272534395.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 183 terms. -/
def A025262.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025284.P10813617386620864876

`eq[1, A025426(n)]`
-/

namespace A025284.P10813617386620864876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A025284.P10813617386620864876

noncomputable section

/-- A025284: Numbers that are the sum of 2 nonzero squares in exactly 1 way.

Offset 1, canonical program `A025284.P10813617386620864876`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3158 terms. -/
def A025284 (n : ℕ) : ℤ :=
  (A025284.P10813617386620864876.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3158 terms. -/
def A025284.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025285.P14729611154484509400

`eq[2, A025426(n)]`
-/

namespace A025285.P14729611154484509400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A025285.P14729611154484509400

noncomputable section

/-- A025285: Numbers that are the sum of 2 nonzero squares in exactly 2 ways.

Offset 1, canonical program `A025285.P14729611154484509400`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1616 terms. -/
def A025285 (n : ℕ) : ℤ :=
  (A025285.P14729611154484509400.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1616 terms. -/
def A025285.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025286.P4051280711645838846

`eq[3, A025426(n)]`
-/

namespace A025286.P4051280711645838846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A025286.P4051280711645838846

noncomputable section

/-- A025286: Numbers that are the sum of 2 nonzero squares in exactly 3 ways.

Offset 1, canonical program `A025286.P4051280711645838846`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. -/
def A025286 (n : ℕ) : ℤ :=
  (A025286.P4051280711645838846.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. -/
def A025286.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025532.P16291911250862818187

`A025528(n+1)-A001222(n+1)`
-/

namespace A025532.P16291911250862818187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (n + 1) - A001222 (n + 1)

end

end A025532.P16291911250862818187

noncomputable section

/-- A025532: a(n) is the sum of exponents in the prime factorization of lcm{C(n,0), C(n,1), ..., C(n,n)}.

Offset 0, canonical program `A025532.P16291911250862818187`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A025532 (n : ℕ) : ℤ :=
  A025532.P16291911250862818187.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A025532.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A025535.P13577828374207711061

`A001700(n)*A180000(2*n+1)`
-/

namespace A025535.P13577828374207711061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n * A180000 (2 * n + 1)

end

end A025535.P13577828374207711061

noncomputable section

/-- A025535: a(n) = (1/C(2n,0) - 1/C(2n,1) + ... + d/C(2n,2n))*L, where d = (-1)^2n, L = LCM{C(2n,0), C(2n,1),..., C(2n,2n)}.

Offset 0, canonical program `A025535.P13577828374207711061`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A025535 (n : ℕ) : ℤ :=
  A025535.P13577828374207711061.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. -/
def A025535.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025548.P1909395435226933641

`∑[A069513(Δ[n²])]`
-/

namespace A025548.P1909395435226933641
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069513 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A025548.P1909395435226933641

noncomputable section

/-- A025548: a(n) = sum of the exponents in the prime factorization of the least common multiple of {1,3,5,...,2n-1}.

Offset 1, canonical program `A025548.P1909395435226933641`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A025548 (n : ℕ) : ℤ :=
  A025548.P1909395435226933641.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A025548.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025556.P8005776244439152155

`A025528(n+2)-1`
-/

namespace A025556.P8005776244439152155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (n + 2) - 1

end

end A025556.P8005776244439152155

noncomputable section

/-- A025556: a(n) = sum of the exponents in the prime factorization of LCM{1,3,6,...,C(n+1,2)}.

Offset 1, canonical program `A025556.P8005776244439152155`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A025556 (n : ℕ) : ℤ :=
  A025556.P8005776244439152155.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A025556.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A025558.P5691983144712648619

`(n+1)*A002944(n+2)`
-/

namespace A025558.P5691983144712648619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A002944 (n + 2)

end

end A025558.P5691983144712648619

noncomputable section

/-- A025558: a(n) = (n/(n+1)) * lcm(1,2,...,n+1).

Offset 1, canonical program `A025558.P5691983144712648619`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A025558 (n : ℕ) : ℤ :=
  A025558.P5691983144712648619.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A025558.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A025561.P1153676137757357368

`A025528(A028310(n))-n²%A152271(n)`
-/

namespace A025561.P1153676137757357368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (A028310 n).toNat - Int.tmod (n ^ 2 : ℤ) (A152271 n)

end

end A025561.P1153676137757357368

noncomputable section

/-- A025561: a(n) = sum of the exponents in the prime factorization of LCM{1, n-1, ..., C(n-[ n/2 ],[ n/2 ])}.

Offset 1, canonical program `A025561.P1153676137757357368`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1927 terms. -/
def A025561 (n : ℕ) : ℤ :=
  A025561.P1153676137757357368.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1927 terms. -/
def A025561.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025566.P4061906558492932459

`ceil(A105696(n)/2)`
-/

namespace A025566.P4061906558492932459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A105696 n : ℚ) / 2⌉

end

end A025566.P4061906558492932459

noncomputable section

/-- A025566: a(n) = number of (s(0), s(1), ..., s(n)) such that every s(i) is a nonnegative integer, s(0) = 0, s(1) = 1, |s(i) - s(i-1)| <= 1 for i >= 2. Also a(n) = sum of numbers in row n+1 of the array T defined in A026105. Also a(n) = T(n,n), where T is the array defined in A025564.

Offset 0, canonical program `A025566.P4061906558492932459`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A025566 (n : ℕ) : ℤ :=
  A025566.P4061906558492932459.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A025566.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025568.P11960037931394237519

`A005775(n+4)-A005774(n+2)`
-/

namespace A025568.P11960037931394237519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005775 (n + 4) - A005774 (n + 2)

end

end A025568.P11960037931394237519

noncomputable section

/-- A025568: a(n) = T(n,n+2) where T is the array defined in A025564.

Offset 1, canonical program `A025568.P11960037931394237519`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A025568 (n : ℕ) : ℤ :=
  A025568.P11960037931394237519.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A025568.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025577.P17670383220693514223

`∑[A025565(1+n)]`
-/

namespace A025577.P17670383220693514223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025565 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A025577.P17670383220693514223

noncomputable section

/-- A025577: Expansion of (x/(1-x))*sqrt((1+x)/(1-3*x)).

Offset 1, canonical program `A025577.P17670383220693514223`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A025577 (n : ℕ) : ℤ :=
  A025577.P17670383220693514223.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A025577.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025719.P9903689236373906164

`∑[A210436(n)]`
-/

namespace A025719.P9903689236373906164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210436 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A025719.P9903689236373906164

noncomputable section

/-- A025719: Index of 6^n within the sequence of the numbers of the form 6^i*10^j.

Offset 0, canonical program `A025719.P9903689236373906164`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A025719 (n : ℕ) : ℤ :=
  A025719.P9903689236373906164.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A025719.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A025740.P9912005015493539794

`A022334(n)+∑[n]`
-/

namespace A025740.P9912005015493539794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022334 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A025740.P9912005015493539794

noncomputable section

/-- A025740: Index of 10^n within the sequence of the numbers of the form 2^i*10^j.

Offset 0, canonical program `A025740.P9912005015493539794`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A025740 (n : ℕ) : ℤ :=
  A025740.P9912005015493539794.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A025740.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026002.P16997631756133823034

`A001850(n+1)-A006318(n+1)`
-/

namespace A026002.P16997631756133823034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001850 (n + 1) - A006318 (n + 1)

end

end A026002.P16997631756133823034

noncomputable section

/-- A026002: a(n) = T(n,n+2), where T = Delannoy triangle (A008288).

Offset 1, canonical program `A026002.P16997631756133823034`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026002 (n : ℕ) : ℤ :=
  A026002.P16997631756133823034.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026002.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026003.P8914940708846238751

`A247630(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A026003.P8914940708846238751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A247630 n + a (n - 2)

end

end A026003.P8914940708846238751

noncomputable section

/-- A026003: a(n) = T([n/2],[(n+1)/2]), where T = Delannoy triangle (A008288).

Offset 0, canonical program `A026003.P8914940708846238751`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 265 terms. -/
def A026003 (n : ℕ) : ℤ :=
  A026003.P8914940708846238751.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 265 terms. -/
def A026003.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026012.P8146518293460492297

`A000245(n+1)-A000245(n)`
-/

namespace A026012.P8146518293460492297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 (n + 1) - A000245 n

end

end A026012.P8146518293460492297

noncomputable section

/-- A026012: Second differences of Catalan numbers A000108.

Offset 0, canonical program `A026012.P8146518293460492297`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026012 (n : ℕ) : ℤ :=
  A026012.P8146518293460492297.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026012.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026013.P4755213788874432283

`A002057(n)+A000588(n+1)`
-/

namespace A026013.P4755213788874432283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002057 n + A000588 (n + 1)

end

end A026013.P4755213788874432283

noncomputable section

/-- A026013: a(n) = number of (s(0), s(1), ..., s(2n)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| = 1 for i = 1,2,...,n, s(0) = 2, s(2n) = 4. Also a(n) = T(2n,n-1), where T is the array defined in A026009.

Offset 1, canonical program `A026013.P4755213788874432283`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A026013 (n : ℕ) : ℤ :=
  A026013.P4755213788874432283.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A026013.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026014.P2628555454632174255

`Δ[A000588(2+n)]`
-/

namespace A026014.P2628555454632174255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000588 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026014.P2628555454632174255

noncomputable section

/-- A026014: a(n) = number of (s(0), s(1), ..., s(2n)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| = 1 for i = 1,2,...,n, s(0) = 2, s(2n) = 6. Also a(n) = T(2n,n-2), where T is the array defined in A026009.

Offset 2, canonical program `A026014.P2628555454632174255`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A026014 (n : ℕ) : ℤ :=
  A026014.P2628555454632174255.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A026014.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026015.P6215984727450645741

`Δ[A003518(n+3)-A000588(n+3)]`
-/

namespace A026015.P6215984727450645741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003518 (n + 3) - A000588 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026015.P6215984727450645741

noncomputable section

/-- A026015: a(n) = number of (s(0), s(1), ..., s(2n)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| = 1 for i = 1,2,...,n, s(0) = 2, s(2n) = 8. Also a(n) = T(2n,n-3), where T is the array defined in A026009.

Offset 3, canonical program `A026015.P6215984727450645741`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A026015 (n : ℕ) : ℤ :=
  A026015.P6215984727450645741.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. -/
def A026015.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026017.P5054017065354438030

`A002057(n)+A000588(n+2)`
-/

namespace A026017.P5054017065354438030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002057 n + A000588 (n + 2)

end

end A026017.P5054017065354438030

noncomputable section

/-- A026017: a(n) = number of (s(0), s(1), ..., s(2*n-1)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| = 1 for i = 1,2,...,n, s(0) = 2, s(2*n-1) = 5. Also a(n) = T(2*n-1,n-2), where T is the array defined in A026009.

Offset 2, canonical program `A026017.P5054017065354438030`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A026017 (n : ℕ) : ℤ :=
  A026017.P5054017065354438030.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A026017.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026021.P624873047912347274

`A026016(A065033(n))+Δ[A208355(n)]`
-/

namespace A026021.P624873047912347274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026016 (A065033 n).toNat + (f1 (n + 1) - f1 n)

end

end A026021.P624873047912347274

noncomputable section

/-- A026021: a(n) = T(n, [n/2]), where T is the array defined in A026009.

Offset 0, canonical program `A026021.P624873047912347274`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. -/
def A026021 (n : ℕ) : ℤ :=
  A026021.P624873047912347274.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. -/
def A026021.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026023.P18349130492113411666

`A116385(n)+A001405(n+1)`
-/

namespace A026023.P18349130492113411666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116385 n + A001405 (n + 1)

end

end A026023.P18349130492113411666

noncomputable section

/-- A026023: a(n) = number of (s(0), s(1), ..., s(n)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| = 1 for i = 1,2,...,n and s(0) = 3. Also a(n) = Sum{T(n,k), k = 0,1,...,[ (n+3)/2 ]}, where T is defined in A026022.

Offset 0, canonical program `A026023.P18349130492113411666`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A026023 (n : ℕ) : ℤ :=
  A026023.P18349130492113411666.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A026023.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026110.P8151392777346222845

`∑[A026290(n+4)-a(n-1)]` with `a(0)=1`
-/

namespace A026110.P8151392777346222845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A026290 (n + 4) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026110.P8151392777346222845

noncomputable section

/-- A026110: a(n) = number of (s(0), s(1), ..., s(n)) such that every s(i) is a nonnegative integer, s(0) = 0, s(1) = 1, s(n) = 4, |s(i) - s(i-1)| <= 1 for i >= 2. Also a(n) = T(n,n-4), where T is the array defined in A026105.

Offset 4, canonical program `A026110.P8151392777346222845`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. -/
def A026110 (n : ℕ) : ℤ :=
  A026110.P8151392777346222845.a (n - 4)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. -/
def A026110.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026111.P8466468728434507886

`A344396(n+1)-A026302(n+1)`
-/

namespace A026111.P8466468728434507886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344396 (n + 1) - A026302 (n + 1)

end

end A026111.P8466468728434507886

noncomputable section

/-- A026111: a(n) = T(2n-1,n), where T is the array defined in A026105.

Offset 2, canonical program `A026111.P8466468728434507886`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. -/
def A026111 (n : ℕ) : ℤ :=
  A026111.P8466468728434507886.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. -/
def A026111.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026122.P10047697498519479443

`Δ[A026107(n+2)]`
-/

namespace A026122.P10047697498519479443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026107 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026122.P10047697498519479443

noncomputable section

/-- A026122: a(n) is the number of (s(0),s(1),...,s(n)) such that every s(i) is a nonnegative integer, s(0) = 1, s(n) = 1, |s(1) - s(0)| = 1, |s(i) - s(i-1)| <= 1 for i >= 2. Also a(n) = T(n,n), where T is the array in A026120.

Offset 2, canonical program `A026122.P10047697498519479443`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 214 terms. -/
def A026122 (n : ℕ) : ℤ :=
  A026122.P10047697498519479443.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 214 terms. -/
def A026122.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026127.P14405748851731637989

`record[Δ[A026117(n+2)]]`
-/

namespace A026127.P14405748851731637989
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026117 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026127.P14405748851731637989

noncomputable section

/-- A026127: a(n) = T(2n-1,n-1), where T is the array in A026120.

Offset 1, canonical program `A026127.P14405748851731637989`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. -/
def A026127 (n : ℕ) : ℤ :=
  A026127.P14405748851731637989.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. -/
def A026127.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026140.P6842947642768268072

`comp[A026227(n+2)-1]`
-/

namespace A026140.P6842947642768268072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026227 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A026140.P6842947642768268072

noncomputable section

/-- A026140: a(n) = (1/2)*(s(n) - 1), where s = A026139.

Offset 1, canonical program `A026140.P6842947642768268072`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026140 (n : ℕ) : ℤ :=
  (A026140.P6842947642768268072.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026140.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026225.P18152359124507789956

`comp[A026227(n+1)-1]`
-/

namespace A026225.P18152359124507789956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026227 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A026225.P18152359124507789956

noncomputable section

/-- A026225: Numbers of the form 3^i * (3k+1).

Offset 1, canonical program `A026225.P18152359124507789956`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026225 (n : ℕ) : ℤ :=
  (A026225.P18152359124507789956.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026225.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026226.P8103483919858282648

`3*A026227(n+1)-2`
-/

namespace A026226.P8103483919858282648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A026227 (n + 1) - 2

end

end A026226.P8103483919858282648

noncomputable section

/-- A026226: Numbers k such that A026136(k) = A026166(k).

Offset 1, canonical program `A026226.P8103483919858282648`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026226 (n : ℕ) : ℤ :=
  A026226.P8103483919858282648.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026226.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026251.P11845684274418966151

`abs(1-A026250(1+n)+n)`
-/

namespace A026251.P11845684274418966151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A026250 (1 + n) + (n : ℤ)|

end

end A026251.P11845684274418966151

noncomputable section

/-- A026251: a(n) = |s(n) - n|, where s = A026250. Also a(n) = 2*t(n), where t = A026249.

Offset 1, canonical program `A026251.P11845684274418966151`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026251 (n : ℕ) : ℤ :=
  A026251.P11845684274418966151.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026251.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026252.P5150289340937340239

`A001951(n+1)+A001057(A001951(A001951(n+1)))`
-/

namespace A026252.P5150289340937340239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 (n + 1) + A001057 (A001951 (A001951 (n + 1)).toNat).toNat

end

end A026252.P5150289340937340239

noncomputable section

/-- A026252: a(n) = (1/2)*(s(n) + 1), where s(n) is the n-th odd number in A026250. Also a(n) = position of n in A026252.

Offset 1, canonical program `A026252.P5150289340937340239`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A026252 (n : ℕ) : ℤ :=
  A026252.P5150289340937340239.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A026252.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026253.P881024484630858883

`A014682(A026250(2*(1+n)))`
-/

namespace A026253.P881024484630858883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A026250 (2 * (1 + n))).toNat

end

end A026253.P881024484630858883

noncomputable section

/-- A026253: a(n) = (1/2)*s(n), where s(n) is the n-th even number in A026250. Also a(n) = position of n in A026253.

Offset 1, canonical program `A026253.P881024484630858883`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A026253 (n : ℕ) : ℤ :=
  A026253.P881024484630858883.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A026253.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026273.P13771585298488964922

`floor(A191403(n)/2)`
-/

namespace A026273.P13771585298488964922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A191403 n : ℚ) / 2⌋

end

end A026273.P13771585298488964922

noncomputable section

/-- A026273: a(n) = least k such that s(k) = n, where s = A026272.

Offset 1, canonical program `A026273.P13771585298488964922`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026273 (n : ℕ) : ℤ :=
  A026273.P13771585298488964922.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026273.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026288.P16717584627320479828

`Δ[A102071(n+2)%A102071(n+1)]`
-/

namespace A026288.P16717584627320479828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102071 (n + 2)) (A102071 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026288.P16717584627320479828

noncomputable section

/-- A026288: Number of (s(0), s(1), ..., s(n)) such that every s(i) is an integer, s(0) = 0, s(1) = 1, s(n) = 2, |s(i) - s(i-1)| <= 1 for i >= 2, |s(2) - s(1)| = 1, |s(3) - s(2)| = 1 if s(2) = 1. Also T(n,n-2), where T is the array in A026268.

Offset 2, canonical program `A026288.P16717584627320479828`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A026288 (n : ℕ) : ℤ :=
  A026288.P16717584627320479828.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. -/
def A026288.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026292.P5855243381906906879

`A026297(2*n)`
-/

namespace A026292.P5855243381906906879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026297 (2 * n)

end

end A026292.P5855243381906906879

noncomputable section

/-- A026292: a(n) = T(2n,n), where T is the array in A026268.

Offset 0, canonical program `A026292.P5855243381906906879`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 130 terms. -/
def A026292 (n : ℕ) : ℤ :=
  A026292.P5855243381906906879.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 130 terms. -/
def A026292.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026299.P4946962070798538347

`Δ[A307789(2+n)-A307789(n)]`
-/

namespace A026299.P4946962070798538347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307789 (2 + n) - A307789 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026299.P4946962070798538347

noncomputable section

/-- A026299: Number of (s(0), s(1), ..., s(n)) such that every s(i) is a nonnegative integer, s(0) = 0, s(1) = 1, |s(i) - s(i-1)| <= 1 for i >= 2, |s(2) - s(1)| = 1, |s(3) - s(2)| = 1 if s(2) = 1. Also sum of numbers in row n+1 of the array T in A026268.

Offset 0, canonical program `A026299.P4946962070798538347`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. -/
def A026299 (n : ℕ) : ℤ :=
  A026299.P4946962070798538347.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. -/
def A026299.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026318.P5226203532876631429

`∩[A004082(1+n), A026319(n+1)]`
-/

namespace A026318.P5226203532876631429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004082 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A026318.P5226203532876631429

noncomputable section

/-- A026318: a(n) = n-th nonnegative integer k satisfying sin(k) < cos(k) < sin(k+1).

Offset 1, canonical program `A026318.P5226203532876631429`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A026318 (n : ℕ) : ℤ :=
  (A026318.P5226203532876631429.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A026318.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026329.P12639977282975724297

`A026323(A055999(4+n)-3)`
-/

namespace A026329.P12639977282975724297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026323 (A055999 (4 + n) - 3).toNat

end

end A026329.P12639977282975724297

noncomputable section

/-- A026329: a(n) = number of (s(0), s(1), ..., s(n)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| <= 1 for i = 1,2,...,n, s(0) = 2, s(n) = 6. Also a(n) = T(n,n-4), where T is the array in A026323.

Offset 4, canonical program `A026329.P12639977282975724297`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 134 terms. -/
def A026329 (n : ℕ) : ℤ :=
  A026329.P12639977282975724297.a (n - 4)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 134 terms. -/
def A026329.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026330.P9256312715949612537

`A026307(2*(n+1))-(A026307(2*n+1)+A026307(2*n+1))`
-/

namespace A026330.P9256312715949612537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026307 (2 * (n + 1)) - (A026307 (2 * n + 1) + A026307 (2 * n + 1))

end

end A026330.P9256312715949612537

noncomputable section

/-- A026330: a(n) = number of (s(0), s(1), ..., s(n)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| <= 1 for i = 1,2,...,n, s(0) = 2, s(2n) = n+1. Also a(n) = T(2n,n+1), where T is the array in A026323.

Offset 0, canonical program `A026330.P9256312715949612537`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. -/
def A026330 (n : ℕ) : ℤ :=
  A026330.P9256312715949612537.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. -/
def A026330.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026336.P5838441408753023295

`A026323(∑[or(1, n)]+2*n)`
-/

namespace A026336.P5838441408753023295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026323 (∑ j ∈ Finset.range (n + 1), f1 j + 2 * n)

end

end A026336.P5838441408753023295

noncomputable section

/-- A026336: a(n) = T(n,[ n/2 ]), where T is the array in A026323.

Offset 0, canonical program `A026336.P5838441408753023295`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. -/
def A026336 (n : ℕ) : ℤ :=
  A026336.P5838441408753023295.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. -/
def A026336.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026343.P6098621596313448014

`lt[0, A087088(n+1)%2]+1`
-/

namespace A026343.P6098621596313448014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087088 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A026343.P6098621596313448014

noncomputable section

/-- A026343: Least k such that s(k) = n, where s = A026342.

Offset 1, canonical program `A026343.P6098621596313448014`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026343 (n : ℕ) : ℤ :=
  (A026343.P6098621596313448014.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026343.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026360.P6215077435477839402

`2*A026359(1+n)-1+n`
-/

namespace A026360.P6215077435477839402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026359 (1 + n) - 1 + (n : ℤ)

end

end A026360.P6215077435477839402

noncomputable section

/-- A026360: a(n) = greatest k such that s(k) = n, where s = A026358.

Offset 1, canonical program `A026360.P6215077435477839402`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026360 (n : ℕ) : ℤ :=
  A026360.P6215077435477839402.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026360.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026388.P5698085782588348674

`A026387(n)-A002212(n+1)`
-/

namespace A026388.P5698085782588348674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026387 n - A002212 (n + 1)

end

end A026388.P5698085782588348674

noncomputable section

/-- A026388: a(n) is the number of integer strings s(0),...,s(n) counted by array T in A026386 that have s(n)=2; also a(n) = T(2n,n-1).

Offset 1, canonical program `A026388.P5698085782588348674`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. -/
def A026388 (n : ℕ) : ℤ :=
  A026388.P5698085782588348674.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. -/
def A026388.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026389.P12442585239649590018

`A026387(n+1)-Δ[Δ[A007317(n+2)]]`
-/

namespace A026389.P12442585239649590018
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007317 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026387 (n + 1) - (f1 (n + 1) - f1 n)

end

end A026389.P12442585239649590018

noncomputable section

/-- A026389: a(n) = number of integer strings s(0),...,s(n) counted by array T in A026386 that have s(n)=4; also a(n) = T(2n,n-2).

Offset 2, canonical program `A026389.P12442585239649590018`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. -/
def A026389 (n : ℕ) : ℤ :=
  A026389.P12442585239649590018.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. -/
def A026389.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026490.P17991794138142751536

`Δ[A284389(n+1)+and(1, A014689(n+1))]`
-/

namespace A026490.P17991794138142751536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284389 (n + 1) + Int.land 1 (A014689 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026490.P17991794138142751536

noncomputable section

/-- A026490: Length of n-th run of identical symbols in A026465.

Offset 1, canonical program `A026490.P17991794138142751536`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A026490 (n : ℕ) : ℤ :=
  A026490.P17991794138142751536.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A026490.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026492.P15606881641265336009

`1+A000120(3*n)%2`
-/

namespace A026492.P15606881641265336009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.tmod (A000120 (3 * n)) 2

end

end A026492.P15606881641265336009

noncomputable section

/-- A026492: a(n) = t(3n), where t = A001285 (Thue-Morse sequence).

Offset 0, canonical program `A026492.P15606881641265336009`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026492 (n : ℕ) : ℤ :=
  A026492.P15606881641265336009.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026492.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026498.P16536631461196853276

`1+A000120(3*n+1)%2`
-/

namespace A026498.P16536631461196853276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.tmod (A000120 (3 * n + 1)) 2

end

end A026498.P16536631461196853276

noncomputable section

/-- A026498: a(n) = t(1+3n), where t = A001285 (Thue-Morse sequence).

Offset 0, canonical program `A026498.P16536631461196853276`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026498 (n : ℕ) : ℤ :=
  A026498.P16536631461196853276.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026498.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026513.P10329277851152650728

`1+A000120(3*n+2)%2`
-/

namespace A026513.P10329277851152650728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.tmod (A000120 (3 * n + 2)) 2

end

end A026513.P10329277851152650728

noncomputable section

/-- A026513: a(n) = t(2+3n), where t = A001285 (Thue-Morse sequence).

Offset 0, canonical program `A026513.P10329277851152650728`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026513 (n : ℕ) : ℤ :=
  A026513.P10329277851152650728.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026513.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026517.P14532650133324434253

`1+A000120(5*n)%2`
-/

namespace A026517.P14532650133324434253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.tmod (A000120 (5 * n)) 2

end

end A026517.P14532650133324434253

noncomputable section

/-- A026517: a(n) = t(5n), where t = A001285 (Thue-Morse sequence).

Offset 0, canonical program `A026517.P14532650133324434253`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026517 (n : ℕ) : ℤ :=
  A026517.P14532650133324434253.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026517.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026535.P9991868265811698580

`1+A000120(5*n+1)%2`
-/

namespace A026535.P9991868265811698580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.tmod (A000120 (5 * n + 1)) 2

end

end A026535.P9991868265811698580

noncomputable section

/-- A026535: a(n) = t(1+5n) where t = A001285 (Thue-Morse sequence).

Offset 0, canonical program `A026535.P9991868265811698580`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026535 (n : ℕ) : ℤ :=
  A026535.P9991868265811698580.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026535.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026582.P11003582687647751237

`∑[A026580(n)]`
-/

namespace A026582.P11003582687647751237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026580 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026582.P11003582687647751237

noncomputable section

/-- A026582: a(n) = Sum{T(i,j)}, 0<=j<=i, 0<=i<=n, T given by A026568.

Offset 0, canonical program `A026582.P11003582687647751237`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. -/
def A026582 (n : ℕ) : ℤ :=
  A026582.P11003582687647751237.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. -/
def A026582.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026587.P8296758226810974478

`Δ[Δ[A307557(n+1)]-A307557(n+1)]`
-/

namespace A026587.P8296758226810974478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307557 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A307557 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026587.P8296758226810974478

noncomputable section

/-- A026587: a(n) = T(n, n-2), T given by A026584. Also a(n) = number of integer strings s(0),...,s(n) counted by T, such that s(n)=2.

Offset 2, canonical program `A026587.P8296758226810974478`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. -/
def A026587 (n : ℕ) : ℤ :=
  A026587.P8296758226810974478.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. -/
def A026587.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026596.P14612794978039827362

`abs(Δ[A026598(abs(1-n))])`
-/

namespace A026596.P14612794978039827362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026598 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A026596.P14612794978039827362

noncomputable section

/-- A026596: Row sums of A026584.

Offset 0, canonical program `A026596.P14612794978039827362`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. -/
def A026596 (n : ℕ) : ℤ :=
  A026596.P14612794978039827362.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. -/
def A026596.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026609.P1056886591874448485

`Δ[A011655(A053735(n))]+1`
-/

namespace A026609.P1056886591874448485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 (A053735 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A026609.P1056886591874448485

noncomputable section

/-- A026609: a(n) = number of 3's between n-th 1 and (n+1)st 1 in A026600.

Offset 1, canonical program `A026609.P1056886591874448485`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026609 (n : ℕ) : ℤ :=
  A026609.P1056886591874448485.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026609.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026611.P2093282813329236001

`2-A026613(1+n)`
-/

namespace A026611.P2093282813329236001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A026613 (1 + n)

end

end A026611.P2093282813329236001

noncomputable section

/-- A026611: Number of 3's between n-th 2 and (n+1)st 2 in A026600.

Offset 1, canonical program `A026611.P2093282813329236001`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026611 (n : ℕ) : ℤ :=
  A026611.P2093282813329236001.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026611.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026674.P5465496727970380294

`Δ[A026671(n)/2]`
-/

namespace A026674.P5465496727970380294
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026671 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026674.P5465496727970380294

noncomputable section

/-- A026674: a(n) = T(2n-1,n-1) = T(2n,n+1), T given by A026725.

Offset 1, canonical program `A026674.P5465496727970380294`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 160 terms. -/
def A026674 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A026674.P5465496727970380294.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 160 terms. -/
def A026674.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026675.P13225776395301134493

`A026671(n+1)-A000108(n+2)`
-/

namespace A026675.P13225776395301134493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026671 (n + 1) - A000108 (n + 2)

end

end A026675.P13225776395301134493

noncomputable section

/-- A026675: a(n) = T(2n-1,n-2), T given by A026670. Also T(2n-1,n-2) = T(2n,n+2), T given by A026725 and T(2n,n-2), T given by A026736.

Offset 2, canonical program `A026675.P13225776395301134493`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 160 terms. -/
def A026675 (n : ℕ) : ℤ :=
  A026675.P13225776395301134493.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 160 terms. -/
def A026675.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026731.P3366970523780066704

`A165407(∑[n%2]+n)`
-/

namespace A026731.P3366970523780066704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165407 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A026731.P3366970523780066704

noncomputable section

/-- A026731: Greatest number in row n of array T given by A026725.

Offset 0, canonical program `A026731.P3366970523780066704`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 321 terms. -/
def A026731 (n : ℕ) : ℤ :=
  A026731.P3366970523780066704.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 321 terms. -/
def A026731.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026736.P3069087458321113841

`A049060(2*n+3)%2*T(n-2,k-1)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A026736.P3069087458321113841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (A049060 (2 * n + 3)) 2 * SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A026736.P3069087458321113841

noncomputable section

/-- A026736: Triangular array T read by rows: T(n,0) = T(n,n) = 1 for n >= 0; for n >= 2 and 1 <= k <= n-1, T(n,k) = T(n-1,k-1) + T(n-2,k-1) + T(n-1,k) if n is even and k=(n-2)/2, otherwise T(n,k) = T(n-1,k-1) + T(n-1,k).

Offset 0, canonical program `A026736.P3069087458321113841`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026736 (n : ℕ) : ℤ :=
  A026736.P3069087458321113841.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026736.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026737.P4467536604630833933

`A000108(n)+A026671(n)-A026726(n)`
-/

namespace A026737.P4467536604630833933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n + (A026671 n - A026726 n)

end

end A026737.P4467536604630833933

noncomputable section

/-- A026737: a(n) = T(2*n,n), T given by A026736.

Offset 0, canonical program `A026737.P4467536604630833933`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. -/
def A026737 (n : ℕ) : ℤ :=
  A026737.P4467536604630833933.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. -/
def A026737.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026759.P13760565404652770883

`A002212(n+1)-A000245(n)`
-/

namespace A026759.P13760565404652770883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 (n + 1) - A000245 n

end

end A026759.P13760565404652770883

noncomputable section

/-- A026759: a(n) = T(2n, n), T given by A026758.

Offset 0, canonical program `A026759.P13760565404652770883`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026759 (n : ℕ) : ℤ :=
  A026759.P13760565404652770883.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026759.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026773.P6203066424165419462

`A006318(n+1)-A000108(n+1)`
-/

namespace A026773.P6203066424165419462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006318 (n + 1) - A000108 (n + 1)

end

end A026773.P6203066424165419462

noncomputable section

/-- A026773: a(n) = T(2n-1,n-1), T given by A026769. Also T(2n+1,n+1), T given by A026780.

Offset 1, canonical program `A026773.P6203066424165419462`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026773 (n : ℕ) : ℤ :=
  A026773.P6203066424165419462.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026773.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026812.P368867106460486570

`A001402(n)-A001401(n)`
-/

namespace A026812.P368867106460486570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001402 n - A001401 n

end

end A026812.P368867106460486570

noncomputable section

/-- A026812: Number of partitions of n in which the greatest part is 6.

Offset 0, canonical program `A026812.P368867106460486570`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026812 (n : ℕ) : ℤ :=
  A026812.P368867106460486570.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026812.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026840.P7650023140788181412

`A079126(A014132(n+1)+A000007(n))+A000007(n)`
-/

namespace A026840.P7650023140788181412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079126 (A014132 (n + 1) + A000007 n).toNat + A000007 n

end

end A026840.P7650023140788181412

noncomputable section

/-- A026840: Triangular array T read by rows: T(n,k) = number of partitions of n into distinct parts <= k, for k=1,2,...n.

Offset 1, canonical program `A026840.P7650023140788181412`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A026840 (n : ℕ) : ℤ :=
  A026840.P7650023140788181412.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A026840.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026850.P13614857373961951728

`A099376(n)+A026671(n)`
-/

namespace A026850.P13614857373961951728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 n + A026671 n

end

end A026850.P13614857373961951728

noncomputable section

/-- A026850: a(n) = T(2n,n+1), T given by A026736.

Offset 1, canonical program `A026850.P13614857373961951728`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. -/
def A026850 (n : ℕ) : ℤ :=
  A026850.P13614857373961951728.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. -/
def A026850.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026854.P460794287196501894

`A026726(n)+A000245(n)`
-/

namespace A026854.P460794287196501894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026726 n + A000245 n

end

end A026854.P460794287196501894

noncomputable section

/-- A026854: a(n) = T(2n+1,n+1), T given by A026736.

Offset 0, canonical program `A026854.P460794287196501894`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. -/
def A026854 (n : ℕ) : ℤ :=
  A026854.P460794287196501894.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. -/
def A026854.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026928.P12471422316821471887

`∑[A005044(n)]-A026924(n+1)`
-/

namespace A026928.P12471422316821471887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A026924 (n + 1)

end

end A026928.P12471422316821471887

noncomputable section

/-- A026928: Number of partitions of n into an even number of parts, the greatest being 4; also, a(n+7) = number of partitions of n+3 into an odd number of parts, each <=4.

Offset 1, canonical program `A026928.P12471422316821471887`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026928 (n : ℕ) : ℤ :=
  A026928.P12471422316821471887.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A026928.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026938.P10285562476436993961

`A064189(∑[A010054(3*n+4)+n])`
-/

namespace A026938.P10285562476436993961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (3 * n + 4) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064189 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A026938.P10285562476436993961

noncomputable section

/-- A026938: Greatest number in row of n array T given by A026300.

Offset 0, canonical program `A026938.P10285562476436993961`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. -/
def A026938 (n : ℕ) : ℤ :=
  A026938.P10285562476436993961.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. -/
def A026938.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A026940.P12530646046903949845

`A002026(2*(n+1))/2`
-/

namespace A026940.P12530646046903949845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002026 (2 * (n + 1)) : ℚ) / 2

end

end A026940.P12530646046903949845

noncomputable section

/-- A026940: a(n) = Sum_{k=0..n-1} T(n,k) * T(n,k+1), with T given by A026300.

Offset 1, canonical program `A026940.P12530646046903949845`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026940 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A026940.P12530646046903949845.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026940.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A026945.P3909534042926224548

`A005043(2*n)+A005043(2*n+1)`
-/

namespace A026945.P3909534042926224548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005043 (2 * n) + A005043 (2 * n + 1)

end

end A026945.P3909534042926224548

noncomputable section

/-- A026945: A bisection of the Motzkin numbers A001006.

Offset 0, canonical program `A026945.P3909534042926224548`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026945 (n : ℕ) : ℤ :=
  A026945.P3909534042926224548.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A026945.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A027011.P12953464427446419253

`A210216(n+1)+2*A027935(n)`
-/

namespace A027011.P12953464427446419253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210216 (n + 1) + 2 * A027935 n

end

end A027011.P12953464427446419253

noncomputable section

/-- A027011: Triangular array T read by rows: T(n,k) = t(n, 2k+1) for 0 <= k <= floor((2n-1)/2), t given by A027960, n >= 0.

Offset 1, canonical program `A027011.P12953464427446419253`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A027011 (n : ℕ) : ℤ :=
  A027011.P12953464427446419253.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A027011.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027086.P1133608404162390049

`A027026(n+4)+A161680(n+6)-5`
-/

namespace A027086.P1133608404162390049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027026 (n + 4) + (A161680 (n + 6) - 5)

end

end A027086.P1133608404162390049

noncomputable section

/-- A027086: a(n) = A027082(n, n+4).

Offset 4, canonical program `A027086.P1133608404162390049`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A027086 (n : ℕ) : ℤ :=
  A027086.P1133608404162390049.a (n - 4)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A027086.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A027164.P11103221146335368802

`floor(Δ[A027153(n)/2])`
-/

namespace A027164.P11103221146335368802
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027153 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A027164.P11103221146335368802

noncomputable section

/-- A027164: a(n) = T(n,0) + T(n,1) + ... + T(n,n), T given by A027157.

Offset 0, canonical program `A027164.P11103221146335368802`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. -/
def A027164 (n : ℕ) : ℤ :=
  A027164.P11103221146335368802.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. -/
def A027164.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027170.P895611629998342497

`2*A014430(n)+A014473(n)-1`
-/

namespace A027170.P895611629998342497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014430 n + (A014473 n - 1)

end

end A027170.P895611629998342497

noncomputable section

/-- A027170: Triangular array T read by rows (4-diamondization of Pascal's triangle). Step 1: t(n,k) = C(n+2,k+1) + C(n+1,k) + C(n+1,k+1) + C(n,k). Step 2: T(n,k) = t(n,k) - t(0,0) + 1. Domain: 0 <= k <= n, n >= 0.

Offset 0, canonical program `A027170.P895611629998342497`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A027170 (n : ℕ) : ℤ :=
  A027170.P895611629998342497.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A027170.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027279.P15337363241180830114

`A026571(2*(2+n))`
-/

namespace A027279.P15337363241180830114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026571 (2 * (2 + n))

end

end A027279.P15337363241180830114

noncomputable section

/-- A027279: a(n) = Sum_{k=0..2n-2} T(n,k) * T(n,k+2), with T given by A026568.

Offset 2, canonical program `A027279.P15337363241180830114`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. -/
def A027279 (n : ℕ) : ℤ :=
  A027279.P15337363241180830114.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. -/
def A027279.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027292.P9259008184868754031

`Δ[A095121(n)-A294175(n)]`
-/

namespace A027292.P9259008184868754031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n - A294175 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027292.P9259008184868754031

noncomputable section

/-- A027292: a(n) = Sum_{k=0..m} (k+1) * A026009(n, m-k) where m = floor(n/2)+1.

Offset 0, canonical program `A027292.P9259008184868754031`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. -/
def A027292 (n : ℕ) : ℤ :=
  A027292.P9259008184868754031.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. -/
def A027292.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027302.P11469753731112597033

`A201204(n+2)-A000108(n+2)`
-/

namespace A027302.P11469753731112597033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201204 (n + 2) - A000108 (n + 2)

end

end A027302.P11469753731112597033

noncomputable section

/-- A027302: a(n) = Sum_{k=0..floor((n-1)/2)} T(n,k) * T(n,k+1), with T given by A008315.

Offset 1, canonical program `A027302.P11469753731112597033`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A027302 (n : ℕ) : ℤ :=
  A027302.P11469753731112597033.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. -/
def A027302.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027305.P4063068465224588303

`A242172(n)-A093387(n+1)`
-/

namespace A027305.P4063068465224588303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242172 n - A093387 (n + 1)

end

end A027305.P4063068465224588303

noncomputable section

/-- A027305: a(n) = Sum_{k=0..floor((n+1)/2)} (k+1) * A008315(n, k).

Offset 0, canonical program `A027305.P4063068465224588303`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. -/
def A027305 (n : ℕ) : ℤ :=
  A027305.P4063068465224588303.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. -/
def A027305.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027451.P16165192898685020722

`A002944(1+n)²`
-/

namespace A027451.P16165192898685020722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002944 (1 + n) ^ 2

end

end A027451.P16165192898685020722

noncomputable section

/-- A027451: First diagonal of A027447.

Offset 1, canonical program `A027451.P16165192898685020722`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. -/
def A027451 (n : ℕ) : ℤ :=
  A027451.P16165192898685020722.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. -/
def A027451.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027452.P10262170508951782877

`A099946(n+2)²*A003215(n+1)`
-/

namespace A027452.P10262170508951782877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099946 (n + 2) ^ 2 * A003215 (n + 1)

end

end A027452.P10262170508951782877

noncomputable section

/-- A027452: Second diagonal of A027447.

Offset 2, canonical program `A027452.P10262170508951782877`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 104 terms. -/
def A027452 (n : ℕ) : ℤ :=
  A027452.P10262170508951782877.a (n - 2)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 104 terms. -/
def A027452.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027555.P8297131878136320084

`A033999(A002262(n))*A100100(A061579(n))`
-/

namespace A027555.P8297131878136320084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002262 n).toNat * A100100 (A061579 n).toNat

end

end A027555.P8297131878136320084

noncomputable section

/-- A027555: Triangle of binomial coefficients C(-n,k).

Offset 0, canonical program `A027555.P8297131878136320084`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A027555 (n : ℕ) : ℤ :=
  A027555.P8297131878136320084.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A027555.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027558.P14500334055684397754

`2*A005674(n)`
-/

namespace A027558.P14500334055684397754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005674 n

end

end A027558.P14500334055684397754

noncomputable section

/-- A027558: Number of 3-unbalanced strings of length n (= 2^n - A027557(n)).

Offset 0, canonical program `A027558.P14500334055684397754`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005674, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A027558 (n : ℕ) : ℤ :=
  A027558.P14500334055684397754.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005674, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A027558.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A027611.P15639940923571817069

`lcm(n+1, A002805(n+1))/(n+1)`
-/

namespace A027611.P15639940923571817069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A002805 (n + 1)) : ℚ) / (n + 1 : ℚ)

end

end A027611.P15639940923571817069

noncomputable section

/-- A027611: Denominator of n * n-th harmonic number.

Offset 1, canonical program `A027611.P15639940923571817069`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A027611 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A027611.P15639940923571817069.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. -/
def A027611.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027790.P17555155137142438999

`10*A040977(n)`
-/

namespace A027790.P17555155137142438999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A040977 n

end

end A027790.P17555155137142438999

noncomputable section

/-- A027790: a(n) = 10*(n+1)*binomial(n+3,5)/3.

Offset 2, canonical program `A027790.P17555155137142438999`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*(n+3)*C(n+5, 5)/3` (program `A027790.P15014112891343255123`, by `A027790.P15014112891343255123.correct`). Lean does not check the parsing of the name. -/
def A027790 (n : ℕ) : ℤ :=
  A027790.P17555155137142438999.a (n - 2)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*(n+3)*C(n+5, 5)/3` (program `A027790.P15014112891343255123`, by `A027790.P15014112891343255123.correct`). Lean does not check the parsing of the name. -/
def A027790.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A027833.P2673229578852313683

`Δ[eq[2, A001223(n+1)]]`
-/

namespace A027833.P2673229578852313683
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A027833.P2673229578852313683

noncomputable section

/-- A027833: Distances between successive 2's in sequence A001223 of differences between consecutive primes.

Offset 1, canonical program `A027833.P2673229578852313683`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5422 terms. -/
def A027833 (n : ℕ) : ℤ :=
  A027833.P2673229578852313683.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5422 terms. -/
def A027833.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027836.P15903034431691026253

`4*A069271(n)-A007228(n)`
-/

namespace A027836.P15903034431691026253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A069271 n - A007228 n

end

end A027836.P15903034431691026253

noncomputable section

/-- A027836: Total number of vertices in all loopless rooted planar maps with n edges.

Offset 0, canonical program `A027836.P15903034431691026253`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. -/
def A027836 (n : ℕ) : ℤ :=
  A027836.P15903034431691026253.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. -/
def A027836.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027844.P13902300978809854089

`∑{d}[1+n, #*A046524(#)]`
-/

namespace A027844.P13902300978809854089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A046524 d

end

end A027844.P13902300978809854089

noncomputable section

/-- A027844: Number of subgroups of index n of fundamental group of the non-orientable cycle bundle over the Klein bottle.

Offset 1, canonical program `A027844.P13902300978809854089`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A027844 (n : ℕ) : ℤ :=
  A027844.P13902300978809854089.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A027844.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027863.P18204088403806704990

`eq[1, A102853(n+1)]`
-/

namespace A027863.P18204088403806704990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102853 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A027863.P18204088403806704990

noncomputable section

/-- A027863: Numbers k such that k^2 + (k+1)^2 + (k+2)^2 is prime.

Offset 1, canonical program `A027863.P18204088403806704990`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 625 terms. -/
def A027863 (n : ℕ) : ℤ :=
  (A027863.P18204088403806704990.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 625 terms. -/
def A027863.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027915.P5286031001483950181

`∑[A027914(n)]`
-/

namespace A027915.P5286031001483950181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P5286031001483950181

noncomputable section

/-- A027915: a(n) = Sum_{0<=j<=i, 0<=i<=n} A027907(i, j).

Offset 0, canonical program `A027915.P5286031001483950181`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A027915 (n : ℕ) : ℤ :=
  A027915.P5286031001483950181.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A027915.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027948.P15342420274484552309

`A210216(A083920(n)+1)`
-/

namespace A027948.P15342420274484552309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210216 (A083920 n + 1).toNat

end

end A027948.P15342420274484552309

noncomputable section

/-- A027948: Triangular array T read by rows: T(n,k) = t(n,2k+1) for 0 <= k <= n, T(n,n)=1, t given by A027926, n >= 0.

Offset 0, canonical program `A027948.P15342420274484552309`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A027948 (n : ℕ) : ℤ :=
  A027948.P15342420274484552309.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A027948.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A027965.P18296804649105090244

`A008778(n)+2`
-/

namespace A027965.P18296804649105090244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008778 n + 2

end

end A027965.P18296804649105090244

noncomputable section

/-- A027965: T(n, 2*n-3), T given by A027960.

Offset 2, canonical program `A027965.P18296804649105090244`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A027965 (n : ℕ) : ℤ :=
  A027965.P18296804649105090244.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A027965.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A028193.P969264868764506852

`2*A028195(n)-A028199(n)`
-/

namespace A028193.P969264868764506852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028195 n - A028199 n

end

end A028193.P969264868764506852

noncomputable section

/-- A028193: Expansion of 1/((1-5*x)*(1-8*x)*(1-10*x)*(1-11*x)).

Offset 0, canonical program `A028193.P969264868764506852`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A028193 (n : ℕ) : ℤ :=
  A028193.P969264868764506852.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A028193.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A028233.P13002379639496575207

`(n+1)/A028234(n+1)`
-/

namespace A028233.P13002379639496575207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A028234 (n + 1) : ℚ)

end

end A028233.P13002379639496575207

noncomputable section

/-- A028233: If n = p_1^e_1 * ... * p_k^e_k, p_1 < ... < p_k primes, then a(n) = p_1^e_1, with a(1) = 1.

Offset 1, canonical program `A028233.P13002379639496575207`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A028233 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A028233.P13002379639496575207.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A028233.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A028261.P3190643863294264899

`record[n/A008835(a(A001222(n))²)]` with `a(0)=2`
-/

namespace A028261.P3190643863294264899
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f1 =>
  (n : ℚ) / (A008835 (SequenceMachineLib.roundAway (f1 (A001222 n).toNat ^ 2)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028261.P3190643863294264899

noncomputable section

/-- A028261: Numbers whose total number of prime factors (counting multiplicity) is squarefree.

Offset 1, canonical program `A028261.P3190643863294264899`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A028261 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A028261.P3190643863294264899.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A028261.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A028266.P10744337187639313587

`A028263(eq[2, gcd(2, A028263(n))])`
-/

namespace A028266.P10744337187639313587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A028263 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028263 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A028266.P10744337187639313587

noncomputable section

/-- A028266: Even elements in 3-Pascal triangle A028262 (by row).

Offset 0, canonical program `A028266.P10744337187639313587`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8527 terms. -/
def A028266 (n : ℕ) : ℤ :=
  A028266.P10744337187639313587.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8527 terms. -/
def A028266.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A028276.P15109551320821074576

`A028263(n)+A007318(n)`
-/

namespace A028276.P15109551320821074576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028263 n + A007318 n

end

end A028276.P15109551320821074576

noncomputable section

/-- A028276: Elements in 4-Pascal triangle A028275 (by row) that are not 1.

Offset 0, canonical program `A028276.P15109551320821074576`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A028276 (n : ℕ) : ℤ :=
  A028276.P15109551320821074576.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A028276.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A028283.P13523606839211364512

`A028270(n)+A028270(n)-A000984(n)`
-/

namespace A028283.P13523606839211364512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028270 n + (A028270 n - A000984 n)

end

end A028283.P13523606839211364512

noncomputable section

/-- A028283: Central elements in 4-Pascal triangle A028275 (by row).

Offset 0, canonical program `A028283.P13523606839211364512`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A028283 (n : ℕ) : ℤ :=
  A028283.P13523606839211364512.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A028283.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A028334.P17947733201026886086

`A001223(n+2)/2`
-/

namespace A028334.P17947733201026886086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001223 (n + 2) : ℚ) / 2

end

end A028334.P17947733201026886086

noncomputable section

/-- A028334: Differences between consecutive odd primes, divided by 2.

Offset 2, canonical program `A028334.P17947733201026886086`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A028334 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A028334.P17947733201026886086.a (n - 2))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A028334.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A028412.P14917559016390442593

`A102310(n+1)/A104762(n+1)`
-/

namespace A028412.P14917559016390442593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102310 (n + 1) : ℚ) / (A104762 (n + 1) : ℚ)

end

end A028412.P14917559016390442593

noncomputable section

/-- A028412: Rectangular array of numbers Fibonacci(m(n+1))/Fibonacci(m), m >= 1, n >= 0, read by downward antidiagonals.

Offset 0, canonical program `A028412.P14917559016390442593`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 923 terms. -/
def A028412 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A028412.P14917559016390442593.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 923 terms. -/
def A028412.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A028609.P15696668425956349877

`A000032(floor(1/(n+1)))*A035179(A008574(n))`
-/

namespace A028609.P15696668425956349877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 ⌊1 / (n + 1 : ℚ)⌋.toNat * A035179 (A008574 n).toNat

end

end A028609.P15696668425956349877

noncomputable section

/-- A028609: Expansion of (theta_3(z)*theta_3(11z) + theta_2(z)*theta_2(11z)).

Offset 0, canonical program `A028609.P15696668425956349877`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2501 terms. -/
def A028609 (n : ℕ) : ℤ :=
  A028609.P15696668425956349877.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2501 terms. -/
def A028609.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A028838.P7018118556481425172

`eq[1, A000120(A007953(n))]`
-/

namespace A028838.P7018118556481425172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P7018118556481425172

noncomputable section

/-- A028838: Numbers whose sum of digits is a power of 2.

Offset 1, canonical program `A028838.P7018118556481425172`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 883 terms. -/
def A028838 (n : ℕ) : ℤ :=
  (A028838.P7018118556481425172.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 883 terms. -/
def A028838.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A028840.P997673951894890904

`eq[0, A066628(A007953(n))]`
-/

namespace A028840.P997673951894890904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066628 (A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028840.P997673951894890904

noncomputable section

/-- A028840: Numbers k such that sum of digits of k is a Fibonacci number.

Offset 1, canonical program `A028840.P997673951894890904`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1339 terms. -/
def A028840 (n : ℕ) : ℤ :=
  (A028840.P997673951894890904.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1339 terms. -/
def A028840.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A028901.P17639925628852123829

`A054899(n)+A081599(A054899(n))+A028897(A051022(n))`
-/

namespace A028901.P17639925628852123829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054899 n + (A081599 (A054899 n).toNat + A028897 (A051022 n).toNat)

end

end A028901.P17639925628852123829

noncomputable section

/-- A028901: Map n = Sum c_i*10^i to a(n) = Sum c_i*6^i.

Offset 0, canonical program `A028901.P17639925628852123829`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A028901 (n : ℕ) : ℤ :=
  A028901.P17639925628852123829.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A028901.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029116.P2286183440171770193

`∑[A025907(n)]`
-/

namespace A029116.P2286183440171770193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025907 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029116.P2286183440171770193

noncomputable section

/-- A029116: Expansion of 1/((1-x)(1-x^6)(1-x^11)(1-x^12)).

Offset 0, canonical program `A029116.P2286183440171770193`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029116 (n : ℕ) : ℤ :=
  A029116.P2286183440171770193.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029116.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029129.P9138012199681895200

`∑[A025920(n)]`
-/

namespace A029129.P9138012199681895200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025920 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029129.P9138012199681895200

noncomputable section

/-- A029129: Expansion of 1/((1-x)*(1-x^8)*(1-x^9)*(1-x^12)).

Offset 0, canonical program `A029129.P9138012199681895200`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029129 (n : ℕ) : ℤ :=
  A029129.P9138012199681895200.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029129.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029133.P2070420607738981676

`∑[A025924(n)]`
-/

namespace A029133.P2070420607738981676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029133.P2070420607738981676

noncomputable section

/-- A029133: Expansion of 1/((1-x)(1-x^9)(1-x^10)(1-x^12)).

Offset 0, canonical program `A029133.P2070420607738981676`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029133 (n : ℕ) : ℤ :=
  A029133.P2070420607738981676.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029133.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029232.P16177588645430596473

`A029123(n)-a(n-1)` with `a(0)=1`
-/

namespace A029232.P16177588645430596473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029123 n - a (n - 1)

end

end A029232.P16177588645430596473

noncomputable section

/-- A029232: Expansion of 1/((1-x^2)*(1-x^7)*(1-x^9)*(1-x^12)).

Offset 0, canonical program `A029232.P16177588645430596473`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029232 (n : ℕ) : ℤ :=
  A029232.P16177588645430596473.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029232.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029237.P12458243396982577582

`A029128(n)-a(n-1)` with `a(0)=1`
-/

namespace A029237.P12458243396982577582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029128 n - a (n - 1)

end

end A029237.P12458243396982577582

noncomputable section

/-- A029237: Expansion of 1/((1-x^2)*(1-x^8)*(1-x^9)*(1-x^11)).

Offset 0, canonical program `A029237.P12458243396982577582`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029237 (n : ℕ) : ℤ :=
  A029237.P12458243396982577582.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029237.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029303.P996504278850235236

`A029311(n)+A029355(n)-A029363(n)`
-/

namespace A029303.P996504278850235236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029311 n + (A029355 n - A029363 n)

end

end A029303.P996504278850235236

noncomputable section

/-- A029303: Expansion of 1/((1-x^3)*(1-x^6)*(1-x^10)*(1-x^11)).

Offset 0, canonical program `A029303.P996504278850235236`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029303 (n : ℕ) : ℤ :=
  A029303.P996504278850235236.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029303.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029305.P5923973588584456125

`A025907(n)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029305.P5923973588584456125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025907 n + a (n - 3)

end

end A029305.P5923973588584456125

noncomputable section

/-- A029305: Expansion of 1/((1-x^3)*(1-x^6)*(1-x^11)*(1-x^12)).

Offset 0, canonical program `A029305.P5923973588584456125`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029305 (n : ℕ) : ℤ :=
  A029305.P5923973588584456125.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029305.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029318.P9153013755735390018

`A025920(n)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029318.P9153013755735390018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025920 n + a (n - 3)

end

end A029318.P9153013755735390018

noncomputable section

/-- A029318: Expansion of 1/((1-x^3)*(1-x^8)*(1-x^9)*(1-x^12)).

Offset 0, canonical program `A029318.P9153013755735390018`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029318 (n : ℕ) : ℤ :=
  A029318.P9153013755735390018.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029318.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029323.P5470347165269879992

`A025924(n)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029323.P5470347165269879992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A025924 n + a (n - 3)

end

end A029323.P5470347165269879992

noncomputable section

/-- A029323: Expansion of 1/((1-x^3)*(1-x^9)*(1-x^10)*(1-x^12)).

Offset 0, canonical program `A029323.P5470347165269879992`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029323 (n : ℕ) : ℤ :=
  A029323.P5470347165269879992.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029323.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029345.P12851957201810485159

`A029212(n)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A029345.P12851957201810485159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A029212 n - a (n - 2)

end

end A029345.P12851957201810485159

noncomputable section

/-- A029345: Expansion of 1/((1-x^4)*(1-x^5)*(1-x^10)*(1-x^12)).

Offset 0, canonical program `A029345.P12851957201810485159`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029345 (n : ℕ) : ℤ :=
  A029345.P12851957201810485159.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029345.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029346.P15441236893995981458

`A025875(n)+A029331(n)-A029358(n)`
-/

namespace A029346.P15441236893995981458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025875 n + (A029331 n - A029358 n)

end

end A029346.P15441236893995981458

noncomputable section

/-- A029346: Expansion of 1/((1-x^4)*(1-x^5)*(1-x^11)*(1-x^12)).

Offset 0, canonical program `A029346.P15441236893995981458`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029346 (n : ℕ) : ℤ :=
  A029346.P15441236893995981458.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029346.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029356.P12624820882491703426

`A029223(n)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A029356.P12624820882491703426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A029223 n - a (n - 2)

end

end A029356.P12624820882491703426

noncomputable section

/-- A029356: Expansion of 1/((1-x^4)*(1-x^6)*(1-x^9)*(1-x^12)).

Offset 0, canonical program `A029356.P12624820882491703426`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029356 (n : ℕ) : ℤ :=
  A029356.P12624820882491703426.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029356.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029362.P11804372412846034763

`A029229(n)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A029362.P11804372412846034763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A029229 n - a (n - 2)

end

end A029362.P11804372412846034763

noncomputable section

/-- A029362: Expansion of 1/((1-x^4)*(1-x^7)*(1-x^8)*(1-x^12)).

Offset 0, canonical program `A029362.P11804372412846034763`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029362 (n : ℕ) : ℤ :=
  A029362.P11804372412846034763.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029362.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029364.P18119640240115564070

`A029231(n)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A029364.P18119640240115564070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A029231 n - a (n - 2)

end

end A029364.P18119640240115564070

noncomputable section

/-- A029364: Expansion of 1/((1-x^4)*(1-x^7)*(1-x^9)*(1-x^11)).

Offset 0, canonical program `A029364.P18119640240115564070`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029364 (n : ℕ) : ℤ :=
  A029364.P18119640240115564070.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029364.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029389.P6952618262700460227

`A029288(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029389.P6952618262700460227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029288 n - a (n - 3)

end

end A029389.P6952618262700460227

noncomputable section

/-- A029389: Expansion of 1/((1-x^5)*(1-x^6)*(1-x^9)*(1-x^12)).

Offset 0, canonical program `A029389.P6952618262700460227`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029389 (n : ℕ) : ℤ :=
  A029389.P6952618262700460227.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029389.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029390.P9870324197793234391

`A029289(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029390.P9870324197793234391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029289 n - a (n - 3)

end

end A029390.P9870324197793234391

noncomputable section

/-- A029390: Expansion of 1/((1-x^5)*(1-x^6)*(1-x^10)*(1-x^11)).

Offset 0, canonical program `A029390.P9870324197793234391`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029390 (n : ℕ) : ℤ :=
  A029390.P9870324197793234391.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029390.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029391.P12825542684118861897

`A029290(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029391.P12825542684118861897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029290 n - a (n - 3)

end

end A029391.P12825542684118861897

noncomputable section

/-- A029391: Expansion of 1/((1-x^5)*(1-x^6)*(1-x^10)*(1-x^12)).

Offset 0, canonical program `A029391.P12825542684118861897`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029391 (n : ℕ) : ℤ :=
  A029391.P12825542684118861897.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029391.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029392.P14960122586233052703

`A029291(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029392.P14960122586233052703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029291 n - a (n - 3)

end

end A029392.P14960122586233052703

noncomputable section

/-- A029392: Expansion of 1/((1-x^5)*(1-x^6)*(1-x^11)*(1-x^12)).

Offset 0, canonical program `A029392.P14960122586233052703`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029392 (n : ℕ) : ℤ :=
  A029392.P14960122586233052703.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029392.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029396.P16962163078031394161

`A029207(n+5)-A029229(n+5)`
-/

namespace A029396.P16962163078031394161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029207 (n + 5) - A029229 (n + 5)

end

end A029396.P16962163078031394161

noncomputable section

/-- A029396: Expansion of 1/((1-x^5)*(1-x^7)*(1-x^8)*(1-x^12)).

Offset 0, canonical program `A029396.P16962163078031394161`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9995 terms. -/
def A029396 (n : ℕ) : ℤ :=
  A029396.P16962163078031394161.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9995 terms. -/
def A029396.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029398.P4533888177158712386

`A025913(n)+A029209(n)-A029231(n)`
-/

namespace A029398.P4533888177158712386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025913 n + (A029209 n - A029231 n)

end

end A029398.P4533888177158712386

noncomputable section

/-- A029398: Expansion of 1/((1-x^5)*(1-x^7)*(1-x^9)*(1-x^11)).

Offset 0, canonical program `A029398.P4533888177158712386`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029398 (n : ℕ) : ℤ :=
  A029398.P4533888177158712386.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029398.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029416.P8726267304708303081

`A029309(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029416.P8726267304708303081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029309 n - a (n - 3)

end

end A029416.P8726267304708303081

noncomputable section

/-- A029416: Expansion of 1/((1-x^6)*(1-x^7)*(1-x^8)*(1-x^12)).

Offset 0, canonical program `A029416.P8726267304708303081`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029416 (n : ℕ) : ℤ :=
  A029416.P8726267304708303081.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029416.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029417.P3771744636440757540

`A029310(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029417.P3771744636440757540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029310 n - a (n - 3)

end

end A029417.P3771744636440757540

noncomputable section

/-- A029417: Expansion of 1/((1-x^6)*(1-x^7)*(1-x^9)*(1-x^10)).

Offset 0, canonical program `A029417.P3771744636440757540`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029417 (n : ℕ) : ℤ :=
  A029417.P3771744636440757540.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029417.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029418.P10273884798273690927

`A029311(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029418.P10273884798273690927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029311 n - a (n - 3)

end

end A029418.P10273884798273690927

noncomputable section

/-- A029418: Expansion of 1/((1-x^6)*(1-x^7)*(1-x^9)*(1-x^11)).

Offset 0, canonical program `A029418.P10273884798273690927`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029418 (n : ℕ) : ℤ :=
  A029418.P10273884798273690927.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029418.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029419.P717126810226042508

`A029312(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029419.P717126810226042508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029312 n - a (n - 3)

end

end A029419.P717126810226042508

noncomputable section

/-- A029419: Expansion of 1/((1-x^6)*(1-x^7)*(1-x^9)*(1-x^12)).

Offset 0, canonical program `A029419.P717126810226042508`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029419 (n : ℕ) : ℤ :=
  A029419.P717126810226042508.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029419.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029423.P3269653636500518624

`A029316(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029423.P3269653636500518624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029316 n - a (n - 3)

end

end A029423.P3269653636500518624

noncomputable section

/-- A029423: Expansion of 1/((1-x^6)*(1-x^8)*(1-x^9)*(1-x^10)).

Offset 0, canonical program `A029423.P3269653636500518624`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029423 (n : ℕ) : ℤ :=
  A029423.P3269653636500518624.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029423.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029424.P4790873073052549497

`A029317(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A029424.P4790873073052549497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A029317 n - a (n - 3)

end

end A029424.P4790873073052549497

noncomputable section

/-- A029424: Expansion of 1/((1-x^6)*(1-x^8)*(1-x^9)*(1-x^11)).

Offset 0, canonical program `A029424.P4790873073052549497`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029424 (n : ℕ) : ℤ :=
  A029424.P4790873073052549497.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029424.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029435.P8450062844158075990

`A029124(n)+A029442(n)-A029128(n)`
-/

namespace A029435.P8450062844158075990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029124 n + (A029442 n - A029128 n)

end

end A029435.P8450062844158075990

noncomputable section

/-- A029435: Expansion of 1/((1-x^7)*(1-x^8)*(1-x^10)*(1-x^11)).

Offset 0, canonical program `A029435.P8450062844158075990`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029435 (n : ℕ) : ℤ :=
  A029435.P8450062844158075990.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029435.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029607.P1574991405031157313

`A029605(lt[2, A029605(n)])`
-/

namespace A029607.P1574991405031157313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029605 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A029607.P1574991405031157313

noncomputable section

/-- A029607: Even numbers in the (2,3)-Pascal triangle A029600 that are different from 2.

Offset 1, canonical program `A029607.P1574991405031157313`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9843 terms. -/
def A029607 (n : ℕ) : ℤ :=
  A029607.P1574991405031157313.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9843 terms. -/
def A029607.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029628.P6623095559692305680

`A034868(n)+2*A014462(n+1)`
-/

namespace A029628.P6623095559692305680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034868 n + 2 * A014462 (n + 1)

end

end A029628.P6623095559692305680

noncomputable section

/-- A029628: Numbers to left of central numbers of the (3,2)-Pascal triangle A029618.

Offset 0, canonical program `A029628.P6623095559692305680`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029628 (n : ℕ) : ℤ :=
  A029628.P6623095559692305680.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029628.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029644.P14451125049666601969

`2*A014462(n+1)-A034868(n)`
-/

namespace A029644.P14451125049666601969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014462 (n + 1) - A034868 n

end

end A029644.P14451125049666601969

noncomputable section

/-- A029644: Numbers to the left of the central numbers of the (1,2)-Pascal triangle A029635.

Offset 0, canonical program `A029644.P14451125049666601969`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029644 (n : ℕ) : ℤ :=
  A029644.P14451125049666601969.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029644.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029653.P15740320911286042854

`A028326(n)-A097805(n)`
-/

namespace A029653.P15740320911286042854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - A097805 n

end

end A029653.P15740320911286042854

noncomputable section

/-- A029653: Numbers in (2,1)-Pascal triangle (by row).

Offset 0, canonical program `A029653.P15740320911286042854`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029653 (n : ℕ) : ℤ :=
  A029653.P15740320911286042854.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029653.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029668.P4792847328152490897

`A029657(lt[A029624(n+1), A029624(n)])`
-/

namespace A029668.P4792847328152490897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029624 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029657 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A029668.P4792847328152490897

noncomputable section

/-- A029668: Odd numbers to the right of the central elements of the (2,1)-Pascal triangle A029653 that are different from 1.

Offset 0, canonical program `A029668.P4792847328152490897`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4535 terms. -/
def A029668 (n : ℕ) : ℤ :=
  A029668.P4792847328152490897.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4535 terms. -/
def A029668.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029709.P13486042084338906989

`eq[4, A001223(n+1)]+1`
-/

namespace A029709.P13486042084338906989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A029709.P13486042084338906989

noncomputable section

/-- A029709: Numbers k such that k-th and (k+1)-th primes differ by 4.

Offset 1, canonical program `A029709.P13486042084338906989`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5419 terms. -/
def A029709 (n : ℕ) : ℤ :=
  (A029709.P13486042084338906989.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5419 terms. -/
def A029709.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029714.P5145015103366028874

`∑[A007844(n)]`
-/

namespace A029714.P5145015103366028874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007844 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029714.P5145015103366028874

noncomputable section

/-- A029714: a(n) = Sum_{k divides 3^n} S(k), where S is the Kempner function A002034.

Offset 0, canonical program `A029714.P5145015103366028874`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029714 (n : ℕ) : ℤ :=
  A029714.P5145015103366028874.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A029714.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029742.P171420543975748930

`comp[A262037(n)]`
-/

namespace A029742.P171420543975748930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262037 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029742.P171420543975748930

noncomputable section

/-- A029742: Nonpalindromic numbers.

Offset 1, canonical program `A029742.P171420543975748930`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9802 terms. -/
def A029742 (n : ℕ) : ℤ :=
  (A029742.P171420543975748930.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9802 terms. -/
def A029742.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A029921.P10660007710439231407

`A085270(2*n)-A085270(n)`
-/

namespace A029921.P10660007710439231407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085270 (2 * n) - A085270 n

end

end A029921.P10660007710439231407

noncomputable section

/-- A029921: Convert n from miles to kilometers (km).

Offset 0, canonical program `A029921.P10660007710439231407`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A029921 (n : ℕ) : ℤ :=
  A029921.P10660007710439231407.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A029921.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030015.P10801111245574589850

`A007443(n)+a(n-1)` with `a(0)=1`
-/

namespace A030015.P10801111245574589850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007443 n + a (n - 1)

end

end A030015.P10801111245574589850

noncomputable section

/-- A030015: Binomial transform of {1, primes}.

Offset 0, canonical program `A030015.P10801111245574589850`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 323 terms. -/
def A030015 (n : ℕ) : ℤ :=
  A030015.P10801111245574589850.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 323 terms. -/
def A030015.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030016.P6509075704532904338

`A007442(n)-a(n-1)` with `a(0)=1`
-/

namespace A030016.P6509075704532904338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007442 n - a (n - 1)

end

end A030016.P6509075704532904338

noncomputable section

/-- A030016: Inverse binomial transform of {1, primes}.

Offset 0, canonical program `A030016.P6509075704532904338`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. -/
def A030016 (n : ℕ) : ℤ :=
  A030016.P6509075704532904338.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. -/
def A030016.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030230.P8215349480315688712

`lt[A349431(n+1), 0]+1`
-/

namespace A030230.P8215349480315688712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349431 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A030230.P8215349480315688712

noncomputable section

/-- A030230: Numbers that have an odd number of distinct prime divisors.

Offset 1, canonical program `A030230.P8215349480315688712`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030230 (n : ℕ) : ℤ :=
  (A030230.P8215349480315688712.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030230.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030433.P5160408850318071491

`10*A102700(n+1)+9`
-/

namespace A030433.P5160408850318071491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A102700 (n + 1) + 9

end

end A030433.P5160408850318071491

noncomputable section

/-- A030433: Primes of form 10*k + 9.

Offset 1, canonical program `A030433.P5160408850318071491`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A102700, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A030433 (n : ℕ) : ℤ :=
  A030433.P5160408850318071491.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A102700, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A030433.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A030513.P8588046594166789122

`eq[2, A307409(n+1)]+1`
-/

namespace A030513.P8588046594166789122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307409 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A030513.P8588046594166789122

noncomputable section

/-- A030513: Numbers with 4 divisors.

Offset 1, canonical program `A030513.P8588046594166789122`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030513 (n : ℕ) : ℤ :=
  (A030513.P8588046594166789122.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030513.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030633.P9556005496549386793

`(eq[7, A062799(n+1)]+1)²`
-/

namespace A030633.P9556005496549386793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062799 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A030633.P9556005496549386793

noncomputable section

/-- A030633: Numbers with 15 divisors.

Offset 1, canonical program `A030633.P9556005496549386793`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 763 terms. -/
def A030633 (n : ℕ) : ℤ :=
  (A030633.P9556005496549386793.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 763 terms. -/
def A030633.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030635.P15991584686606319559

`A179645(n+1)²`
-/

namespace A030635.P15991584686606319559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179645 (n + 1) ^ 2

end

end A030635.P15991584686606319559

noncomputable section

/-- A030635: Numbers with 17 divisors.

Offset 1, canonical program `A030635.P15991584686606319559`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030635 (n : ℕ) : ℤ :=
  A030635.P15991584686606319559.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030635.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030637.P81903294619043953

`A179665(n+1)²`
-/

namespace A030637.P81903294619043953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179665 (n + 1) ^ 2

end

end A030637.P81903294619043953

noncomputable section

/-- A030637: Numbers with 19 divisors.

Offset 1, canonical program `A030637.P81903294619043953`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030637 (n : ℕ) : ℤ :=
  A030637.P81903294619043953.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030637.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030640.P18319959155777590497

`(-1)^floor(n/2)*A026741(n+1)`
-/

namespace A030640.P18319959155777590497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * (A026741 (n + 1) : ℚ)

end

end A030640.P18319959155777590497

noncomputable section

/-- A030640: Discriminant of lattice A_n of determinant n+1.

Offset 0, canonical program `A030640.P18319959155777590497`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A030640 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A030640.P18319959155777590497.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A030640.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A030655.P11811847413903437405

`A001704(Δ[n²])`
-/

namespace A030655.P11811847413903437405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001704 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A030655.P11811847413903437405

noncomputable section

/-- A030655: Pair up the numbers.

Offset 1, canonical program `A030655.P11811847413903437405`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030655 (n : ℕ) : ℤ :=
  A030655.P11811847413903437405.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A030655.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A030662.P11997165729521447290

`A115112(n+1)+1`
-/

namespace A030662.P11997165729521447290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115112 (n + 1) + 1

end

end A030662.P11997165729521447290

noncomputable section

/-- A030662: Number of combinations of n things from 1 to n at a time, with repeats allowed.

Offset 1, canonical program `A030662.P11997165729521447290`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A030662 (n : ℕ) : ℤ :=
  A030662.P11997165729521447290.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A030662.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A031146.P1986594570432169506

`fo[A027870(n)]`
-/

namespace A031146.P1986594570432169506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027870 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A031146.P1986594570432169506

noncomputable section

/-- A031146: Exponent of the least power of 2 having exactly n zeros in its decimal representation.

Offset 0, canonical program `A031146.P1986594570432169506`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 641 terms. -/
def A031146 (n : ℕ) : ℤ :=
  (A031146.P1986594570432169506.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 641 terms. -/
def A031146.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031347.P16389186800142581980

`char[comp[A034048(n+1)]]*A051802(n)`
-/

namespace A031347.P16389186800142581980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034048 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A051802 n

end

end A031347.P16389186800142581980

noncomputable section

/-- A031347: Multiplicative digital root of n (keep multiplying digits of n until reaching a single digit).

Offset 0, canonical program `A031347.P16389186800142581980`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A031347 (n : ℕ) : ℤ :=
  A031347.P16389186800142581980.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A031347.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031359.P2951281356129990427

`A001615(2*n+1)`
-/

namespace A031359.P2951281356129990427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (2 * n + 1)

end

end A031359.P2951281356129990427

noncomputable section

/-- A031359: Bisection of A001615.

Offset 1, canonical program `A031359.P2951281356129990427`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A031359 (n : ℕ) : ℤ :=
  A031359.P2951281356129990427.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A031359.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A031367.P15709645054624701543

`(n+1)*A060280(n+1)`
-/

namespace A031367.P15709645054624701543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A060280 (n + 1)

end

end A031367.P15709645054624701543

noncomputable section

/-- A031367: Inflation orbit counts.

Offset 1, canonical program `A031367.P15709645054624701543`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A031367 (n : ℕ) : ℤ :=
  A031367.P15709645054624701543.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A031367.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A031439.P16291751954156180323

`A006530(a(n-1)²+1)` with `a(0)=1`
-/

namespace A031439.P16291751954156180323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006530 (a (n - 1) ^ 2 + 1).toNat

end

end A031439.P16291751954156180323

noncomputable section

/-- A031439: a(0) = 1, a(n) is the greatest prime factor of a(n-1)^2+1 for n > 0.

Offset 0, canonical program `A031439.P16291751954156180323`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A031439 (n : ℕ) : ℤ :=
  A031439.P16291751954156180323.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A031439.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A031448.P3285887168020942697

`∩[A072600(n+1), A089648(n+1)]`
-/

namespace A031448.P3285887168020942697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072600 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089648 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031448.P3285887168020942697

noncomputable section

/-- A031448: Numbers whose base-2 representation has one fewer 0's than 1's.

Offset 1, canonical program `A031448.P3285887168020942697`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1936 terms. -/
def A031448 (n : ℕ) : ℤ :=
  (A031448.P3285887168020942697.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1936 terms. -/
def A031448.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031452.P806854237752856273

`eq[A053735(n), A081604(n)]`
-/

namespace A031452.P806854237752856273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031452.P806854237752856273

noncomputable section

/-- A031452: Numbers whose base-3 representation has the same number of 0's as 2's.

Offset 1, canonical program `A031452.P806854237752856273`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1756 terms. -/
def A031452 (n : ℕ) : ℤ :=
  (A031452.P806854237752856273.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1756 terms. -/
def A031452.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031454.P1259300085302729579

`eq[A053735(n)+2, A081604(n)]`
-/

namespace A031454.P1259300085302729579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031454.P1259300085302729579

noncomputable section

/-- A031454: Numbers whose base-3 representation has 2 more 0's than 2's.

Offset 1, canonical program `A031454.P1259300085302729579`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1198 terms. -/
def A031454 (n : ℕ) : ℤ :=
  (A031454.P1259300085302729579.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1198 terms. -/
def A031454.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031455.P11485756920974938664

`eq[A053735(n)+3, A081604(n)]`
-/

namespace A031455.P11485756920974938664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031455.P11485756920974938664

noncomputable section

/-- A031455: Numbers whose base-3 representation has 3 more 0's than 2's.

Offset 1, canonical program `A031455.P11485756920974938664`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 740 terms. -/
def A031455 (n : ℕ) : ℤ :=
  (A031455.P11485756920974938664.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 740 terms. -/
def A031455.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031457.P3503844430823756382

`eq[A081604(n)+1, A053735(n)]`
-/

namespace A031457.P3503844430823756382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031457.P3503844430823756382

noncomputable section

/-- A031457: Numbers whose base-3 representation has one fewer 0 than 2's.

Offset 1, canonical program `A031457.P3503844430823756382`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1604 terms. -/
def A031457 (n : ℕ) : ℤ :=
  (A031457.P3503844430823756382.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1604 terms. -/
def A031457.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031458.P4865628708223611302

`eq[A081604(n)+2, A053735(n)]`
-/

namespace A031458.P4865628708223611302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031458.P4865628708223611302

noncomputable section

/-- A031458: Numbers whose base-3 representation has 2 fewer 0's than 2's.

Offset 1, canonical program `A031458.P4865628708223611302`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1210 terms. -/
def A031458 (n : ℕ) : ℤ :=
  (A031458.P4865628708223611302.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1210 terms. -/
def A031458.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031459.P7164562208403630870

`eq[A081604(n)+3, A053735(n)]`
-/

namespace A031459.P7164562208403630870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031459.P7164562208403630870

noncomputable section

/-- A031459: Numbers whose base-3 representation has 3 fewer 0's than 2's.

Offset 1, canonical program `A031459.P7164562208403630870`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 749 terms. -/
def A031459 (n : ℕ) : ℤ :=
  (A031459.P7164562208403630870.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 749 terms. -/
def A031459.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031462.P2223033496409481425

`∪[A031444(n+1), A031445(n+1)]`
-/

namespace A031462.P2223033496409481425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031445 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031462.P2223033496409481425

noncomputable section

/-- A031462: Numbers whose base-4 representation has one more 0 than 3's.

Offset 1, canonical program `A031462.P2223033496409481425`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A031462 (n : ℕ) : ℤ :=
  (A031462.P2223033496409481425.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A031462.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031466.P5427241902019165645

`∪[A031449(n+1), A031450(n+1)]`
-/

namespace A031466.P5427241902019165645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031466.P5427241902019165645

noncomputable section

/-- A031466: Numbers whose base-4 representation has one fewer 0 than 3's.

Offset 1, canonical program `A031466.P5427241902019165645`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A031466 (n : ℕ) : ℤ :=
  (A031466.P5427241902019165645.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A031466.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031467.P1411473748757651581

`eq[A000120(n), A070939(A000267(n))+1]`
-/

namespace A031467.P1411473748757651581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A000267 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031467.P1411473748757651581

noncomputable section

/-- A031467: Numbers whose base-4 representation has 2 fewer 0's than 3's.

Offset 1, canonical program `A031467.P1411473748757651581`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1200 terms. -/
def A031467 (n : ℕ) : ℤ :=
  (A031467.P1411473748757651581.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1200 terms. -/
def A031467.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A031948.P11177612134455942008

`eq[A290825(n)+A088917(n), A189820(n+1)]`
-/

namespace A031948.P11177612134455942008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290825 n + A088917 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189820 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031948.P11177612134455942008

noncomputable section

/-- A031948: Numbers with exactly two distinct base-3 digits.

Offset 1, canonical program `A031948.P11177612134455942008`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1274 terms. -/
def A031948 (n : ℕ) : ℤ :=
  (A031948.P11177612134455942008.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1274 terms. -/
def A031948.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A032033.P1330840140091600443

`∑{#}[n, A131689(C(n+1, 2)+#)*3^#]`
-/

namespace A032033.P1330840140091600443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A131689 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A032033.P1330840140091600443

noncomputable section

/-- A032033: Stirling transform of A032031.

Offset 0, canonical program `A032033.P1330840140091600443`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A032033 (n : ℕ) : ℤ :=
  A032033.P1330840140091600443.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A032033.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A032106.P17796953684831043289

`A182027(2*n+1)-A007123(n+1)`
-/

namespace A032106.P17796953684831043289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182027 (2 * n + 1) - A007123 (n + 1)

end

end A032106.P17796953684831043289

noncomputable section

/-- A032106: Number of reversible strings with n black beads and n-1 white beads. String is not palindromic.

Offset 1, canonical program `A032106.P17796953684831043289`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A032106 (n : ℕ) : ℤ :=
  A032106.P17796953684831043289.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. -/
def A032106.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A032170.P14058468955918342833

`1/(n+1)*∑{d}[n+1, A008683((n+1)/#)*A004146(#)]`
-/

namespace A032170.P14058468955918342833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A004146 d : ℤ) : ℚ)

end

end A032170.P14058468955918342833

noncomputable section

/-- A032170: "CHK" (necklace, identity, unlabeled) transform of 1, 2, 3, 4, ...

Offset 1, canonical program `A032170.P14058468955918342833`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A032170 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A032170.P14058468955918342833.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A032170.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A032180.P12612180409227209886

`120*A000770(n+6)`
-/

namespace A032180.P12612180409227209886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  120 * A000770 (n + 6)

end

end A032180.P12612180409227209886

noncomputable section

/-- A032180: Number of ways to partition n labeled elements into 6 pie slices.

Offset 6, canonical program `A032180.P12612180409227209886`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000770, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A032180 (n : ℕ) : ℤ :=
  A032180.P12612180409227209886.a (n - 6)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000770, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A032180.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A032191.P8589819175621279169

`2*A005513(n+6)-A058187(n)`
-/

namespace A032191.P8589819175621279169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005513 (n + 6) - A058187 n

end

end A032191.P8589819175621279169

noncomputable section

/-- A032191: Number of necklaces with 6 black beads and n-6 white beads.

Offset 6, canonical program `A032191.P8589819175621279169`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A032191 (n : ℕ) : ℤ :=
  A032191.P8589819175621279169.a (n - 6)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A032191.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A032248.P16342002770774418228

`A032280(n+10)-A058187(n+3)`
-/

namespace A032248.P16342002770774418228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032280 (n + 10) - A058187 (n + 3)

end

end A032248.P16342002770774418228

noncomputable section

/-- A032248: "DHK[ 7 ]" (bracelet, identity, unlabeled, 7 parts) transform of 1,1,1,1,...

Offset 10, canonical program `A032248.P16342002770774418228`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9997 terms. -/
def A032248 (n : ℕ) : ℤ :=
  A032248.P16342002770774418228.a (n - 10)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9997 terms. -/
def A032248.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A032514.P12637807258768531833

`∑[A100196(n+1)]-A100196(n+1)`
-/

namespace A032514.P12637807258768531833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A100196 (n + 1)

end

end A032514.P12637807258768531833

noncomputable section

/-- A032514: Sum of the integer part of 3/2-th roots of integers less than n.

Offset 0, canonical program `A032514.P12637807258768531833`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A032514 (n : ℕ) : ℤ :=
  A032514.P12637807258768531833.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A032514.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A032532.P5515615733425822167

`floor(A007088(n+1)/(n+1))`
-/

namespace A032532.P5515615733425822167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007088 (n + 1) : ℚ) / (n + 1 : ℚ)⌋

end

end A032532.P5515615733425822167

noncomputable section

/-- A032532: Integer part of decimal 'base-2 looking' numbers divided by their actual base-2 values (denominator of a(n) is n, numerator is n written in binary but read in decimal).

Offset 1, canonical program `A032532.P5515615733425822167`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A032532 (n : ℕ) : ℤ :=
  A032532.P5515615733425822167.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A032532.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A032539.P16837538316627881090

`floor(A007090(n+1)/(n+1))`
-/

namespace A032539.P16837538316627881090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007090 (n + 1) : ℚ) / (n + 1 : ℚ)⌋

end

end A032539.P16837538316627881090

noncomputable section

/-- A032539: Integer part of decimal 'base-4 looking' numbers divided by their actual base-4 values.

Offset 1, canonical program `A032539.P16837538316627881090`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A032539 (n : ℕ) : ℤ :=
  A032539.P16837538316627881090.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007090, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A032539.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A032542.P17277057627315213532

`floor(A007091(n+1)/(n+1))`
-/

namespace A032542.P17277057627315213532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007091 (n + 1) : ℚ) / (n + 1 : ℚ)⌋

end

end A032542.P17277057627315213532

noncomputable section

/-- A032542: Integer part of decimal 'base-5 looking' numbers divided by their actual base-5 values.

Offset 1, canonical program `A032542.P17277057627315213532`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A032542 (n : ℕ) : ℤ :=
  A032542.P17277057627315213532.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007091, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A032542.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A032741.P7902726259890016945

`∑{#}[floor(n/2)-1, A051731(C(n-(#+1), 2)+#+1)]`
-/

namespace A032741.P7902726259890016945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A051731 (Nat.choose ((n : ℤ) - (k + 1 : ℤ)).toNat 2 + (k + 1))

end

end A032741.P7902726259890016945

noncomputable section

/-- A032741: a(0) = 0; for n > 0, a(n) = number of proper divisors of n (divisors of n which are less than n).

Offset 0, canonical program `A032741.P7902726259890016945`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A032741 (n : ℕ) : ℤ :=
  A032741.P7902726259890016945.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A032741.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A032806.P2672007532015605864

`floor(A147993(2+n)/2)`
-/

namespace A032806.P2672007532015605864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A147993 (2 + n) : ℚ) / 2⌋

end

end A032806.P2672007532015605864

noncomputable section

/-- A032806: Numbers whose set of base-6 digits is {2,3}.

Offset 1, canonical program `A032806.P2672007532015605864`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A032806 (n : ℕ) : ℤ :=
  A032806.P2672007532015605864.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. -/
def A032806.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A033052.P18311306593688986534

`A000695(A000695(n))`
-/

namespace A033052.P18311306593688986534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (A000695 n).toNat

end

end A033052.P18311306593688986534

noncomputable section

/-- A033052: a(1) = 1, a(2n) = 16a(n), a(2n+1) = a(2n)+1.

Offset 0, canonical program `A033052.P18311306593688986534`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033052 (n : ℕ) : ℤ :=
  A033052.P18311306593688986534.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033052.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A033160.P2108927126976659446

`1+A004793(1+n)`
-/

namespace A033160.P2108927126976659446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A004793 (1 + n)

end

end A033160.P2108927126976659446

noncomputable section

/-- A033160: Begins with (2, 4); avoids 3-term arithmetic progressions.

Offset 1, canonical program `A033160.P2108927126976659446`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033160 (n : ℕ) : ℤ :=
  A033160.P2108927126976659446.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033160.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A033196.P14820134467086878798

`(n+1)²*A001615(n+1)`
-/

namespace A033196.P14820134467086878798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A001615 (n + 1)

end

end A033196.P14820134467086878798

noncomputable section

/-- A033196: a(n) = n^3 * Product_{p|n, p prime} (1 + 1/p).

Offset 1, canonical program `A033196.P14820134467086878798`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033196 (n : ℕ) : ℤ :=
  A033196.P14820134467086878798.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033196.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A033272.P13508540407970114624

`A001227(n+1)-A005087(n+1)`
-/

namespace A033272.P13508540407970114624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) - A005087 (n + 1)

end

end A033272.P13508540407970114624

noncomputable section

/-- A033272: Number of odd nonprimes dividing n.

Offset 1, canonical program `A033272.P13508540407970114624`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033272 (n : ℕ) : ℤ :=
  A033272.P13508540407970114624.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033272.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A033282.P16262282567658621791

`A086810(comp[∑[n]])`
-/

namespace A033282.P16262282567658621791
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A033282.P16262282567658621791

noncomputable section

/-- A033282: Triangle read by rows: T(n, k) is the number of diagonal dissections of a convex n-gon into k+1 regions.

Offset 3, canonical program `A033282.P16262282567658621791`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9408 terms. -/
def A033282 (n : ℕ) : ℤ :=
  A033282.P16262282567658621791.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9408 terms. -/
def A033282.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A033287.P5066765549217672205

`A062357(n+1)+A001043(n+1)`
-/

namespace A033287.P5066765549217672205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062357 (n + 1) + A001043 (n + 1)

end

end A033287.P5066765549217672205

noncomputable section

/-- A033287: First differences of A033286.

Offset 0, canonical program `A033287.P5066765549217672205`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033287 (n : ℕ) : ℤ :=
  A033287.P5066765549217672205.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033287.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A033291.P13916502541116241249

`(1-A001840(A003056(n))+n)*∑[A010054(n)]`
-/

namespace A033291.P13916502541116241249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A001840 (A003056 n).toNat + (n : ℤ)) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A033291.P13916502541116241249

noncomputable section

/-- A033291: A Connell-like sequence: take the first multiple of 1, the next 2 multiples of 2, the next 3 multiples of 3, etc.

Offset 1, canonical program `A033291.P13916502541116241249`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033291 (n : ℕ) : ℤ :=
  A033291.P13916502541116241249.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033291.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A033452.P9141642302586145014

`A005493(n)-A000110(n+1)`
-/

namespace A033452.P9141642302586145014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005493 n - A000110 (n + 1)

end

end A033452.P9141642302586145014

noncomputable section

/-- A033452: "STIRLING" transform of squares A000290.

Offset 0, canonical program `A033452.P9141642302586145014`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033452 (n : ℕ) : ℤ :=
  A033452.P9141642302586145014.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033452.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A033550.P16297927663788686382

`A005248(n)-n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A033550.P16297927663788686382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005248 n - (n : ℤ)

end

end A033550.P16297927663788686382

noncomputable section

/-- A033550: a(n) = A005248(n) - n.

Offset 0, canonical program `A033550.P16297927663788686382`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A005248(n)-n` (program `A033550.P16297927663788686382`, by `A033550.P16297927663788686382.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A033550 (n : ℕ) : ℤ :=
  A033550.P16297927663788686382.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A005248(n)-n` (program `A033550.P16297927663788686382`, by `A033550.P16297927663788686382.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A033550.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A033556.P684147723551993026

`2*a(n-1)-A151799(a(n-1))` with `a(0)=3`
-/

namespace A033556.P684147723551993026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  2 * a (n - 1) - A151799 (a (n - 1)).toNat

end

end A033556.P684147723551993026

noncomputable section

/-- A033556: a(n+1) = 2a(n) - {largest prime < a(n)}.

Offset 0, canonical program `A033556.P684147723551993026`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033556 (n : ℕ) : ℤ :=
  A033556.P684147723551993026.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033556.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A033557.P10567782228687270932

`2*(n+3)-A151799(n+3)`
-/

namespace A033557.P10567782228687270932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 3) : ℤ) - A151799 (n + 3)

end

end A033557.P10567782228687270932

noncomputable section

/-- A033557: 2n - {largest prime < n}.

Offset 3, canonical program `A033557.P10567782228687270932`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033557 (n : ℕ) : ℤ :=
  A033557.P10567782228687270932.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033557.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A033683.P11546619599251774441

`A033684(n)*A000035(n)`
-/

namespace A033683.P11546619599251774441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033684 n * A000035 n

end

end A033683.P11546619599251774441

noncomputable section

/-- A033683: a(n) = 1 if n is an odd square not divisible by 3, otherwise 0.

Offset 0, canonical program `A033683.P11546619599251774441`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033683 (n : ℕ) : ℤ :=
  A033683.P11546619599251774441.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033683.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A033686.P10800342706131622131

`A144615(n)/3`
-/

namespace A033686.P10800342706131622131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144615 n : ℚ) / 3

end

end A033686.P10800342706131622131

noncomputable section

/-- A033686: One-ninth of theta series of A2[hole]^2.

Offset 0, canonical program `A033686.P10800342706131622131`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033686 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A033686.P10800342706131622131.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033686.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A033687.P2538927358754509175

`A002324(3*n+1)`
-/

namespace A033687.P2538927358754509175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002324 (3 * n + 1)

end

end A033687.P2538927358754509175

noncomputable section

/-- A033687: Theta series of hexagonal lattice A_2 with respect to deep hole divided by 3.

Offset 0, canonical program `A033687.P2538927358754509175`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002324, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033687 (n : ℕ) : ℤ :=
  A033687.P2538927358754509175.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002324, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033687.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A033690.P6937920065126332039

`A242042(3*n+4)/9`
-/

namespace A033690.P6937920065126332039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A242042 (3 * n + 4) : ℚ) / 9

end

end A033690.P6937920065126332039

noncomputable section

/-- A033690: Theta series of A2[hole]^4.

Offset 0, canonical program `A033690.P6937920065126332039`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3333 terms. -/
def A033690 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A033690.P6937920065126332039.a n)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3333 terms. -/
def A033690.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A033761.P11731263425258369509

`A027414(8*n+3)`
-/

namespace A033761.P11731263425258369509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027414 (8 * n + 3)

end

end A033761.P11731263425258369509

noncomputable section

/-- A033761: Product t2(q^d); d | 2, where t2 = theta2(q)/(2*q^(1/4)).

Offset 0, canonical program `A033761.P11731263425258369509`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A027414, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033761 (n : ℕ) : ℤ :=
  A033761.P11731263425258369509.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A027414, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033761.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A033762.P13282187029160693838

`A122860(2*n+1)`
-/

namespace A033762.P13282187029160693838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122860 (2 * n + 1)

end

end A033762.P13282187029160693838

noncomputable section

/-- A033762: Product t2(q^d); d | 3, where t2 = theta2(q) / (2 * q^(1/4)).

Offset 0, canonical program `A033762.P13282187029160693838`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A122860, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033762 (n : ℕ) : ℤ :=
  A033762.P13282187029160693838.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A122860, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033762.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A033876.P16870416633292688167

`A037965(n+2)-A001700(n)`
-/

namespace A033876.P16870416633292688167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037965 (n + 2) - A001700 n

end

end A033876.P16870416633292688167

noncomputable section

/-- A033876: Expansion of 1/(2*x) * (1/(1-4*x)^(3/2)-1).

Offset 0, canonical program `A033876.P16870416633292688167`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A037965, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033876 (n : ℕ) : ℤ :=
  A033876.P16870416633292688167.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A037965, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A033876.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A033880.P6005875780263802708

`A001065(n+1)-(n+1)`
-/

namespace A033880.P6005875780263802708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) - (n + 1 : ℤ)

end

end A033880.P6005875780263802708

noncomputable section

/-- A033880: Abundance of n, or (sum of divisors of n) - 2n.

Offset 1, canonical program `A033880.P6005875780263802708`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033880 (n : ℕ) : ℤ :=
  A033880.P6005875780263802708.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A033880.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A033883.P11300718746933929236

`A033879(A263837(n+1))`
-/

namespace A033883.P11300718746933929236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (A263837 (n + 1)).toNat

end

end A033883.P11300718746933929236

noncomputable section

/-- A033883: Deficiency of the deficient or perfect numbers: m = 2n - sigma(n) for n such that m >= 0.

Offset 0, canonical program `A033883.P11300718746933929236`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033883 (n : ℕ) : ℤ :=
  A033883.P11300718746933929236.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033883.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A033884.P16257374419129456862

`A033879(A005100(1+n))`
-/

namespace A033884.P16257374419129456862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (A005100 (1 + n)).toNat

end

end A033884.P16257374419129456862

noncomputable section

/-- A033884: Deficiency of n-th deficient number: 2k - sigma(k) for k such that this is > 0.

Offset 1, canonical program `A033884.P16257374419129456862`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033884 (n : ℕ) : ℤ :=
  A033884.P16257374419129456862.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A033884.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034036.P14254914892029226017

`comp[A034035(1+n)]`
-/

namespace A034036.P14254914892029226017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034035 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A034036.P14254914892029226017

noncomputable section

/-- A034036: Numbers of the form (x^2+xy+2y^2 with x>=0, y>=0).

Offset 1, canonical program `A034036.P14254914892029226017`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3052 terms. -/
def A034036 (n : ℕ) : ℤ :=
  (A034036.P14254914892029226017.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3052 terms. -/
def A034036.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034046.P11465442410285165208

`record[A105570(A047518(n+1)+7)]`
-/

namespace A034046.P11465442410285165208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A047518 (n + 1) + 7).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A034046.P11465442410285165208

noncomputable section

/-- A034046: Numbers that are both primitively and imprimitively represented by x^2+y^2+z^2.

Offset 1, canonical program `A034046.P11465442410285165208`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1897 terms. -/
def A034046 (n : ℕ) : ℤ :=
  A034046.P11465442410285165208.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1897 terms. -/
def A034046.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034096.P8391659666020544807

`lt[9, A091453(n)]`
-/

namespace A034096.P8391659666020544807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091453 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A034096.P8391659666020544807

noncomputable section

/-- A034096: Fractional part of square root of n starts with digit 0 (squares excluded).

Offset 1, canonical program `A034096.P8391659666020544807`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 970 terms. -/
def A034096 (n : ℕ) : ℤ :=
  (A034096.P8391659666020544807.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 970 terms. -/
def A034096.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034097.P4458000576878132596

`eq[1, A023961(n+1)]+1`
-/

namespace A034097.P4458000576878132596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023961 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034097.P4458000576878132596

noncomputable section

/-- A034097: Fractional part of square root of a(n) starts with digit 1.

Offset 1, canonical program `A034097.P4458000576878132596`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 990 terms. -/
def A034097 (n : ℕ) : ℤ :=
  (A034097.P4458000576878132596.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 990 terms. -/
def A034097.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034100.P14856790414300655202

`eq[4, A023961(n+1)]+1`
-/

namespace A034100.P14856790414300655202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023961 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034100.P14856790414300655202

noncomputable section

/-- A034100: Fractional part of square root of a(n) starts with digit 4.

Offset 1, canonical program `A034100.P14856790414300655202`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1030 terms. -/
def A034100 (n : ℕ) : ℤ :=
  (A034100.P14856790414300655202.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1030 terms. -/
def A034100.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034101.P14672097297852077103

`eq[5, A023961(n+1)]+1`
-/

namespace A034101.P14672097297852077103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023961 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034101.P14672097297852077103

noncomputable section

/-- A034101: Numbers whose fractional part of square root starts with digit 5.

Offset 1, canonical program `A034101.P14672097297852077103`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 970 terms. -/
def A034101 (n : ℕ) : ℤ :=
  (A034101.P14672097297852077103.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 970 terms. -/
def A034101.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034103.P13525611423669296742

`A153152(eq[7, A023961(n+1)])`
-/

namespace A034103.P13525611423669296742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A034103.P13525611423669296742

noncomputable section

/-- A034103: Fractional part of square root of a(n) starts with digit 7.

Offset 1, canonical program `A034103.P13525611423669296742`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1010 terms. -/
def A034103 (n : ℕ) : ℤ :=
  A034103.P13525611423669296742.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1010 terms. -/
def A034103.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034105.P4830823344881872781

`eq[9, A023961(A028310(n))]`
-/

namespace A034105.P4830823344881872781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023961 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A034105.P4830823344881872781

noncomputable section

/-- A034105: Numbers n such that fractional part of square root of n starts with digit 9.

Offset 1, canonical program `A034105.P4830823344881872781`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 950 terms. -/
def A034105 (n : ℕ) : ℤ :=
  (A034105.P4830823344881872781.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 950 terms. -/
def A034105.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034116.P10121614997286246648

`eq[A010057(n), A023962(A028310(n))]`
-/

namespace A034116.P10121614997286246648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A034116.P10121614997286246648

noncomputable section

/-- A034116: Fractional part of cube root of a(n) starts with digit 0 (cubes excluded).

Offset 1, canonical program `A034116.P10121614997286246648`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 988 terms. -/
def A034116 (n : ℕ) : ℤ :=
  (A034116.P10121614997286246648.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 988 terms. -/
def A034116.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034117.P5906547258211583866

`eq[1, A023962(n+1)]+1`
-/

namespace A034117.P5906547258211583866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034117.P5906547258211583866

noncomputable section

/-- A034117: Fractional part of cube root of a(n) starts with digit 1.

Offset 1, canonical program `A034117.P5906547258211583866`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1015 terms. -/
def A034117 (n : ℕ) : ℤ :=
  (A034117.P5906547258211583866.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1015 terms. -/
def A034117.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034118.P6320064680366215771

`eq[2, A023962(n+1)]+1`
-/

namespace A034118.P6320064680366215771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034118.P6320064680366215771

noncomputable section

/-- A034118: Fractional part of cube root of a(n) starts with digit 2.

Offset 1, canonical program `A034118.P6320064680366215771`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1029 terms. -/
def A034118 (n : ℕ) : ℤ :=
  (A034118.P6320064680366215771.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1029 terms. -/
def A034118.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034119.P16253224531342429159

`eq[3, A023962(n+1)]+1`
-/

namespace A034119.P16253224531342429159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034119.P16253224531342429159

noncomputable section

/-- A034119: Fractional part of cube root of a(n) starts with digit 3.

Offset 1, canonical program `A034119.P16253224531342429159`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1043 terms. -/
def A034119 (n : ℕ) : ℤ :=
  (A034119.P16253224531342429159.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1043 terms. -/
def A034119.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034120.P11182899447975063192

`eq[4, A023962(n+2)]+2`
-/

namespace A034120.P11182899447975063192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A034120.P11182899447975063192

noncomputable section

/-- A034120: Fractional part of cube root of a(n) starts with digit 4.

Offset 1, canonical program `A034120.P11182899447975063192`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1057 terms. -/
def A034120 (n : ℕ) : ℤ :=
  (A034120.P11182899447975063192.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1057 terms. -/
def A034120.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034121.P11511500395363921303

`eq[5, A023962(n+1)]+1`
-/

namespace A034121.P11511500395363921303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034121.P11511500395363921303

noncomputable section

/-- A034121: Fractional part of cube root of a(n) starts with digit 5.

Offset 1, canonical program `A034121.P11511500395363921303`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 994 terms. -/
def A034121 (n : ℕ) : ℤ :=
  (A034121.P11511500395363921303.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 994 terms. -/
def A034121.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034122.P303215718965264971

`eq[6, A023962(n+1)]+1`
-/

namespace A034122.P303215718965264971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034122.P303215718965264971

noncomputable section

/-- A034122: Fractional part of cube root of a(n) starts with digit 6.

Offset 1, canonical program `A034122.P303215718965264971`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 945 terms. -/
def A034122 (n : ℕ) : ℤ :=
  (A034122.P303215718965264971.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 945 terms. -/
def A034122.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034123.P4075099621232858078

`1+eq[7, A023962(n+1)]`
-/

namespace A034123.P4075099621232858078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A034123.P4075099621232858078

noncomputable section

/-- A034123: Fractional part of cube root of a(n) starts with digit 7.

Offset 1, canonical program `A034123.P4075099621232858078`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 959 terms. -/
def A034123 (n : ℕ) : ℤ :=
  (A034123.P4075099621232858078.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 959 terms. -/
def A034123.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034124.P8066930743423646155

`eq[8, A023962(n+1)]+1`
-/

namespace A034124.P8066930743423646155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034124.P8066930743423646155

noncomputable section

/-- A034124: Numbers whose fractional part of the cube root starts with digit 8.

Offset 1, canonical program `A034124.P8066930743423646155`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 973 terms. -/
def A034124 (n : ℕ) : ℤ :=
  (A034124.P8066930743423646155.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 973 terms. -/
def A034124.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034125.P3477155785435770857

`eq[9, A023962(n+1)]+1`
-/

namespace A034125.P3477155785435770857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A034125.P3477155785435770857

noncomputable section

/-- A034125: Decimal part of cube root of n starts with digit 9.

Offset 1, canonical program `A034125.P3477155785435770857`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 976 terms. -/
def A034125 (n : ℕ) : ℤ :=
  (A034125.P3477155785435770857.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 976 terms. -/
def A034125.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034171.P1417526229685814813

`3^n*A007559(n+1)/(n+1)!`
-/

namespace A034171.P1417526229685814813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ n : ℤ) * A007559 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A034171.P1417526229685814813

noncomputable section

/-- A034171: Related to triple factorial numbers A007559(n+1).

Offset 0, canonical program `A034171.P1417526229685814813`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034171 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034171.P1417526229685814813.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034171.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034255.P14841491291436745282

`4^n*A007696(n+1)/(n+1)!`
-/

namespace A034255.P14841491291436745282
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 ^ n : ℤ) * A007696 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A034255.P14841491291436745282

noncomputable section

/-- A034255: Related to quartic factorial numbers A007696.

Offset 1, canonical program `A034255.P14841491291436745282`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034255 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034255.P14841491291436745282.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034255.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034385.P9156329250685502196

`4^n/n!*A007696(n)`
-/

namespace A034385.P9156329250685502196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℚ) / (Nat.factorial n : ℚ) * (A007696 n : ℚ)

end

end A034385.P9156329250685502196

noncomputable section

/-- A034385: Expansion of (1-16*x)^(-1/4), related to quartic factorial numbers.

Offset 0, canonical program `A034385.P9156329250685502196`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034385 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034385.P9156329250685502196.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034385.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034602.P9526103643021856479

`A263882(n+3)/A000040(n+3)`
-/

namespace A034602.P9526103643021856479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A263882 (n + 3) : ℚ) / (A000040 (n + 3) : ℚ)

end

end A034602.P9526103643021856479

noncomputable section

/-- A034602: Wolstenholme quotient W_p = (binomial(2p-1,p) - 1)/p^3 for prime p=A000040(n).

Offset 3, canonical program `A034602.P9526103643021856479`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034602 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034602.P9526103643021856479.a (n - 3))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034602.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034678.P2173923683494407018

`∑{d}[n+1, A065827(#)*A334657((n+1)/#)]`
-/

namespace A034678.P2173923683494407018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A065827 d * A334657 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A034678.P2173923683494407018

noncomputable section

/-- A034678: Sum of fourth powers of unitary divisors.

Offset 1, canonical program `A034678.P2173923683494407018`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034678 (n : ℕ) : ℤ :=
  A034678.P2173923683494407018.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034678.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034697.P8400493548064659538

`a(∏{p}[n, #]-A032742(∏{p}[n, #]))+1` with `a(0)=1, a(1)=1`
-/

namespace A034697.P8400493548064659538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) - A032742 (∏ p ∈ Nat.primeFactors (f2 n), p)).toNat + 1

end

end A034697.P8400493548064659538

noncomputable section

/-- A034697: a(1)=1, a(n)= 1 + Sum a(p), p prime, p | n-1.

Offset 1, canonical program `A034697.P8400493548064659538`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034697 (n : ℕ) : ℤ :=
  (A034697.P8400493548064659538.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034697.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034713.P16177796597939523709

`4*A034733(n+1)`
-/

namespace A034713.P16177796597939523709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A034733 (n + 1)

end

end A034713.P16177796597939523709

noncomputable section

/-- A034713: Dirichlet convolution of powers of 2 (2,4,8,...) with themselves.

Offset 1, canonical program `A034713.P16177796597939523709`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A034733, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A034713 (n : ℕ) : ℤ :=
  A034713.P16177796597939523709.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A034733, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A034713.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A034729.P14831145742905992677

`1/2*A055895(n+1)`
-/

namespace A034729.P14831145742905992677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A055895 (n + 1) : ℚ)

end

end A034729.P14831145742905992677

noncomputable section

/-- A034729: a(n) = Sum_{ k, k|n } 2^(k-1).

Offset 1, canonical program `A034729.P14831145742905992677`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055895, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A034729 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034729.P14831145742905992677.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055895, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A034729.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A034741.P4749384178526345619

`∑{d}[n+1, A034754(#)*A055615((n+1)/#)]`
-/

namespace A034741.P4749384178526345619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034754 d * A055615 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A034741.P4749384178526345619

noncomputable section

/-- A034741: Dirichlet convolution of mu(n) with 3^(n-1).

Offset 1, canonical program `A034741.P4749384178526345619`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A034741 (n : ℕ) : ℤ :=
  A034741.P4749384178526345619.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. -/
def A034741.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034749.P16979121441155564528

`∑{d}[n+1, A007436(#)*A034731((n+1)/#)]`
-/

namespace A034749.P16979121441155564528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007436 d * A034731 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A034749.P16979121441155564528

noncomputable section

/-- A034749: Dirichlet convolution of Fibonacci numbers with Catalan numbers.

Offset 1, canonical program `A034749.P16979121441155564528`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A034749 (n : ℕ) : ℤ :=
  A034749.P16979121441155564528.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A034749.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034761.P7021873278512007717

`∑{d}[n+1, #*A007429((n+1)/#)]`
-/

namespace A034761.P7021873278512007717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A007429 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A034761.P7021873278512007717

noncomputable section

/-- A034761: Dirichlet convolution of sigma(n) with itself.

Offset 1, canonical program `A034761.P7021873278512007717`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034761 (n : ℕ) : ℤ :=
  A034761.P7021873278512007717.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034761.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034764.P3490427444608940755

`∑{d}[n+1, #*A034731((n+1)/#)]`
-/

namespace A034764.P3490427444608940755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A034731 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A034764.P3490427444608940755

noncomputable section

/-- A034764: Dirichlet convolution of sigma(n) with Catalan numbers.

Offset 1, canonical program `A034764.P3490427444608940755`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A034764 (n : ℕ) : ℤ :=
  A034764.P3490427444608940755.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A034764.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034766.P9231521320511394635

`∑{d}[n+1, #*A034742((n+1)/#)]`
-/

namespace A034766.P9231521320511394635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A034742 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A034766.P9231521320511394635

noncomputable section

/-- A034766: Dirichlet convolution of phi(n) with Catalan numbers.

Offset 1, canonical program `A034766.P9231521320511394635`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A034766 (n : ℕ) : ℤ :=
  A034766.P9231521320511394635.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A034766.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034768.P13889137241695126334

`∑{d}[n+1, A034731(#)*A034742((n+1)/#)]`
-/

namespace A034768.P13889137241695126334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034731 d * A034742 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A034768.P13889137241695126334

noncomputable section

/-- A034768: Dirichlet convolution of Catalan numbers with themselves.

Offset 1, canonical program `A034768.P13889137241695126334`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A034768 (n : ℕ) : ℤ :=
  A034768.P13889137241695126334.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. -/
def A034768.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034774.P12219374095223123193

`∑{d}[n+1, A034731(#)]`
-/

namespace A034774.P12219374095223123193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034731 d

end

end A034774.P12219374095223123193

noncomputable section

/-- A034774: Dirichlet convolution of d(n) (# of divisors) with Catalan numbers.

Offset 1, canonical program `A034774.P12219374095223123193`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A034774 (n : ℕ) : ℤ :=
  A034774.P12219374095223123193.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. -/
def A034774.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034784.P9791422119006832211

`lt[A010051(n+1), A101264(n)]`
-/

namespace A034784.P9791422119006832211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A034784.P9791422119006832211

noncomputable section

/-- A034784: Numbers n such that A034693(n) = 2.

Offset 1, canonical program `A034784.P9791422119006832211`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8919 terms. -/
def A034784 (n : ℕ) : ℤ :=
  (A034784.P9791422119006832211.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8919 terms. -/
def A034784.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034789.P11216477740927886556

`6^n*A008542(n+1)/(n+1)!`
-/

namespace A034789.P11216477740927886556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ n : ℤ) * A008542 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A034789.P11216477740927886556

noncomputable section

/-- A034789: Related to sextic factorial numbers A008542.

Offset 1, canonical program `A034789.P11216477740927886556`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034789 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034789.P11216477740927886556.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034789.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034793.P17687354073195001175

`record[A032742(1+n)²-A176447(n)]`
-/

namespace A034793.P17687354073195001175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (1 + n) ^ 2 - A176447 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A034793.P17687354073195001175

noncomputable section

/-- A034793: a(1)=1; thereafter a(n+1) is the least k > a(n) such that k is a square mod a(i) for all i <= n.

Offset 1, canonical program `A034793.P17687354073195001175`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5002 terms. -/
def A034793 (n : ℕ) : ℤ :=
  A034793.P17687354073195001175.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5002 terms. -/
def A034793.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034830.P16278344478716962758

`A144739(n+1)/3`
-/

namespace A034830.P16278344478716962758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144739 (n + 1) : ℚ) / 3

end

end A034830.P16278344478716962758

noncomputable section

/-- A034830: a(n) = n-th sept-factorial number divided by 3.

Offset 1, canonical program `A034830.P16278344478716962758`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034830 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034830.P16278344478716962758.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034830.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034831.P140801726011096108

`A144827(n+1)/4`
-/

namespace A034831.P140801726011096108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144827 (n + 1) : ℚ) / 4

end

end A034831.P140801726011096108

noncomputable section

/-- A034831: a(n) = n-th sept-factorial number divided by 4.

Offset 1, canonical program `A034831.P140801726011096108`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034831 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034831.P140801726011096108.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034831.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034835.P1123053137369203638

`7^n*A045754(n)/n!`
-/

namespace A034835.P1123053137369203638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ n : ℤ) * A045754 n : ℚ) / (Nat.factorial n : ℚ)

end

end A034835.P1123053137369203638

noncomputable section

/-- A034835: Expansion of 1/(1-49*x)^(1/7); related to sept-factorial numbers A045754.

Offset 0, canonical program `A034835.P1123053137369203638`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034835 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034835.P1123053137369203638.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034835.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034852.P3004687004049579186

`A007318(n)-A034851(n)`
-/

namespace A034852.P3004687004049579186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A034851 n

end

end A034852.P3004687004049579186

noncomputable section

/-- A034852: Rows of (Pascal's triangle - Losanitsch's triangle) (n >= 0, k >= 0).

Offset 0, canonical program `A034852.P3004687004049579186`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034852 (n : ℕ) : ℤ :=
  A034852.P3004687004049579186.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034852.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034867.P1058533388538657563

`A074909(∑[A169695(n)])`
-/

namespace A034867.P1058533388538657563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A034867.P1058533388538657563

noncomputable section

/-- A034867: Triangle of odd-numbered terms in rows of Pascal's triangle.

Offset 0, canonical program `A034867.P1058533388538657563`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5775 terms. -/
def A034867 (n : ℕ) : ℤ :=
  A034867.P1058533388538657563.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5775 terms. -/
def A034867.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034871.P10370109262443921469

`A074909(A259361(n)²+n)`
-/

namespace A034871.P10370109262443921469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A259361 n ^ 2 + (n : ℤ)).toNat

end

end A034871.P10370109262443921469

noncomputable section

/-- A034871: Odd-numbered rows of Pascal's triangle.

Offset 0, canonical program `A034871.P10370109262443921469`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5851 terms. -/
def A034871 (n : ℕ) : ℤ :=
  A034871.P10370109262443921469.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5851 terms. -/
def A034871.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034872.P6334963897940980725

`A034851(∑[and(n, -2)]+n)`
-/

namespace A034872.P6334963897940980725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034851 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A034872.P6334963897940980725

noncomputable section

/-- A034872: Central column of Losanitsch's triangle A034851.

Offset 0, canonical program `A034872.P6334963897940980725`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. -/
def A034872 (n : ℕ) : ℤ :=
  A034872.P6334963897940980725.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. -/
def A034872.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034904.P10866420797142726849

`7^n*A045754(n+1)/(n+1)!`
-/

namespace A034904.P10866420797142726849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ n : ℤ) * A045754 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A034904.P10866420797142726849

noncomputable section

/-- A034904: Related to sept-factorial numbers A045754.

Offset 1, canonical program `A034904.P10866420797142726849`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034904 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034904.P10866420797142726849.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034904.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034908.P16827673894086994239

`A084948(n+1)/2`
-/

namespace A034908.P16827673894086994239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084948 (n + 1) : ℚ) / 2

end

end A034908.P16827673894086994239

noncomputable section

/-- A034908: One half of octo-factorial numbers.

Offset 1, canonical program `A034908.P16827673894086994239`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034908 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034908.P16827673894086994239.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034908.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034909.P6160470029955198873

`A144756(n+1)/3`
-/

namespace A034909.P6160470029955198873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144756 (n + 1) : ℚ) / 3

end

end A034909.P6160470029955198873

noncomputable section

/-- A034909: One third of octo-factorial numbers.

Offset 1, canonical program `A034909.P6160470029955198873`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034909 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034909.P6160470029955198873.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034909.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034939.P12439292139055917599

`min(A048898(n), A048899(n))`
-/

namespace A034939.P12439292139055917599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A048898 n) (A048899 n)

end

end A034939.P12439292139055917599

noncomputable section

/-- A034939: a(n) is smallest number such that a(n)^2 + 1 is divisible by 5^n.

Offset 0, canonical program `A034939.P12439292139055917599`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034939 (n : ℕ) : ℤ :=
  A034939.P12439292139055917599.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034939.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034947.P12901732433088194458

`2-A099545(n+1)`
-/

namespace A034947.P12901732433088194458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A099545 (n + 1)

end

end A034947.P12901732433088194458

noncomputable section

/-- A034947: Jacobi (or Kronecker) symbol (-1/n).

Offset 1, canonical program `A034947.P12901732433088194458`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034947 (n : ℕ) : ℤ :=
  A034947.P12901732433088194458.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034947.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034961.P9480249767911558173

`A001043(n+1)+A000040(n+3)`
-/

namespace A034961.P9480249767911558173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) + A000040 (n + 3)

end

end A034961.P9480249767911558173

noncomputable section

/-- A034961: Sums of three consecutive primes.

Offset 1, canonical program `A034961.P9480249767911558173`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034961 (n : ℕ) : ℤ :=
  A034961.P9480249767911558173.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034961.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034964.P11682848730202211862

`A000040(n+1)+2*A131019(n+1)`
-/

namespace A034964.P11682848730202211862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2 * A131019 (n + 1)

end

end A034964.P11682848730202211862

noncomputable section

/-- A034964: Sums of five consecutive primes.

Offset 1, canonical program `A034964.P11682848730202211862`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034964 (n : ℕ) : ℤ :=
  A034964.P11682848730202211862.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A034964.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A034977.P11453573930438897287

`8^n*A045755(n)/n!`
-/

namespace A034977.P11453573930438897287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ n : ℤ) * A045755 n : ℚ) / (Nat.factorial n : ℚ)

end

end A034977.P11453573930438897287

noncomputable section

/-- A034977: Expansion of 1/(1-64*x)^(1/8), related to octo-factorial numbers A045755.

Offset 0, canonical program `A034977.P11453573930438897287`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034977 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034977.P11453573930438897287.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034977.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A034996.P14128952907241513892

`8^n*A045755(n+1)/(n+1)!`
-/

namespace A034996.P14128952907241513892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ n : ℤ) * A045755 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A034996.P14128952907241513892

noncomputable section

/-- A034996: Related to octo-factorial numbers A045755.

Offset 1, canonical program `A034996.P14128952907241513892`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034996 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A034996.P14128952907241513892.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A034996.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A035011.P13854642770801063337

`A006318(n)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A035011.P13854642770801063337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006318 n - 1

end

end A035011.P13854642770801063337

noncomputable section

/-- A035011: A006318(n) - 1.

Offset 0, canonical program `A035011.P13854642770801063337`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035011 (n : ℕ) : ℤ :=
  A035011.P13854642770801063337.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035011.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A035024.P10060857363894484921

`9^n*A045756(n)/n!`
-/

namespace A035024.P10060857363894484921
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ n : ℤ) * A045756 n : ℚ) / (Nat.factorial n : ℚ)

end

end A035024.P10060857363894484921

noncomputable section

/-- A035024: Expansion of 1/(1-81*x)^(1/9), related to 9-factorial numbers A045756.

Offset 0, canonical program `A035024.P10060857363894484921`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035024 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A035024.P10060857363894484921.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035024.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A035097.P4439706034260784115

`9^n*A045756(n+1)/(n+1)!`
-/

namespace A035097.P4439706034260784115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ n : ℤ) * A045756 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A035097.P4439706034260784115

noncomputable section

/-- A035097: Related to 9-factorial numbers A045756.

Offset 1, canonical program `A035097.P4439706034260784115`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035097 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A035097.P4439706034260784115.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035097.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A035109.P9361930501321691635

`A309324(n+1)/gcd(n+1, 2)`
-/

namespace A035109.P9361930501321691635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A309324 (n + 1) : ℚ) / (Nat.gcd (n + 1) 2 : ℚ)

end

end A035109.P9361930501321691635

noncomputable section

/-- A035109: Numerators in the expansion of the Dirichlet series zeta(s) * Product((1+p^-s) / (1-p^(1-s))), p > 2.

Offset 1, canonical program `A035109.P9361930501321691635`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035109 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A035109.P9361930501321691635.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035109.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A035146.P12376720022834404755

`∑{d}[n+1, A019590(#)*A035179((n+1)/#)]`
-/

namespace A035146.P12376720022834404755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A019590 d * A035179 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A035146.P12376720022834404755

noncomputable section

/-- A035146: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = -44.

Offset 1, canonical program `A035146.P12376720022834404755`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035146 (n : ℕ) : ℤ :=
  A035146.P12376720022834404755.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035146.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035151.P9306542130655107184

`∑{d}[1+n, A388073(#)]`
-/

namespace A035151.P9306542130655107184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A388073 d

end

end A035151.P9306542130655107184

noncomputable section

/-- A035151: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = -39.

Offset 1, canonical program `A035151.P9306542130655107184`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035151 (n : ℕ) : ℤ :=
  A035151.P9306542130655107184.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035151.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035155.P11984238839599754769

`∑{d}[1+n, A390614(#)]`
-/

namespace A035155.P11984238839599754769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A390614 d

end

end A035155.P11984238839599754769

noncomputable section

/-- A035155: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = -35.

Offset 1, canonical program `A035155.P11984238839599754769`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035155 (n : ℕ) : ℤ :=
  A035155.P11984238839599754769.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035155.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035158.P11043150127881693706

`A016040(A033270(n+1)+1)`
-/

namespace A035158.P11043150127881693706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016040 (A033270 (n + 1) + 1).toNat

end

end A035158.P11043150127881693706

noncomputable section

/-- A035158: Floor of the Chebyshev function theta(n): a(n) = floor(Sum_{primes p <= n} log(p)).

Offset 1, canonical program `A035158.P11043150127881693706`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035158 (n : ℕ) : ℤ :=
  A035158.P11043150127881693706.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035158.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035167.P3292647378881680924

`∑{d}[1+n, A011586(#)]`
-/

namespace A035167.P3292647378881680924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A011586 d

end

end A035167.P3292647378881680924

noncomputable section

/-- A035167: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = -23.

Offset 1, canonical program `A035167.P3292647378881680924`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035167 (n : ℕ) : ℤ :=
  A035167.P3292647378881680924.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035167.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035180.P4525785097877172751

`∑{d}[n+1, A388072(#)]`
-/

namespace A035180.P4525785097877172751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A388072 d

end

end A035180.P4525785097877172751

noncomputable section

/-- A035180: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = -10.

Offset 1, canonical program `A035180.P4525785097877172751`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035180 (n : ℕ) : ℤ :=
  A035180.P4525785097877172751.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035180.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035188.P4868144690283212335

`∑{d}[1+n, A322796(#)]`
-/

namespace A035188.P4868144690283212335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A322796 d

end

end A035188.P4868144690283212335

noncomputable section

/-- A035188: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 6.

Offset 1, canonical program `A035188.P4868144690283212335`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035188 (n : ℕ) : ℤ :=
  A035188.P4868144690283212335.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035188.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035192.P2084144137875109554

`∑{d}[1+n, A391503(#)]`
-/

namespace A035192.P2084144137875109554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A391503 d

end

end A035192.P2084144137875109554

noncomputable section

/-- A035192: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 10.

Offset 1, canonical program `A035192.P2084144137875109554`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035192 (n : ℕ) : ℤ :=
  A035192.P2084144137875109554.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035192.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035210.P3312619667933355221

`∑{d}[1+n, A390615(#)]`
-/

namespace A035210.P3312619667933355221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A390615 d

end

end A035210.P3312619667933355221

noncomputable section

/-- A035210: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 28.

Offset 1, canonical program `A035210.P3312619667933355221`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035210 (n : ℕ) : ℤ :=
  A035210.P3312619667933355221.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035210.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035211.P5155710519321875222

`∑{d}[n+1, A011587(#)]`
-/

namespace A035211.P5155710519321875222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A011587 d

end

end A035211.P5155710519321875222

noncomputable section

/-- A035211: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 29.

Offset 1, canonical program `A035211.P5155710519321875222`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035211 (n : ℕ) : ℤ :=
  A035211.P5155710519321875222.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035211.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035214.P16301326444238280714

`A010054(n)+1`
-/

namespace A035214.P16301326444238280714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + 1

end

end A035214.P16301326444238280714

noncomputable section

/-- A035214: 2 followed by a run of n 1's.

Offset 0, canonical program `A035214.P16301326444238280714`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035214 (n : ℕ) : ℤ :=
  A035214.P16301326444238280714.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035214.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A035215.P1944185472548381713

`∑{d}[1+n, A391502(#)]`
-/

namespace A035215.P1944185472548381713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A391502 d

end

end A035215.P1944185472548381713

noncomputable section

/-- A035215: Coefficients in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m = 33.

Offset 1, canonical program `A035215.P1944185472548381713`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035215 (n : ℕ) : ℤ :=
  A035215.P1944185472548381713.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035215.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035250.P3307557265857479001

`∑[A101264(n)+1]-A095117(n)`
-/

namespace A035250.P3307557265857479001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A095117 n

end

end A035250.P3307557265857479001

noncomputable section

/-- A035250: Number of primes between n and 2n (inclusive).

Offset 1, canonical program `A035250.P3307557265857479001`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035250 (n : ℕ) : ℤ :=
  A035250.P3307557265857479001.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035250.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035253.P11915159649385761388

`A035254(n-1)+a(n-1)` with `a(0)=4`
-/

namespace A035253.P11915159649385761388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A035254 (n - 1) + a (n - 1)

end

end A035253.P11915159649385761388

noncomputable section

/-- A035253: Second differences are 2,2,1,2,1,1,2,1,1,1,2,1,1,1,1,2,1,1,1,1,1,2,.. (A035214).

Offset 0, canonical program `A035253.P11915159649385761388`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035253 (n : ℕ) : ℤ :=
  A035253.P11915159649385761388.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035253.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035258.P2797036612857823571

`lt[0, A035199(n+1)]+1`
-/

namespace A035258.P2797036612857823571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035199 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035258.P2797036612857823571

noncomputable section

/-- A035258: Positive integers of the form 2x^2+xy-2y^2 (discriminant 17).

Offset 1, canonical program `A035258.P2797036612857823571`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2281 terms. -/
def A035258 (n : ℕ) : ℤ :=
  (A035258.P2797036612857823571.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2281 terms. -/
def A035258.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035260.P8230170079242942838

`lt[0, A035203(n+1)]+1`
-/

namespace A035260.P8230170079242942838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035203 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A035260.P8230170079242942838

noncomputable section

/-- A035260: Indices of the nonzero terms in expansion of Dirichlet series Product_p (1-(Kronecker(m,p)+1)*p^(-s)+Kronecker(m,p)*p^(-2s))^(-1) for m= 21.

Offset 1, canonical program `A035260.P8230170079242942838`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2615 terms. -/
def A035260 (n : ℕ) : ℤ :=
  (A035260.P8230170079242942838.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2615 terms. -/
def A035260.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035316.P17845884678165723091

`∑{d}[n+1, A037213(#)²]`
-/

namespace A035316.P17845884678165723091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A037213 d ^ 2

end

end A035316.P17845884678165723091

noncomputable section

/-- A035316: Sum of the square divisors of n.

Offset 1, canonical program `A035316.P17845884678165723091`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035316 (n : ℕ) : ℤ :=
  A035316.P17845884678165723091.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035316.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035321.P4575920609227555381

`∑{d}[1+n, A074591(#)]`
-/

namespace A035321.P4575920609227555381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A074591 d

end

end A035321.P4575920609227555381

noncomputable section

/-- A035321: Sum of composite divisors of n that are not primes nor prime powers.

Offset 1, canonical program `A035321.P4575920609227555381`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035321 (n : ℕ) : ℤ :=
  A035321.P4575920609227555381.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035321.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035322.P14766267427097087689

`∑{d}[n+1, A074591(#)]-A074591(n+1)`
-/

namespace A035322.P14766267427097087689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A074591 d - A074591 (n + 1)

end

end A035322.P14766267427097087689

noncomputable section

/-- A035322: Sum of composite divisors of n that are less than n and are not primes nor prime powers.

Offset 1, canonical program `A035322.P14766267427097087689`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035322 (n : ℕ) : ℤ :=
  A035322.P14766267427097087689.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035322.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035336.P10076247278200850434

`A022342(A003622(n+1)+1)`
-/

namespace A035336.P10076247278200850434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022342 (A003622 (n + 1) + 1).toNat

end

end A035336.P10076247278200850434

noncomputable section

/-- A035336: a(n) = 2*floor(n*phi) + n - 1, where phi = (1+sqrt(5))/2.

Offset 1, canonical program `A035336.P10076247278200850434`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035336 (n : ℕ) : ℤ :=
  A035336.P10076247278200850434.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035336.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A035531.P14844778978604630277

`A000120(n+1)+A001221(n+1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A035531.P14844778978604630277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) + A001221 (n + 1) - 1

end

end A035531.P14844778978604630277

noncomputable section

/-- A035531: a(n) = A000120(n) + A001221(n) - 1.

Offset 1, canonical program `A035531.P14844778978604630277`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000120(n+1)+A001221(n+1)-1` (program `A035531.P14844778978604630277`, by `A035531.P14844778978604630277.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A035531 (n : ℕ) : ℤ :=
  A035531.P14844778978604630277.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000120(n+1)+A001221(n+1)-1` (program `A035531.P14844778978604630277`, by `A035531.P14844778978604630277.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. -/
def A035531.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A035604.P40572468847417807

`a(n-1)+A035603(n)+A035603(n-1)` with `a(0)=0`
-/

namespace A035604.P40572468847417807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A035603 n + A035603 (n - 1)

end

end A035604.P40572468847417807

noncomputable section

/-- A035604: Number of points of L1 norm 10 in cubic lattice Z^n.

Offset 0, canonical program `A035604.P40572468847417807`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035604 (n : ℕ) : ℤ :=
  A035604.P40572468847417807.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A035604.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A035708.P6521280316452753711

`A035706(n)+2*A035606(n)`
-/

namespace A035708.P6521280316452753711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035706 n + 2 * A035606 n

end

end A035708.P6521280316452753711

noncomputable section

/-- A035708: Coordination sequence for 13-dimensional cubic lattice.

Offset 0, canonical program `A035708.P6521280316452753711`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035708 (n : ℕ) : ℤ :=
  A035708.P6521280316452753711.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035708.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035714.P17015648478226489726

`∑[2*A035713(n)]-A035713(n)`
-/

namespace A035714.P17015648478226489726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A035713 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A035713 n

end

end A035714.P17015648478226489726

noncomputable section

/-- A035714: Coordination sequence for 19-dimensional cubic lattice.

Offset 0, canonical program `A035714.P17015648478226489726`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035714 (n : ℕ) : ℤ :=
  A035714.P17015648478226489726.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035714.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035716.P6992411018503788900

`A035607(eq[21, A004736(n+1)])`
-/

namespace A035716.P6992411018503788900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  21

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035607 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A035716.P6992411018503788900

noncomputable section

/-- A035716: Coordination sequence for 21-dimensional cubic lattice.

Offset 0, canonical program `A035716.P6992411018503788900`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 121 terms. -/
def A035716 (n : ℕ) : ℤ :=
  A035716.P6992411018503788900.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 121 terms. -/
def A035716.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035722.P10431710349201618195

`A266213(eq[28, A004736(n+1)])`
-/

namespace A035722.P10431710349201618195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  28

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266213 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A035722.P10431710349201618195

noncomputable section

/-- A035722: Coordination sequence for 27-dimensional cubic lattice.

Offset 0, canonical program `A035722.P10431710349201618195`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A035722 (n : ℕ) : ℤ :=
  A035722.P10431710349201618195.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A035722.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035725.P14868640989616806064

`∑[2*A035724(n)]-A035724(n)`
-/

namespace A035725.P14868640989616806064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A035724 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A035724 n

end

end A035725.P14868640989616806064

noncomputable section

/-- A035725: Coordination sequence for 30-dimensional cubic lattice.

Offset 0, canonical program `A035725.P14868640989616806064`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035725 (n : ℕ) : ℤ :=
  A035725.P14868640989616806064.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A035725.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035729.P14550495642520232035

`∑{#}[n, A035712(#)*A035712(n-#)]`
-/

namespace A035729.P14550495642520232035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A035712 k * A035712 (n - k)

end

end A035729.P14550495642520232035

noncomputable section

/-- A035729: Coordination sequence for 34-dimensional cubic lattice.

Offset 0, canonical program `A035729.P14550495642520232035`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A035729 (n : ℕ) : ℤ :=
  A035729.P14550495642520232035.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A035729.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035730.P4778937612577439523

`A035607(eq[35, A004736(n+1)])`
-/

namespace A035730.P4778937612577439523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  35

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035607 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A035730.P4778937612577439523

noncomputable section

/-- A035730: Coordination sequence for 35-dimensional cubic lattice.

Offset 0, canonical program `A035730.P4778937612577439523`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. -/
def A035730 (n : ℕ) : ℤ :=
  A035730.P4778937612577439523.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. -/
def A035730.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035731.P5642720262345999562

`∑{#}[n, A035713(#)*A035713(n-#)]`
-/

namespace A035731.P5642720262345999562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A035713 k * A035713 (n - k)

end

end A035731.P5642720262345999562

noncomputable section

/-- A035731: Coordination sequence for 36-dimensional cubic lattice.

Offset 0, canonical program `A035731.P5642720262345999562`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A035731 (n : ℕ) : ℤ :=
  A035731.P5642720262345999562.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A035731.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035736.P17590245496951904625

`A035607(eq[41, A004736(n+1)])`
-/

namespace A035736.P17590245496951904625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  41

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035607 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A035736.P17590245496951904625

noncomputable section

/-- A035736: Coordination sequence for 41-dimensional cubic lattice.

Offset 0, canonical program `A035736.P17590245496951904625`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A035736 (n : ℕ) : ℤ :=
  A035736.P17590245496951904625.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A035736.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035741.P539152799808306943

`∑{#}[n, A035718(#)*A035718(n-#)]`
-/

namespace A035741.P539152799808306943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A035718 k * A035718 (n - k)

end

end A035741.P539152799808306943

noncomputable section

/-- A035741: Coordination sequence for 46-dimensional cubic lattice.

Offset 0, canonical program `A035741.P539152799808306943`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A035741 (n : ℕ) : ℤ :=
  A035741.P539152799808306943.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A035741.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035745.P1012532400649330968

`∑{#}[n, A035720(#)*A035720(n-#)]`
-/

namespace A035745.P1012532400649330968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A035720 k * A035720 (n - k)

end

end A035745.P1012532400649330968

noncomputable section

/-- A035745: Coordination sequence for 50-dimensional cubic lattice.

Offset 0, canonical program `A035745.P1012532400649330968`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A035745 (n : ℕ) : ℤ :=
  A035745.P1012532400649330968.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A035745.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035754.P12613801996385797281

`A035712(2*n)`
-/

namespace A035754.P12613801996385797281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035712 (2 * n)

end

end A035754.P12613801996385797281

noncomputable section

/-- A035754: Coordination sequence for C_17 lattice.

Offset 0, canonical program `A035754.P12613801996385797281`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035754 (n : ℕ) : ℤ :=
  A035754.P12613801996385797281.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035754.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035755.P17301947102453587029

`A035713(2*n)`
-/

namespace A035755.P17301947102453587029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035713 (2 * n)

end

end A035755.P17301947102453587029

noncomputable section

/-- A035755: Coordination sequence for C_18 lattice.

Offset 0, canonical program `A035755.P17301947102453587029`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035755 (n : ℕ) : ℤ :=
  A035755.P17301947102453587029.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035755.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035760.P18332467969710151844

`A035718(2*n)`
-/

namespace A035760.P18332467969710151844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035718 (2 * n)

end

end A035760.P18332467969710151844

noncomputable section

/-- A035760: Coordination sequence for C_23 lattice.

Offset 0, canonical program `A035760.P18332467969710151844`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035760 (n : ℕ) : ℤ :=
  A035760.P18332467969710151844.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035760.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035761.P16161289228915293443

`A035719(2*n)`
-/

namespace A035761.P16161289228915293443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035719 (2 * n)

end

end A035761.P16161289228915293443

noncomputable section

/-- A035761: Coordination sequence for C_24 lattice.

Offset 0, canonical program `A035761.P16161289228915293443`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035761 (n : ℕ) : ℤ :=
  A035761.P16161289228915293443.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035761.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035762.P6827177797753924345

`A035720(2*n)`
-/

namespace A035762.P6827177797753924345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035720 (2 * n)

end

end A035762.P6827177797753924345

noncomputable section

/-- A035762: Coordination sequence for C_25 lattice.

Offset 0, canonical program `A035762.P6827177797753924345`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035762 (n : ℕ) : ℤ :=
  A035762.P6827177797753924345.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035762.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035766.P4903701500395149219

`A035724(2*n)`
-/

namespace A035766.P4903701500395149219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035724 (2 * n)

end

end A035766.P4903701500395149219

noncomputable section

/-- A035766: Coordination sequence for C_29 lattice.

Offset 0, canonical program `A035766.P4903701500395149219`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035766 (n : ℕ) : ℤ :=
  A035766.P4903701500395149219.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035766.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035768.P14573455193302129756

`A035726(2*n)`
-/

namespace A035768.P14573455193302129756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035726 (2 * n)

end

end A035768.P14573455193302129756

noncomputable section

/-- A035768: Coordination sequence for C_31 lattice.

Offset 0, canonical program `A035768.P14573455193302129756`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035768 (n : ℕ) : ℤ :=
  A035768.P14573455193302129756.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5001 terms. -/
def A035768.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035770.P16356936723901136099

`A035728(2*n)`
-/

namespace A035770.P16356936723901136099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035728 (2 * n)

end

end A035770.P16356936723901136099

noncomputable section

/-- A035770: Coordination sequence for C_33 lattice.

Offset 0, canonical program `A035770.P16356936723901136099`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4173 terms. -/
def A035770 (n : ℕ) : ℤ :=
  A035770.P16356936723901136099.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4173 terms. -/
def A035770.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A035774.P5127492517742638998

`A035732(2*n)`
-/

namespace A035774.P5127492517742638998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035732 (2 * n)

end

end A035774.P5127492517742638998

noncomputable section

/-- A035774: Coordination sequence for C_37 lattice.

Offset 0, canonical program `A035774.P5127492517742638998`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2100 terms. -/
def A035774 (n : ℕ) : ℤ :=
  A035774.P5127492517742638998.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2100 terms. -/
def A035774.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036227.P6221341663879694796

`A062028(a(n-1))` with `a(0)=20`
-/

namespace A036227.P6221341663879694796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [20] fun n a =>
  A062028 (a (n - 1)).toNat

end

end A036227.P6221341663879694796

noncomputable section

/-- A036227: a(1) = 20; a(n+1) = a(n) + sum of decimal digits of a(n).

Offset 1, canonical program `A036227.P6221341663879694796`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 589 terms. -/
def A036227 (n : ℕ) : ℤ :=
  A036227.P6221341663879694796.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 589 terms. -/
def A036227.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036263.P14888342997651084870

`A001223(n+2)-A001223(n+1)`
-/

namespace A036263.P14888342997651084870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 2) - A001223 (n + 1)

end

end A036263.P14888342997651084870

noncomputable section

/-- A036263: Second differences of primes.

Offset 1, canonical program `A036263.P14888342997651084870`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036263 (n : ℕ) : ℤ :=
  A036263.P14888342997651084870.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036263.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036276.P1898000108489576370

`A001864(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A036276.P1898000108489576370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001864 (n + 1) : ℚ) / 2

end

end A036276.P1898000108489576370

noncomputable section

/-- A036276: a(n) = A001864(n+1)/2.

Offset 0, canonical program `A036276.P1898000108489576370`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036276 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A036276.P1898000108489576370.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036276.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036348.P9526263415942078180

`2*(eq[0, A356163(n+1)]+1)`
-/

namespace A036348.P9526263415942078180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356163 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A036348.P9526263415942078180

noncomputable section

/-- A036348: Even numbers whose number of odd prime factors is odd (when counted with multiplicity).

Offset 1, canonical program `A036348.P9526263415942078180`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A036348 (n : ℕ) : ℤ :=
  (A036348.P9526263415942078180.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A036348.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036467.P9941389810136272924

`A008347(n)+(-1)^n`
-/

namespace A036467.P9941389810136272924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008347 n + (-1) ^ n

end

end A036467.P9941389810136272924

noncomputable section

/-- A036467: a(n) + a(n-1) = n-th prime.

Offset 0, canonical program `A036467.P9941389810136272924`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A036467 (n : ℕ) : ℤ :=
  A036467.P9941389810136272924.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A036467.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036552.P623197460422643114

`fo[A065037(n+1)-1]+1`
-/

namespace A036552.P623197460422643114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065037 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A036552.P623197460422643114

noncomputable section

/-- A036552: List of pairs (m,2m) where m is the least unused positive number.

Offset 1, canonical program `A036552.P623197460422643114`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. -/
def A036552 (n : ℕ) : ℤ :=
  (A036552.P623197460422643114.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. -/
def A036552.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036555.P297954735964110707

`A000120(3*n)`
-/

namespace A036555.P297954735964110707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (3 * n)

end

end A036555.P297954735964110707

noncomputable section

/-- A036555: Hamming weight of 3n: number of 1's in binary expansion of 3n.

Offset 0, canonical program `A036555.P297954735964110707`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036555 (n : ℕ) : ℤ :=
  A036555.P297954735964110707.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036555.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036583.P6799421790634942612

`A036581(n)+1`
-/

namespace A036583.P6799421790634942612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036581 n + 1

end

end A036583.P6799421790634942612

noncomputable section

/-- A036583: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

Offset 0, canonical program `A036583.P6799421790634942612`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A036583 (n : ℕ) : ℤ :=
  A036583.P6799421790634942612.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A036583.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036584.P6783415784682243525

`3-A036581(n)`
-/

namespace A036584.P6783415784682243525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A036581 n

end

end A036584.P6783415784682243525

noncomputable section

/-- A036584: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

Offset 0, canonical program `A036584.P6783415784682243525`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A036584 (n : ℕ) : ℤ :=
  A036584.P6783415784682243525.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A036584.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036682.P4573644156298680558

`A001872(n)+2*A001628(n)`
-/

namespace A036682.P4573644156298680558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001872 n + 2 * A001628 n

end

end A036682.P4573644156298680558

noncomputable section

/-- A036682: T(n+3,3) with T as in A036355.

Offset 0, canonical program `A036682.P4573644156298680558`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036682 (n : ℕ) : ℤ :=
  A036682.P4573644156298680558.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036682.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036683.P2745491018697872798

`A001628(n)+3*A001872(n)+A001873(n)`
-/

namespace A036683.P2745491018697872798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001628 n + 3 * A001872 n + A001873 n

end

end A036683.P2745491018697872798

noncomputable section

/-- A036683: T(n+4,4) with T as in A036355.

Offset 0, canonical program `A036683.P2745491018697872798`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036683 (n : ℕ) : ℤ :=
  A036683.P2745491018697872798.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036683.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036684.P15237940237504667908

`3*A001872(n)+4*A001873(n)+A001874(n)`
-/

namespace A036684.P15237940237504667908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001872 n + 4 * A001873 n + A001874 n

end

end A036684.P15237940237504667908

noncomputable section

/-- A036684: T(n+5,5) with T as in A036355.

Offset 0, canonical program `A036684.P15237940237504667908`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036684 (n : ℕ) : ℤ :=
  A036684.P15237940237504667908.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036684.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036689.P7293150385208763651

`2*A008837(n+1)`
-/

namespace A036689.P7293150385208763651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008837 (n + 1)

end

end A036689.P7293150385208763651

noncomputable section

/-- A036689: Product of a prime and the previous number.

Offset 1, canonical program `A036689.P7293150385208763651`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036689 (n : ℕ) : ℤ :=
  A036689.P7293150385208763651.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036689.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036690.P4894927351784660474

`2*A034953(n+1)`
-/

namespace A036690.P4894927351784660474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A034953 (n + 1)

end

end A036690.P4894927351784660474

noncomputable section

/-- A036690: Product of a prime and the following number.

Offset 1, canonical program `A036690.P4894927351784660474`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036690 (n : ℕ) : ℤ :=
  A036690.P4894927351784660474.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036690.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036709.P8581218697881049908

`A136484(n)+Δ[n²]`
-/

namespace A036709.P8581218697881049908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136484 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036709.P8581218697881049908

noncomputable section

/-- A036709: a(n)=number of Gaussian integers z=a+bi satisfying |z|<=n+1/2, a>=0, b>=0.

Offset 0, canonical program `A036709.P8581218697881049908`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8580 terms. -/
def A036709 (n : ℕ) : ℤ :=
  A036709.P8581218697881049908.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8580 terms. -/
def A036709.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036710.P5729909179570269995

`Δ[A136484(abs(n-1))+Δ[n²]]`
-/

namespace A036710.P5729909179570269995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136484 |(n : ℤ) - 1|.toNat + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A036710.P5729909179570269995

noncomputable section

/-- A036710: a(n)=number of Gaussian integers z=a+bi satisfying n-1/2<|z|<=n+1/2, a>=0, b>=0.

Offset 0, canonical program `A036710.P5729909179570269995`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9119 terms. -/
def A036710 (n : ℕ) : ℤ :=
  A036710.P5729909179570269995.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9119 terms. -/
def A036710.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036918.P2075316134419150449

`2*(A038155(n+1)-A038155(n))`
-/

namespace A036918.P2075316134419150449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A038155 (n + 1) - A038155 n)

end

end A036918.P2075316134419150449

noncomputable section

/-- A036918: a(n) = floor(e*(n-1)*(n-1)!).

Offset 1, canonical program `A036918.P2075316134419150449`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036918 (n : ℕ) : ℤ :=
  A036918.P2075316134419150449.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A036918.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A036955.P16917858282918792280

`eq[1, ∑{e}[A007090(n), #]]`
-/

namespace A036955.P16917858282918792280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A036955.P16917858282918792280

noncomputable section

/-- A036955: Numbers whose base-4 representation is the decimal representation of a prime.

Offset 1, canonical program `A036955.P16917858282918792280`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 467 terms. -/
def A036955 (n : ℕ) : ℤ :=
  (A036955.P16917858282918792280.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 467 terms. -/
def A036955.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036957.P14141534106226946657

`eq[1, A001222(A007091(n+1))]+1`
-/

namespace A036957.P14141534106226946657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007091 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A036957.P14141534106226946657

noncomputable section

/-- A036957: Primes with digits (0,...,4) taken as base 5 and converted to base 10.

Offset 1, canonical program `A036957.P14141534106226946657`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 339 terms. -/
def A036957 (n : ℕ) : ℤ :=
  (A036957.P14141534106226946657.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 339 terms. -/
def A036957.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036963.P11059957244332725726

`eq[2, ∏{e}[A007094(n), #+1]]`
-/

namespace A036963.P11059957244332725726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n).natAbs, (Nat.factorization (f3 n).natAbs p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A036963.P11059957244332725726

noncomputable section

/-- A036963: Primes with digits (0,...,7) taken as base 8 and converted to base 10.

Offset 1, canonical program `A036963.P11059957244332725726`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1054 terms. -/
def A036963 (n : ℕ) : ℤ :=
  (A036963.P11059957244332725726.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1054 terms. -/
def A036963.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036964.P16592301467344759646

`eq[1, ∑{e}[A007095(n), #]]`
-/

namespace A036964.P16592301467344759646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A036964.P16592301467344759646

noncomputable section

/-- A036964: Primes with digits (0,...,8) taken as base 9 and converted to base 10.

Offset 1, canonical program `A036964.P16592301467344759646`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 980 terms. -/
def A036964 (n : ℕ) : ℤ :=
  (A036964.P16592301467344759646.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 980 terms. -/
def A036964.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A036992.P15195173883686147231

`eq[A036988(A035327(n)), A036988(n)]`
-/

namespace A036992.P15195173883686147231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036988 (A035327 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036988 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A036992.P15195173883686147231

noncomputable section

/-- A036992: Numbers not in A036990 nor A036991.

Offset 1, canonical program `A036992.P15195173883686147231`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5671 terms. -/
def A036992 (n : ℕ) : ℤ :=
  (A036992.P15195173883686147231.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5671 terms. -/
def A036992.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037038.P5124909015722581901

`A099801(2*(1+n))-A230980(n)`
-/

namespace A037038.P5124909015722581901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 (2 * (1 + n)) - A230980 n

end

end A037038.P5124909015722581901

noncomputable section

/-- A037038: Number of primes between n and 4n+1.

Offset 1, canonical program `A037038.P5124909015722581901`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037038 (n : ℕ) : ℤ :=
  A037038.P5124909015722581901.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037038.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037040.P6394171430064314896

`A038377(n)-1`
-/

namespace A037040.P6394171430064314896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038377 n - 1

end

end A037040.P6394171430064314896

noncomputable section

/-- A037040: Number of odd nonprimes < (2n+1)^2.

Offset 0, canonical program `A037040.P6394171430064314896`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A037040 (n : ℕ) : ℤ :=
  A037040.P6394171430064314896.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A037040.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A037214.P6706266300624549207

`∑{#}[n, A037213(#)*A037213(n-#)]`
-/

namespace A037214.P6706266300624549207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A037213 k * A037213 (n - k)

end

end A037214.P6706266300624549207

noncomputable section

/-- A037214: Expansion of ( Sum_{k>=0} k*q^(k^2) )^2.

Offset 0, canonical program `A037214.P6706266300624549207`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A037214 (n : ℕ) : ℤ :=
  A037214.P6706266300624549207.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. -/
def A037214.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037224.P3880803132170447270

`abs(A067994(∑[n%2]))`
-/

namespace A037224.P3880803132170447270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A037224.P3880803132170447270

noncomputable section

/-- A037224: Number of permutations p of {1,2,3...,n} that are fixed points under the operation of first reversing p, then taking the inverse.

Offset 1, canonical program `A037224.P3880803132170447270`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. -/
def A037224 (n : ℕ) : ℤ :=
  A037224.P3880803132170447270.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. -/
def A037224.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037303.P685693098012570098

`eq[A000120(n+1), A053824(n+1)]+1`
-/

namespace A037303.P685693098012570098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053824 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037303.P685693098012570098

noncomputable section

/-- A037303: Numbers whose base-2 and base-5 expansions have the same digit sum.

Offset 1, canonical program `A037303.P685693098012570098`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 446 terms. -/
def A037303 (n : ℕ) : ℤ :=
  (A037303.P685693098012570098.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 446 terms. -/
def A037303.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037304.P5664488790380280954

`eq[A000120(n+1), A053827(n+1)]+1`
-/

namespace A037304.P5664488790380280954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037304.P5664488790380280954

noncomputable section

/-- A037304: Numbers whose base-2 and base-6 expansions have the same digit sum.

Offset 1, canonical program `A037304.P5664488790380280954`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 377 terms. -/
def A037304 (n : ℕ) : ℤ :=
  (A037304.P5664488790380280954.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 377 terms. -/
def A037304.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037305.P16443273878400568055

`eq[A000120(n+1), A053828(n+1)]+1`
-/

namespace A037305.P16443273878400568055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037305.P16443273878400568055

noncomputable section

/-- A037305: Numbers whose base-2 and base-7 expansions have the same digit sum.

Offset 1, canonical program `A037305.P16443273878400568055`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 278 terms. -/
def A037305 (n : ℕ) : ℤ :=
  (A037305.P16443273878400568055.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 278 terms. -/
def A037305.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037309.P12344798039398078842

`eq[A053735(n+1), A053737(n+1)]+1`
-/

namespace A037309.P12344798039398078842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037309.P12344798039398078842

noncomputable section

/-- A037309: Numbers whose base-3 and base-4 expansions have the same digit sum.

Offset 1, canonical program `A037309.P12344798039398078842`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1082 terms. -/
def A037309 (n : ℕ) : ℤ :=
  (A037309.P12344798039398078842.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1082 terms. -/
def A037309.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037310.P12962225180508801874

`eq[A053735(n+1), A053824(n+1)]+1`
-/

namespace A037310.P12962225180508801874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053824 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037310.P12962225180508801874

noncomputable section

/-- A037310: Numbers whose base-3 and base-5 expansions have the same digit sum.

Offset 1, canonical program `A037310.P12962225180508801874`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1623 terms. -/
def A037310 (n : ℕ) : ℤ :=
  (A037310.P12962225180508801874.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1623 terms. -/
def A037310.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037311.P3355334712798608875

`eq[A053735(n+1), A053827(n+1)]+1`
-/

namespace A037311.P3355334712798608875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037311.P3355334712798608875

noncomputable section

/-- A037311: Numbers whose base-3 and base-6 expansions have the same digit sum.

Offset 1, canonical program `A037311.P3355334712798608875`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 677 terms. -/
def A037311 (n : ℕ) : ℤ :=
  (A037311.P3355334712798608875.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 677 terms. -/
def A037311.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037312.P9470529839342891948

`eq[A053735(n+1), A053828(n+1)]+1`
-/

namespace A037312.P9470529839342891948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037312.P9470529839342891948

noncomputable section

/-- A037312: Numbers whose base-3 and base-7 expansions have the same digit sum.

Offset 1, canonical program `A037312.P9470529839342891948`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 936 terms. -/
def A037312 (n : ℕ) : ℤ :=
  (A037312.P9470529839342891948.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 936 terms. -/
def A037312.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037313.P8558036857328974010

`eq[A053735(n+1), A053829(n+1)]+1`
-/

namespace A037313.P8558036857328974010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037313.P8558036857328974010

noncomputable section

/-- A037313: Numbers whose base-3 and base-8 expansions have the same digit sum.

Offset 1, canonical program `A037313.P8558036857328974010`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 391 terms. -/
def A037313 (n : ℕ) : ℤ :=
  (A037313.P8558036857328974010.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 391 terms. -/
def A037313.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037314.P11971780737559590080

`∑[A120437(n+1)]-A120437(n+1)`
-/

namespace A037314.P11971780737559590080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A120437 (n + 1)

end

end A037314.P11971780737559590080

noncomputable section

/-- A037314: Numbers whose base-3 and base-9 expansions have the same digit sum.

Offset 0, canonical program `A037314.P11971780737559590080`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037314 (n : ℕ) : ℤ :=
  A037314.P11971780737559590080.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037314.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037316.P13942600705853120331

`eq[A053737(n+1), A053824(n+1)]+1`
-/

namespace A037316.P13942600705853120331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053824 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037316.P13942600705853120331

noncomputable section

/-- A037316: Numbers whose base-4 and base-5 expansions have the same digit sum.

Offset 1, canonical program `A037316.P13942600705853120331`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 960 terms. -/
def A037316 (n : ℕ) : ℤ :=
  (A037316.P13942600705853120331.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 960 terms. -/
def A037316.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037317.P4693827689343434067

`eq[A053737(n+1), A053827(n+1)]+1`
-/

namespace A037317.P4693827689343434067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037317.P4693827689343434067

noncomputable section

/-- A037317: Numbers whose base-4 and base-6 expansions have the same digit sum.

Offset 1, canonical program `A037317.P4693827689343434067`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 793 terms. -/
def A037317 (n : ℕ) : ℤ :=
  (A037317.P4693827689343434067.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 793 terms. -/
def A037317.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037318.P8915559083621152750

`eq[A053737(n+1), A053828(n+1)]+1`
-/

namespace A037318.P8915559083621152750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037318.P8915559083621152750

noncomputable section

/-- A037318: Numbers whose base-4 and base-7 expansions have the same digit sum.

Offset 1, canonical program `A037318.P8915559083621152750`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1885 terms. -/
def A037318 (n : ℕ) : ℤ :=
  (A037318.P8915559083621152750.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1885 terms. -/
def A037318.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037319.P5983094485819459083

`eq[A053737(abs(1-n)+1), A053829(n)]`
-/

namespace A037319.P5983094485819459083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (|1 - (n : ℤ)| + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A037319.P5983094485819459083

noncomputable section

/-- A037319: Numbers whose base-4 and base-8 expansions have the same digit sum.

Offset 1, canonical program `A037319.P5983094485819459083`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 367 terms. -/
def A037319 (n : ℕ) : ℤ :=
  (A037319.P5983094485819459083.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 367 terms. -/
def A037319.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037320.P1331506852405638817

`eq[A053737(n+1), A053830(n+1)]+1`
-/

namespace A037320.P1331506852405638817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037320.P1331506852405638817

noncomputable section

/-- A037320: Numbers whose base-4 and base-9 expansions have the same digit sum.

Offset 1, canonical program `A037320.P1331506852405638817`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 462 terms. -/
def A037320 (n : ℕ) : ℤ :=
  (A037320.P1331506852405638817.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 462 terms. -/
def A037320.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037321.P15475933279029128881

`eq[A007953(n+1), A053737(n+1)]+1`
-/

namespace A037321.P15475933279029128881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037321.P15475933279029128881

noncomputable section

/-- A037321: Numbers whose base-4 and base-10 expansions have the same digit sum.

Offset 1, canonical program `A037321.P15475933279029128881`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 733 terms. -/
def A037321 (n : ℕ) : ℤ :=
  (A037321.P15475933279029128881.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 733 terms. -/
def A037321.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037322.P18336191087936191495

`eq[A053824(n+1), A053827(n+1)]+1`
-/

namespace A037322.P18336191087936191495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037322.P18336191087936191495

noncomputable section

/-- A037322: Numbers whose base-5 and base-6 expansions have the same digit sum.

Offset 1, canonical program `A037322.P18336191087936191495`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 811 terms. -/
def A037322 (n : ℕ) : ℤ :=
  (A037322.P18336191087936191495.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 811 terms. -/
def A037322.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037323.P17015445517775980560

`eq[A053824(n+1), A053828(n+1)]+1`
-/

namespace A037323.P17015445517775980560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037323.P17015445517775980560

noncomputable section

/-- A037323: Numbers whose base-5 and base-7 expansions have the same digit sum.

Offset 1, canonical program `A037323.P17015445517775980560`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1422 terms. -/
def A037323 (n : ℕ) : ℤ :=
  (A037323.P17015445517775980560.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1422 terms. -/
def A037323.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037324.P67861108556400582

`eq[A053824(n+1), A053829(n+1)]+1`
-/

namespace A037324.P67861108556400582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037324.P67861108556400582

noncomputable section

/-- A037324: Numbers whose base-5 and base-8 expansions have the same digit sum.

Offset 1, canonical program `A037324.P67861108556400582`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 632 terms. -/
def A037324 (n : ℕ) : ℤ :=
  (A037324.P67861108556400582.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 632 terms. -/
def A037324.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037325.P14374460937970162386

`eq[A053824(n+1), A053830(n+1)]+1`
-/

namespace A037325.P14374460937970162386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037325.P14374460937970162386

noncomputable section

/-- A037325: Numbers whose base-5 and base-9 expansions have the same digit sum.

Offset 1, canonical program `A037325.P14374460937970162386`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2206 terms. -/
def A037325 (n : ℕ) : ℤ :=
  (A037325.P14374460937970162386.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2206 terms. -/
def A037325.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037326.P11070516741793264278

`eq[A007953(n+1), A053824(n+1)]+1`
-/

namespace A037326.P11070516741793264278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053824 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037326.P11070516741793264278

noncomputable section

/-- A037326: Numbers whose base-5 and base-10 expansions have the same digit sum.

Offset 1, canonical program `A037326.P11070516741793264278`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. -/
def A037326 (n : ℕ) : ℤ :=
  (A037326.P11070516741793264278.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. -/
def A037326.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037327.P2711885308898884377

`eq[A053827(abs(1-n)+1), A053828(n)]`
-/

namespace A037327.P2711885308898884377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (|1 - (n : ℤ)| + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A037327.P2711885308898884377

noncomputable section

/-- A037327: Numbers whose base-6 and base-7 expansions have the same digit sum.

Offset 1, canonical program `A037327.P2711885308898884377`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 720 terms. -/
def A037327 (n : ℕ) : ℤ :=
  (A037327.P2711885308898884377.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 720 terms. -/
def A037327.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037328.P5898598248866345973

`eq[A053827(n+1), A053829(n+1)]+1`
-/

namespace A037328.P5898598248866345973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037328.P5898598248866345973

noncomputable section

/-- A037328: Numbers whose base-6 and base-8 expansions have the same digit sum.

Offset 1, canonical program `A037328.P5898598248866345973`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 733 terms. -/
def A037328 (n : ℕ) : ℤ :=
  (A037328.P5898598248866345973.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 733 terms. -/
def A037328.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037329.P4618377847170052962

`eq[A053827(n+1), A053830(n+1)]+1`
-/

namespace A037329.P4618377847170052962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037329.P4618377847170052962

noncomputable section

/-- A037329: Numbers whose base-6 and base-9 expansions have the same digit sum.

Offset 1, canonical program `A037329.P4618377847170052962`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 539 terms. -/
def A037329 (n : ℕ) : ℤ :=
  (A037329.P4618377847170052962.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 539 terms. -/
def A037329.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037330.P5230164147977362729

`eq[A007953(n+1), A053827(n+1)]+1`
-/

namespace A037330.P5230164147977362729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037330.P5230164147977362729

noncomputable section

/-- A037330: Numbers whose base-6 and base-10 expansions have the same digit sum.

Offset 1, canonical program `A037330.P5230164147977362729`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 437 terms. -/
def A037330 (n : ℕ) : ℤ :=
  (A037330.P5230164147977362729.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 437 terms. -/
def A037330.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037334.P9109918387143520907

`eq[A053829(n+1), A053830(n+1)]+1`
-/

namespace A037334.P9109918387143520907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037334.P9109918387143520907

noncomputable section

/-- A037334: Numbers whose base-8 and base-9 expansions have the same digit sum.

Offset 1, canonical program `A037334.P9109918387143520907`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 548 terms. -/
def A037334 (n : ℕ) : ℤ :=
  (A037334.P9109918387143520907.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 548 terms. -/
def A037334.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037335.P16214437495867601186

`eq[A007953(n+1), A053829(n+1)]+1`
-/

namespace A037335.P16214437495867601186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037335.P16214437495867601186

noncomputable section

/-- A037335: Numbers whose base-8 and base-10 expansions have the same digit sum.

Offset 1, canonical program `A037335.P16214437495867601186`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 511 terms. -/
def A037335 (n : ℕ) : ℤ :=
  (A037335.P16214437495867601186.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 511 terms. -/
def A037335.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037350.P2569689792695505337

`eq[A055642(n), A102671(A007095(n))]`
-/

namespace A037350.P2569689792695505337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102671 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A037350.P2569689792695505337

noncomputable section

/-- A037350: Numbers whose base-3 and base-9 expansions have no digits in common.

Offset 1, canonical program `A037350.P2569689792695505337`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1554 terms. -/
def A037350 (n : ℕ) : ℤ :=
  (A037350.P2569689792695505337.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1554 terms. -/
def A037350.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037409.P14836248066475670001

`A000695(lt[2, a(n-1-and(n, 2*n))+1])` with `a(0)=1, a(1)=5`
-/

namespace A037409.P14836248066475670001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f2 =>
  f2 ((n : ℤ) - 1 - (Nat.land n (2 * n) : ℤ)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A037409.P14836248066475670001

noncomputable section

/-- A037409: Positive numbers having the same set of digits in base 2 and base 4.

Offset 1, canonical program `A037409.P14836248066475670001`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9987 terms. -/
def A037409 (n : ℕ) : ℤ :=
  A037409.P14836248066475670001.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9987 terms. -/
def A037409.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037410.P16629959168584807634

`A033042(comp[A256691(1+n)-1])`
-/

namespace A037410.P16629959168584807634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256691 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033042 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A037410.P16629959168584807634

noncomputable section

/-- A037410: Positive numbers having the same set of digits in base 2 and base 5.

Offset 1, canonical program `A037410.P16629959168584807634`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9988 terms. -/
def A037410 (n : ℕ) : ℤ :=
  A037410.P16629959168584807634.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9988 terms. -/
def A037410.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037412.P14091404681951084930

`A033044(A057427(n)+comp[A003817(n)])`
-/

namespace A037412.P14091404681951084930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003817 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033044 (A057427 n + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)).toNat

end

end A037412.P14091404681951084930

noncomputable section

/-- A037412: Positive numbers having the same set of digits in base 2 and base 7.

Offset 1, canonical program `A037412.P14091404681951084930`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9986 terms. -/
def A037412 (n : ℕ) : ℤ :=
  A037412.P14091404681951084930.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9986 terms. -/
def A037412.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037415.P14162941627230579159

`A007088(comp[xor(n, n+2)]+1)`
-/

namespace A037415.P14162941627230579159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A037415.P14162941627230579159

noncomputable section

/-- A037415: Positive numbers having the same set of digits in base 2 and base 10.

Offset 1, canonical program `A037415.P14162941627230579159`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037415 (n : ℕ) : ℤ :=
  A037415.P14162941627230579159.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037415.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037479.P6662798879363258338

`A007095(1+n)`
-/

namespace A037479.P6662798879363258338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (1 + n)

end

end A037479.P6662798879363258338

noncomputable section

/-- A037479: a(n)=Sum{d(i)*10^i: i=0,1,...,m}, where Sum{d(i)*9^i: i=0,1,...,m} is the base 9 representation of n.

Offset 1, canonical program `A037479.P6662798879363258338`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037479 (n : ℕ) : ℤ :=
  A037479.P6662798879363258338.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037479.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037869.P10536282920050209109

`∑{digits}[n+1, A199803(A027868(#))]`
-/

namespace A037869.P10536282920050209109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A199803 (A027868 x).toNat).sum

end

end A037869.P10536282920050209109

noncomputable section

/-- A037869: a(n) = (number of digits <=4)-(number of digits >4) in base 10 representation of n.

Offset 1, canonical program `A037869.P10536282920050209109`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037869 (n : ℕ) : ℤ :=
  A037869.P10536282920050209109.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A037869.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037897.P13729740448367622146

`A190592(n)-A290825(n)`
-/

namespace A037897.P13729740448367622146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190592 n - A290825 n

end

end A037897.P13729740448367622146

noncomputable section

/-- A037897: a(n) = (Greatest base 3 digit of n) - (least base 3 digit of n).

Offset 0, canonical program `A037897.P13729740448367622146`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A190592, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A037897 (n : ℕ) : ℤ :=
  A037897.P13729740448367622146.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A190592, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A037897.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A037913.P14316961981388322772

`val(A143051((n+1)²), 11)`
-/

namespace A037913.P14316961981388322772
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A143051 ((n + 1) ^ 2)).toNat 11

end

end A037913.P14316961981388322772

noncomputable section

/-- A037913: Number of i such that |d(i) - d(i-1)| = 1, where Sum_{i=0..m} d(i)*10^i is the base-10 representation of n.

Offset 1, canonical program `A037913.P14316961981388322772`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A037913 (n : ℕ) : ℤ :=
  (A037913.P14316961981388322772.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A037913.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037917.P18242967838997025563

`eq[0, A174340(1+n)]+1`
-/

namespace A037917.P18242967838997025563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174340 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A037917.P18242967838997025563

noncomputable section

/-- A037917: Numbers n such that the Fibonacci number F(n) is divisible by a square.

Offset 1, canonical program `A037917.P18242967838997025563`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. -/
def A037917 (n : ℕ) : ℤ :=
  (A037917.P18242967838997025563.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. -/
def A037917.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037918.P7428307511424955456

`eq[A104714(n), A109009(n)]`
-/

namespace A037918.P7428307511424955456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104714 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109009 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A037918.P7428307511424955456

noncomputable section

/-- A037918: Numbers n such that the Fibonacci number F(n) is squarefree.

Offset 1, canonical program `A037918.P7428307511424955456`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1091 terms. -/
def A037918 (n : ℕ) : ℤ :=
  (A037918.P7428307511424955456.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1091 terms. -/
def A037918.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037951.P17813764047485560527

`A001405(n)-A208355(n+1)`
-/

namespace A037951.P17813764047485560527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n - A208355 (n + 1)

end

end A037951.P17813764047485560527

noncomputable section

/-- A037951: a(n) = binomial(n, floor((n-3)/2)).

Offset 0, canonical program `A037951.P17813764047485560527`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. -/
def A037951 (n : ℕ) : ℤ :=
  A037951.P17813764047485560527.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. -/
def A037951.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037955.P15366265065769254851

`A001405(n)-A208355(n)`
-/

namespace A037955.P15366265065769254851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n - A208355 n

end

end A037955.P15366265065769254851

noncomputable section

/-- A037955: a(n) = binomial(n, floor(n/2)-1).

Offset 0, canonical program `A037955.P15366265065769254851`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. -/
def A037955 (n : ℕ) : ℤ :=
  A037955.P15366265065769254851.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. -/
def A037955.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A037966.P12715331042476464578

`n*A037965(n)`
-/

namespace A037966.P12715331042476464578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A037965 n

end

end A037966.P12715331042476464578

noncomputable section

/-- A037966: a(n) = n^2*binomial(2*n-2, n-1).

Offset 0, canonical program `A037966.P12715331042476464578`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A037965, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A037966 (n : ℕ) : ℤ :=
  A037966.P12715331042476464578.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A037965, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A037966.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A037972.P11514362699655504355

`A000217(n)*A037965(n)`
-/

namespace A037972.P11514362699655504355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n * A037965 n

end

end A037972.P11514362699655504355

noncomputable section

/-- A037972: a(n) = n^2*(n+1)*binomial(2*n-2, n-1)/2.

Offset 0, canonical program `A037972.P11514362699655504355`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A037965, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A037972 (n : ℕ) : ℤ :=
  A037972.P11514362699655504355.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A037965, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A037972.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A038094.P10633907635004351992

`(n+3)*A103904(n+2)`
-/

namespace A038094.P10633907635004351992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A103904 (n + 2)

end

end A038094.P10633907635004351992

noncomputable section

/-- A038094: Number of rooted graphs on n labeled nodes where the root has degree 2.

Offset 3, canonical program `A038094.P10633907635004351992`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038094 (n : ℕ) : ℤ :=
  A038094.P10633907635004351992.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038094.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A038139.P92478161767723614

`(A130883(n)*A147650(n+1))%9`
-/

namespace A038139.P92478161767723614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130883 n * A147650 (n + 1)) 9

end

end A038139.P92478161767723614

noncomputable section

/-- A038139: Order of n (mod 9).

Offset 1, canonical program `A038139.P92478161767723614`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038139 (n : ℕ) : ℤ :=
  A038139.P92478161767723614.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038139.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038148.P4181662354496362081

`A006047(A067029(n+1))*a(A028234(n+1)-1)` with `a(0)=1`
-/

namespace A038148.P4181662354496362081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006047 (A067029 (n + 1)).toNat * a (A028234 (n + 1) - 1).toNat

end

end A038148.P4181662354496362081

noncomputable section

/-- A038148: Number of 3-infinitary divisors of n: if n = Product p(i)^r(i) and d = Product p(i)^s(i), each s(i) has a digit a <= b in its ternary expansion everywhere that the corresponding r(i) has a digit b, then d is a 3-infinitary-divisor of n.

Offset 1, canonical program `A038148.P4181662354496362081`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A038148 (n : ℕ) : ℤ :=
  A038148.P4181662354496362081.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A038148.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A038167.P550872894812317595

`∑[A027656(n)]-A079998(n)`
-/

namespace A038167.P550872894812317595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A079998 n

end

end A038167.P550872894812317595

noncomputable section

/-- A038167: G.f.: x*(1+3*x+x^2)/((1-x^2)^2*(1-x^5)).

Offset 0, canonical program `A038167.P550872894812317595`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038167 (n : ℕ) : ℤ :=
  A038167.P550872894812317595.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038167.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038183.P17650465038200368135

`A001317(2*n)`
-/

namespace A038183.P17650465038200368135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001317 (2 * n)

end

end A038183.P17650465038200368135

noncomputable section

/-- A038183: One-dimensional cellular automaton 'sigma-minus' (Rule 90): 000,001,010,011,100,101,110,111 -> 0,1,0,1,1,0,1,0.

Offset 0, canonical program `A038183.P17650465038200368135`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038183 (n : ℕ) : ℤ :=
  A038183.P17650465038200368135.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038183.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A038387.P4721270746372343696

`gcd(2*A007913(2*(n+1)), A000578(n+1))`
-/

namespace A038387.P4721270746372343696
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A007913 (2 * (n + 1))) (A000578 (n + 1))

end

end A038387.P4721270746372343696

noncomputable section

/-- A038387: a(n) is the smallest number such that the arithmetic mean (A) and geometric mean (G) of n and a(n) are both integers.

Offset 1, canonical program `A038387.P4721270746372343696`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038387 (n : ℕ) : ℤ :=
  (A038387.P4721270746372343696.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038387.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038446.P6678898658749451377

`A007088(eq[5, a(and(n, n-1))+1])` with `a(0)=1, a(1)=0`
-/

namespace A038446.P6678898658749451377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A038446.P6678898658749451377

noncomputable section

/-- A038446: Sums of 4 distinct powers of 10.

Offset 1, canonical program `A038446.P6678898658749451377`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1365 terms. -/
def A038446 (n : ℕ) : ℤ :=
  A038446.P6678898658749451377.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1365 terms. -/
def A038446.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038447.P4607414645066330395

`A007088(eq[12, a(and(n, n-1))+1])` with `a(0)=7`
-/

namespace A038447.P4607414645066330395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f2 =>
  f2 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A038447.P4607414645066330395

noncomputable section

/-- A038447: Sums of 5 distinct powers of 10.

Offset 1, canonical program `A038447.P4607414645066330395`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3003 terms. -/
def A038447 (n : ℕ) : ℤ :=
  A038447.P4607414645066330395.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3003 terms. -/
def A038447.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038448.P9426707168826442422

`A007088(A023688(1+n))`
-/

namespace A038448.P9426707168826442422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A023688 (1 + n)).toNat

end

end A038448.P9426707168826442422

noncomputable section

/-- A038448: Sums of 6 distinct powers of 10.

Offset 1, canonical program `A038448.P9426707168826442422`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5005 terms. -/
def A038448 (n : ℕ) : ℤ :=
  A038448.P9426707168826442422.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5005 terms. -/
def A038448.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038449.P17780705603722431930

`A007088(A023689(n+1))`
-/

namespace A038449.P17780705603722431930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A023689 (n + 1)).toNat

end

end A038449.P17780705603722431930

noncomputable section

/-- A038449: Sums of 7 distinct powers of 10.

Offset 1, canonical program `A038449.P17780705603722431930`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6435 terms. -/
def A038449 (n : ℕ) : ℤ :=
  A038449.P17780705603722431930.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6435 terms. -/
def A038449.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038457.P2485690732092625385

`A040163(∑[n]+floor(acot(n)))`
-/

namespace A038457.P2485690732092625385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040163 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌊SequenceMachineLib.acot (n : ℝ)⌋).toNat

end

end A038457.P2485690732092625385

noncomputable section

/-- A038457: |First digit-last digit| for triangular numbers.

Offset 0, canonical program `A038457.P2485690732092625385`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. -/
def A038457 (n : ℕ) : ℤ :=
  A038457.P2485690732092625385.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. -/
def A038457.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038466.P7697430064753269519

`A003278(eq[4, A000120(n)]+1)-1`
-/

namespace A038466.P7697430064753269519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003278 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) - 1

end

end A038466.P7697430064753269519

noncomputable section

/-- A038466: Sums of 4 distinct powers of 3.

Offset 1, canonical program `A038466.P7697430064753269519`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 880 terms. -/
def A038466 (n : ℕ) : ℤ :=
  A038466.P7697430064753269519.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 880 terms. -/
def A038466.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038468.P11610894937929926258

`A005823(A023688(1+n)+1)/2`
-/

namespace A038468.P11610894937929926258
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005823 (A023688 (1 + n) + 1).toNat : ℚ) / 2

end

end A038468.P11610894937929926258

noncomputable section

/-- A038468: Sums of 6 distinct powers of 3.

Offset 1, canonical program `A038468.P11610894937929926258`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3003 terms. -/
def A038468 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A038468.P11610894937929926258.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3003 terms. -/
def A038468.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038471.P15695832334258013745

`A000695(eq[0, a(and(n, n-1))+1])` with `a(0)=-3`
-/

namespace A038471.P15695832334258013745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-3] fun n f2 =>
  f2 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A038471.P15695832334258013745

noncomputable section

/-- A038471: Sums of 3 distinct powers of 4.

Offset 1, canonical program `A038471.P15695832334258013745`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. -/
def A038471 (n : ℕ) : ℤ :=
  A038471.P15695832334258013745.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. -/
def A038471.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038473.P14007686864126302703

`A000695(eq[6, a(and(n, n-1))+1])` with `a(0)=1`
-/

namespace A038473.P14007686864126302703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A038473.P14007686864126302703

noncomputable section

/-- A038473: Sums of 5 distinct powers of 4.

Offset 1, canonical program `A038473.P14007686864126302703`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1613 terms. -/
def A038473 (n : ℕ) : ℤ :=
  A038473.P14007686864126302703.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1613 terms. -/
def A038473.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038477.P11853890613123713316

`A033042(A014313(1+n))`
-/

namespace A038477.P11853890613123713316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033042 (A014313 (1 + n)).toNat

end

end A038477.P11853890613123713316

noncomputable section

/-- A038477: Sums of 5 distinct powers of 5.

Offset 1, canonical program `A038477.P11853890613123713316`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1613 terms. -/
def A038477 (n : ℕ) : ℤ :=
  A038477.P11853890613123713316.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1613 terms. -/
def A038477.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038482.P10355400549018096806

`A033044(eq[16, A131136(n)])`
-/

namespace A038482.P10355400549018096806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131136 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033044 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A038482.P10355400549018096806

noncomputable section

/-- A038482: Sums of 3 distinct powers of 7.

Offset 1, canonical program `A038482.P10355400549018096806`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. -/
def A038482 (n : ℕ) : ℤ :=
  A038482.P10355400549018096806.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. -/
def A038482.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038483.P11163427702840003378

`A033044(eq[32, A131136(n)])`
-/

namespace A038483.P11163427702840003378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  32

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131136 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033044 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A038483.P11163427702840003378

noncomputable section

/-- A038483: Sums of 4 distinct powers of 7.

Offset 1, canonical program `A038483.P11163427702840003378`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 880 terms. -/
def A038483 (n : ℕ) : ℤ :=
  A038483.P11163427702840003378.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 880 terms. -/
def A038483.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038534.P10789016678078004537

`A001790(n)²`
-/

namespace A038534.P10789016678078004537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 n ^ 2

end

end A038534.P10789016678078004537

noncomputable section

/-- A038534: Numerators of coefficients of EllipticK/Pi.

Offset 0, canonical program `A038534.P10789016678078004537`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038534 (n : ℕ) : ℤ :=
  A038534.P10789016678078004537.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038534.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A038566.P5775218228113679093

`A002260(A169581(n+1))`
-/

namespace A038566.P5775218228113679093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A169581 (n + 1)).toNat

end

end A038566.P5775218228113679093

noncomputable section

/-- A038566: Numerators in canonical bijection from positive integers to positive rationals <= 1: arrange fractions by increasing denominator then by increasing numerator.

Offset 1, canonical program `A038566.P5775218228113679093`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A169581, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A038566 (n : ℕ) : ℤ :=
  A038566.P5775218228113679093.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A169581, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A038566.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A038567.P14329261901305470141

`A002024(A169581(n+1))`
-/

namespace A038567.P14329261901305470141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A169581 (n + 1)).toNat

end

end A038567.P14329261901305470141

noncomputable section

/-- A038567: Denominators in canonical bijection from positive integers to positive rationals <= 1.

Offset 0, canonical program `A038567.P14329261901305470141`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A169581, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A038567 (n : ℕ) : ℤ :=
  A038567.P14329261901305470141.a n

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A169581, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A038567.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A038570.P3791970673246993572

`A038554(A038554(n))`
-/

namespace A038570.P3791970673246993572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038554 (A038554 n).toNat

end

end A038570.P3791970673246993572

noncomputable section

/-- A038570: Second derivative of n.

Offset 0, canonical program `A038570.P3791970673246993572`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038570 (n : ℕ) : ℤ :=
  A038570.P3791970673246993572.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038570.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038571.P17544240998523291654

`1+a(A038554(n))` with `a(0)=0`
-/

namespace A038571.P17544240998523291654
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (A038554 n).toNat

end

end A038571.P17544240998523291654

noncomputable section

/-- A038571: Number of times n must be differentiated to reach 0.

Offset 0, canonical program `A038571.P17544240998523291654`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038571 (n : ℕ) : ℤ :=
  (A038571.P17544240998523291654.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038571.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038573.P5232786536822274358

`2^A000120(n)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A038573.P5232786536822274358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000120 n : ℤ) - 1

end

end A038573.P5232786536822274358

noncomputable section

/-- A038573: a(n) = 2^A000120(n) - 1.

Offset 0, canonical program `A038573.P5232786536822274358`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A038573.anchor (n : ℕ) : (A038573 n : ℚ) = (2 : ℚ) ^ (A000120 n : ℤ) - 1` in `Proof.A038.A038573`. -/
def A038573 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A038573.P5232786536822274358.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A038573.anchor (n : ℕ) : (A038573 n : ℚ) = (2 : ℚ) ^ (A000120 n : ℤ) - 1` in `Proof.A038.A038573`. -/
def A038573.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A038585.P5564166495363490604

`A002275(A000120(n+1))`
-/

namespace A038585.P5564166495363490604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (A000120 (n + 1)).toNat

end

end A038585.P5564166495363490604

noncomputable section

/-- A038585: Write n in binary, delete 0's.

Offset 1, canonical program `A038585.P5564166495363490604`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038585 (n : ℕ) : ℤ :=
  A038585.P5564166495363490604.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038585.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A038602.P11841758182200453414

`8*4^n-A051960(n+1)`
-/

namespace A038602.P11841758182200453414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * 4 ^ n : ℤ) - A051960 (n + 1)

end

end A038602.P11841758182200453414

noncomputable section

/-- A038602: One half of convolution of central binomial coefficients A000984(n) with A000984(n+2), n >= 0.

Offset 0, canonical program `A038602.P11841758182200453414`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. -/
def A038602 (n : ℕ) : ℤ :=
  A038602.P11841758182200453414.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. -/
def A038602.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038669.P190002021733234830

`∑[A304092(1+n)-1]`
-/

namespace A038669.P190002021733234830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304092 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038669.P190002021733234830

noncomputable section

/-- A038669: [ n/2 ]+[ n/3 ]+[ n/4 ]+[ n/7 ]+[ n/11 ]+[ n/18 ]+[ n/29 ]+[ n/47 ]+[ n/76 ]+[ n/123 ]+[ n/199 ]+... (using Lucas numbers A000032).

Offset 1, canonical program `A038669.P190002021733234830`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038669 (n : ℕ) : ℤ :=
  A038669.P190002021733234830.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038669.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038673.P17472097901610152432

`comp[A257238(n)-A010054(n)]`
-/

namespace A038673.P17472097901610152432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257238 n - A010054 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A038673.P17472097901610152432

noncomputable section

/-- A038673: Numbers that are not the difference between two positive cubes.

Offset 1, canonical program `A038673.P17472097901610152432`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038673 (n : ℕ) : ℤ :=
  (A038673.P17472097901610152432.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038673.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038734.P100886971277656856

`∑[∑[A038733(4+n)]]`
-/

namespace A038734.P100886971277656856
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038733 (4 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038734.P100886971277656856

noncomputable section

/-- A038734: T(n,n-5), array T as in A038730.

Offset 5, canonical program `A038734.P100886971277656856`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 235 terms. -/
def A038734 (n : ℕ) : ℤ :=
  A038734.P100886971277656856.a (n - 5)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 235 terms. -/
def A038734.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038741.P16649984910025807284

`∑[A038733(4+n)]`
-/

namespace A038741.P16649984910025807284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038733 (4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A038741.P16649984910025807284

noncomputable section

/-- A038741: T(n,n-4), array T as in A038738.

Offset 4, canonical program `A038741.P16649984910025807284`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. -/
def A038741 (n : ℕ) : ℤ :=
  A038741.P16649984910025807284.a (n - 4)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. -/
def A038741.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038800.P14492955848077110763

`Δ[A099801(A004273(2*n)+n)]`
-/

namespace A038800.P14492955848077110763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 (A004273 (2 * n) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A038800.P14492955848077110763

noncomputable section

/-- A038800: Number of primes between 10n and 10n+9.

Offset 0, canonical program `A038800.P14492955848077110763`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A038800 (n : ℕ) : ℤ :=
  A038800.P14492955848077110763.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. -/
def A038800.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038812.P17631679600982750051

`A028505(10*(n+1))`
-/

namespace A038812.P17631679600982750051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028505 (10 * (n + 1))

end

end A038812.P17631679600982750051

noncomputable section

/-- A038812: Number of primes less than 1000n.

Offset 1, canonical program `A038812.P17631679600982750051`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038812 (n : ℕ) : ℤ :=
  A038812.P17631679600982750051.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A038812.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A038822.P13838086464784480300

`A028505(n+1)%A028505(A000038(n)+n)`
-/

namespace A038822.P13838086464784480300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028505 (n + 1)) (A028505 (A000038 n + (n : ℤ)).toNat)

end

end A038822.P13838086464784480300

noncomputable section

/-- A038822: Number of primes between 100n and 100n+99.

Offset 0, canonical program `A038822.P13838086464784480300`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038822 (n : ℕ) : ℤ :=
  A038822.P13838086464784480300.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038822.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038879.P8445411459541825881

`∪[A141179(n+1), A141180(n+1)]`
-/

namespace A038879.P8445411459541825881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A038879.P8445411459541825881

noncomputable section

/-- A038879: 10 is a square mod p.

Offset 1, canonical program `A038879.P8445411459541825881`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038879 (n : ℕ) : ℤ :=
  (A038879.P8445411459541825881.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038879.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038885.P1081896548675431260

`∪[A141190(n+1), A141191(n+1)]`
-/

namespace A038885.P1081896548675431260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A038885.P1081896548675431260

noncomputable section

/-- A038885: 14 is a square mod p.

Offset 1, canonical program `A038885.P1081896548675431260`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038885 (n : ℕ) : ℤ :=
  (A038885.P1081896548675431260.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038885.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038890.P15470175569637615505

`p?[or(n+1, -A035199(n+1))]`
-/

namespace A038890.P15470175569637615505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (-A035199 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A038890.P15470175569637615505

noncomputable section

/-- A038890: Primes p such that 17 is not a square mod p.

Offset 1, canonical program `A038890.P15470175569637615505`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 622 terms. -/
def A038890 (n : ℕ) : ℤ :=
  A038890.P15470175569637615505.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 622 terms. -/
def A038890.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038893.P16828637796502352315

`∪[A139492(n+1), A141160(n+1)]`
-/

namespace A038893.P16828637796502352315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A038893.P16828637796502352315

noncomputable section

/-- A038893: Odd primes p such that 21 is a square mod p.

Offset 1, canonical program `A038893.P16828637796502352315`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038893 (n : ℕ) : ℤ :=
  (A038893.P16828637796502352315.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038893.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038898.P1343728294535858957

`p?[A000007(n)-A009001(n)*A011586(n)]`
-/

namespace A038898.P1343728294535858957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A009001 n * A011586 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A038898.P1343728294535858957

noncomputable section

/-- A038898: Primes p such that 23 is not a square mod p.

Offset 1, canonical program `A038898.P1343728294535858957`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 617 terms. -/
def A038898 (n : ℕ) : ℤ :=
  A038898.P1343728294535858957.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 617 terms. -/
def A038898.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038904.P8275158286135502571

`p?[eq[-A226162(n), A322796(n)]-30]`
-/

namespace A038904.P8275158286135502571
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A226162 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322796 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j = f3 j) n : ℤ) - 30

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A038904.P8275158286135502571

noncomputable section

/-- A038904: Primes p such that 30 is not a square mod p.

Offset 1, canonical program `A038904.P8275158286135502571`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 623 terms. -/
def A038904 (n : ℕ) : ℤ :=
  A038904.P8275158286135502571.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 623 terms. -/
def A038904.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038912.P15475987441087132189

`p?[eq[A175629(n), A226162(2*n)]]`
-/

namespace A038912.P15475987441087132189
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175629 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226162 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A038912.P15475987441087132189

noncomputable section

/-- A038912: Primes p such that 35 is not a square mod p.

Offset 1, canonical program `A038912.P15475987441087132189`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A038912 (n : ℕ) : ℤ :=
  (A038912.P15475987441087132189.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A038912.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A038991.P10290637620050896521

`∑{d}[n+1, A000290(#)*A027847((n+1)/#)]`
-/

namespace A038991.P10290637620050896521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000290 d * A027847 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A038991.P10290637620050896521

noncomputable section

/-- A038991: Number of sublattices of index n in generic 4-dimensional lattice.

Offset 1, canonical program `A038991.P10290637620050896521`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038991 (n : ℕ) : ℤ :=
  A038991.P10290637620050896521.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A038991.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039011.P18413047402145941160

`eq[A064692(A072960(n+1)), A110592(n)]`
-/

namespace A039011.P18413047402145941160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064692 (A072960 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110592 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039011.P18413047402145941160

noncomputable section

/-- A039011: Numbers whose base-5 representation has the same number of 1's and 3's.

Offset 1, canonical program `A039011.P18413047402145941160`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 339 terms. -/
def A039011 (n : ℕ) : ℤ :=
  (A039011.P18413047402145941160.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 339 terms. -/
def A039011.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039112.P5981894528457927012

`eq[A055641(n), A268643(n)]`
-/

namespace A039112.P5981894528457927012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268643 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039112.P5981894528457927012

noncomputable section

/-- A039112: Numbers whose base-10 representation has the same number of 0's and 1's.

Offset 1, canonical program `A039112.P5981894528457927012`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039112 (n : ℕ) : ℤ :=
  (A039112.P5981894528457927012.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039112.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039113.P256254239457304598

`eq[A055641(n), A316863(n)]`
-/

namespace A039113.P256254239457304598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039113.P256254239457304598

noncomputable section

/-- A039113: Numbers whose base-10 representation has the same number of 0's and 2's.

Offset 1, canonical program `A039113.P256254239457304598`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039113 (n : ℕ) : ℤ :=
  (A039113.P256254239457304598.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039113.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039114.P7121927793538242622

`eq[A055641(n), A316864(n)]`
-/

namespace A039114.P7121927793538242622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316864 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039114.P7121927793538242622

noncomputable section

/-- A039114: Numbers whose base-10 representation has the same number of 0's and 3's.

Offset 1, canonical program `A039114.P7121927793538242622`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039114 (n : ℕ) : ℤ :=
  (A039114.P7121927793538242622.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039114.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039115.P1779926466169790345

`eq[A055641(n), A316865(n)]`
-/

namespace A039115.P1779926466169790345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316865 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039115.P1779926466169790345

noncomputable section

/-- A039115: Numbers whose base-10 representation has the same number of 0's and 4's.

Offset 1, canonical program `A039115.P1779926466169790345`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039115 (n : ℕ) : ℤ :=
  (A039115.P1779926466169790345.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039115.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039116.P8915378216429723189

`eq[A055641(n), A316866(n)]`
-/

namespace A039116.P8915378216429723189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316866 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039116.P8915378216429723189

noncomputable section

/-- A039116: Numbers whose base-10 representation has the same number of 0's and 5's.

Offset 1, canonical program `A039116.P8915378216429723189`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039116 (n : ℕ) : ℤ :=
  (A039116.P8915378216429723189.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039116.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039117.P6634660445893149217

`eq[A055641(n), A316867(n)]`
-/

namespace A039117.P6634660445893149217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316867 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039117.P6634660445893149217

noncomputable section

/-- A039117: Numbers whose base-10 representation has the same number of 0's and 6's.

Offset 1, canonical program `A039117.P6634660445893149217`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039117 (n : ℕ) : ℤ :=
  (A039117.P6634660445893149217.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039117.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039118.P18080473160613273167

`eq[A055641(n), A316868(n)]`
-/

namespace A039118.P18080473160613273167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316868 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039118.P18080473160613273167

noncomputable section

/-- A039118: Numbers whose base-10 representation has the same number of 0's and 7's.

Offset 1, canonical program `A039118.P18080473160613273167`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039118 (n : ℕ) : ℤ :=
  (A039118.P18080473160613273167.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5292 terms. -/
def A039118.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039402.P8415178400949058947

`∩[A011531(n+1), A039120(n+1)]`
-/

namespace A039402.P8415178400949058947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011531 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039120 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039402.P8415178400949058947

noncomputable section

/-- A039402: Numbers whose base-10 representation has the same nonzero number of 1's and 2's.

Offset 1, canonical program `A039402.P8415178400949058947`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2265 terms. -/
def A039402 (n : ℕ) : ℤ :=
  (A039402.P8415178400949058947.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2265 terms. -/
def A039402.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039403.P15740295842774305992

`∩[A011533(n+1), A039121(n+1)]`
-/

namespace A039403.P15740295842774305992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039121 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039403.P15740295842774305992

noncomputable section

/-- A039403: Numbers whose base-10 representation has the same nonzero number of 1's and 3's.

Offset 1, canonical program `A039403.P15740295842774305992`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3542 terms. -/
def A039403 (n : ℕ) : ℤ :=
  (A039403.P15740295842774305992.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3542 terms. -/
def A039403.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039405.P17652400312243576433

`∩[A011535(n+1), A039123(n+1)]`
-/

namespace A039405.P17652400312243576433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039123 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039405.P17652400312243576433

noncomputable section

/-- A039405: Numbers whose base-10 representation has the same nonzero number of 1's and 5's.

Offset 1, canonical program `A039405.P17652400312243576433`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3542 terms. -/
def A039405 (n : ℕ) : ℤ :=
  (A039405.P17652400312243576433.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3542 terms. -/
def A039405.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039406.P1847135189155810694

`∩[A011536(n+1), A039124(n+1)]`
-/

namespace A039406.P1847135189155810694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039124 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039406.P1847135189155810694

noncomputable section

/-- A039406: Numbers whose base-10 representation has the same nonzero number of 1's and 6's.

Offset 1, canonical program `A039406.P1847135189155810694`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3353 terms. -/
def A039406 (n : ℕ) : ℤ :=
  (A039406.P1847135189155810694.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3353 terms. -/
def A039406.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039407.P3529670576331872352

`∩[A011537(n+1), A039125(n+1)]`
-/

namespace A039407.P3529670576331872352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039407.P3529670576331872352

noncomputable section

/-- A039407: Numbers whose base-10 representation has the same nonzero number of 1's and 7's.

Offset 1, canonical program `A039407.P3529670576331872352`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3353 terms. -/
def A039407 (n : ℕ) : ℤ :=
  (A039407.P3529670576331872352.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3353 terms. -/
def A039407.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039408.P8171368045936077793

`∩[A011538(n+1), A039126(n+1)]`
-/

namespace A039408.P8171368045936077793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011538 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039408.P8171368045936077793

noncomputable section

/-- A039408: Numbers whose base-10 representation has the same nonzero number of 1's and 8's.

Offset 1, canonical program `A039408.P8171368045936077793`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3352 terms. -/
def A039408 (n : ℕ) : ℤ :=
  (A039408.P8171368045936077793.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3352 terms. -/
def A039408.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039409.P1683326481173403432

`∩[A011531(n+1), A039127(n+1)]`
-/

namespace A039409.P1683326481173403432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011531 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039409.P1683326481173403432

noncomputable section

/-- A039409: Numbers whose base-10 representation has the same nonzero number of 1's and 9's.

Offset 1, canonical program `A039409.P1683326481173403432`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1843 terms. -/
def A039409 (n : ℕ) : ℤ :=
  (A039409.P1683326481173403432.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1843 terms. -/
def A039409.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039410.P9900228273809720722

`∩[A011533(n+1), A039128(n+1)]`
-/

namespace A039410.P9900228273809720722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039128 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039410.P9900228273809720722

noncomputable section

/-- A039410: Numbers whose base-10 representation has the same nonzero number of 2's and 3's.

Offset 1, canonical program `A039410.P9900228273809720722`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039410 (n : ℕ) : ℤ :=
  (A039410.P9900228273809720722.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039410.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039412.P2176753813578698199

`∩[A011535(n+1), A039130(n+1)]`
-/

namespace A039412.P2176753813578698199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039130 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039412.P2176753813578698199

noncomputable section

/-- A039412: Numbers whose base-10 representation has the same nonzero number of 2's and 5's.

Offset 1, canonical program `A039412.P2176753813578698199`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039412 (n : ℕ) : ℤ :=
  (A039412.P2176753813578698199.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039412.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039413.P6162690583686503902

`∩[A011536(n+1), A039131(n+1)]`
-/

namespace A039413.P6162690583686503902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039131 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039413.P6162690583686503902

noncomputable section

/-- A039413: Numbers whose base-10 representation has the same nonzero number of 2's and 6's.

Offset 1, canonical program `A039413.P6162690583686503902`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039413 (n : ℕ) : ℤ :=
  (A039413.P6162690583686503902.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039413.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039414.P14470572216190610609

`∩[A011537(n+1), A039132(n+1)]`
-/

namespace A039414.P14470572216190610609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039132 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039414.P14470572216190610609

noncomputable section

/-- A039414: Numbers whose base-10 representation has the same nonzero number of 2's and 7's.

Offset 1, canonical program `A039414.P14470572216190610609`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039414 (n : ℕ) : ℤ :=
  (A039414.P14470572216190610609.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039414.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039415.P17237837966761847788

`∩[A011538(n+1), A039133(n+1)]`
-/

namespace A039415.P17237837966761847788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011538 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039133 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039415.P17237837966761847788

noncomputable section

/-- A039415: Numbers whose base-10 representation has the same nonzero number of 2's and 8's.

Offset 1, canonical program `A039415.P17237837966761847788`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039415 (n : ℕ) : ℤ :=
  (A039415.P17237837966761847788.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1808 terms. -/
def A039415.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039418.P1366118184551076561

`∩[A011535(n+1), A039136(n+1)]`
-/

namespace A039418.P1366118184551076561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039136 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039418.P1366118184551076561

noncomputable section

/-- A039418: Numbers whose base-10 representation has the same nonzero number of 3's and 5's.

Offset 1, canonical program `A039418.P1366118184551076561`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1572 terms. -/
def A039418 (n : ℕ) : ℤ :=
  (A039418.P1366118184551076561.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1572 terms. -/
def A039418.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039419.P7462469073655692770

`∩[A011536(n+1), A039137(n+1)]`
-/

namespace A039419.P7462469073655692770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039137 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039419.P7462469073655692770

noncomputable section

/-- A039419: Numbers whose base-10 representation has the same nonzero number of 3's and 6's.

Offset 1, canonical program `A039419.P7462469073655692770`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1572 terms. -/
def A039419 (n : ℕ) : ℤ :=
  (A039419.P7462469073655692770.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1572 terms. -/
def A039419.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039420.P17081233854631710980

`∩[A011533(n+1), A039138(n+1)]`
-/

namespace A039420.P17081233854631710980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039138 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039420.P17081233854631710980

noncomputable section

/-- A039420: Numbers whose base-10 representation has the same nonzero number of 3's and 7's.

Offset 1, canonical program `A039420.P17081233854631710980`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1571 terms. -/
def A039420 (n : ℕ) : ℤ :=
  (A039420.P17081233854631710980.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1571 terms. -/
def A039420.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039421.P10239379647912935684

`∩[A011533(n+1), A039139(n+1)]`
-/

namespace A039421.P10239379647912935684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039421.P10239379647912935684

noncomputable section

/-- A039421: Numbers whose base-10 representation has the same nonzero number of 3's and 8's.

Offset 1, canonical program `A039421.P10239379647912935684`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1571 terms. -/
def A039421 (n : ℕ) : ℤ :=
  (A039421.P10239379647912935684.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1571 terms. -/
def A039421.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039422.P3003242442274941271

`∩[A011533(n+1), A039140(n+1)]`
-/

namespace A039422.P3003242442274941271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039422.P3003242442274941271

noncomputable section

/-- A039422: Numbers whose base-10 representation has the same nonzero number of 3's and 9's.

Offset 1, canonical program `A039422.P3003242442274941271`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1571 terms. -/
def A039422 (n : ℕ) : ℤ :=
  (A039422.P3003242442274941271.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1571 terms. -/
def A039422.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039430.P7399236189774878461

`∩[A011535(n+1), A039148(n+1)]`
-/

namespace A039430.P7399236189774878461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039430.P7399236189774878461

noncomputable section

/-- A039430: Numbers whose base-10 representation has the same nonzero number of 5's and 8's.

Offset 1, canonical program `A039430.P7399236189774878461`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1556 terms. -/
def A039430 (n : ℕ) : ℤ :=
  (A039430.P7399236189774878461.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1556 terms. -/
def A039430.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039432.P9652476414258714487

`∩[A011536(n+1), A039150(n+1)]`
-/

namespace A039432.P9652476414258714487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039432.P9652476414258714487

noncomputable section

/-- A039432: Numbers whose base-10 representation has the same nonzero number of 6's and 7's.

Offset 1, canonical program `A039432.P9652476414258714487`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1556 terms. -/
def A039432 (n : ℕ) : ℤ :=
  (A039432.P9652476414258714487.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1556 terms. -/
def A039432.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039433.P8533780217810886953

`∩[A011536(n+1), A039151(n+1)]`
-/

namespace A039433.P8533780217810886953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039433.P8533780217810886953

noncomputable section

/-- A039433: Numbers whose base-10 representation has the same nonzero number of 6's and 8's.

Offset 1, canonical program `A039433.P8533780217810886953`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1556 terms. -/
def A039433 (n : ℕ) : ℤ :=
  (A039433.P8533780217810886953.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1556 terms. -/
def A039433.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039434.P5326896242687316667

`∩[A011536(n+1), A039152(n+1)]`
-/

namespace A039434.P5326896242687316667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039152 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A039434.P5326896242687316667

noncomputable section

/-- A039434: Numbers whose base-10 representation has the same nonzero number of 6's and 9's.

Offset 1, canonical program `A039434.P5326896242687316667`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1555 terms. -/
def A039434 (n : ℕ) : ℤ :=
  (A039434.P5326896242687316667.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1555 terms. -/
def A039434.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039634.P12108157023021413697

`floor((n+1)/gcd(A034008(n), A292599(n+1)))`
-/

namespace A039634.P12108157023021413697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / (Int.gcd (A034008 n) (A292599 (n + 1)) : ℚ)⌋

end

end A039634.P12108157023021413697

noncomputable section

/-- A039634: Fixed point of "n -> n/2 or (n-1)/2 until result is prime".

Offset 1, canonical program `A039634.P12108157023021413697`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A039634 (n : ℕ) : ℤ :=
  A039634.P12108157023021413697.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. -/
def A039634.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039635.P9559047743557119153

`A006530(a(floor(n/2))*A118136(n))` with `a(0)=1`
-/

namespace A039635.P9559047743557119153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006530 (a ⌊(n : ℚ) / 2⌋.toNat * A118136 n).toNat

end

end A039635.P9559047743557119153

noncomputable section

/-- A039635: Fixed point of "n -> n/2 or (n+1)/2 until result is prime".

Offset 1, canonical program `A039635.P9559047743557119153`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 456 terms. -/
def A039635 (n : ℕ) : ℤ :=
  A039635.P9559047743557119153.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 456 terms. -/
def A039635.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039637.P13487055312355376623

`a(floor(n/2))%A067558(n+1)+1` with `a(0)=1, a(1)=1`
-/

namespace A039637.P13487055312355376623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.tmod (a ⌊(n : ℚ) / 2⌋.toNat) (A067558 (n + 1)) + 1

end

end A039637.P13487055312355376623

noncomputable section

/-- A039637: Number of steps to fixed point of "n -> n/2 or (n+1)/2 until result is prime".

Offset 1, canonical program `A039637.P13487055312355376623`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039637 (n : ℕ) : ℤ :=
  A039637.P13487055312355376623.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039637.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039660.P4420970072277421946

`∑[A045445(A065033(n))]`
-/

namespace A039660.P4420970072277421946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045445 (A065033 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A039660.P4420970072277421946

noncomputable section

/-- A039660: Related to enumeration of edge-rooted catafusenes.

Offset 1, canonical program `A039660.P4420970072277421946`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 295 terms. -/
def A039660 (n : ℕ) : ℤ :=
  A039660.P4420970072277421946.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 295 terms. -/
def A039660.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039723.P5851905124382503569

`fo[A073835(n)]`
-/

namespace A039723.P5851905124382503569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073835 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A039723.P5851905124382503569

noncomputable section

/-- A039723: Numbers in base -10.

Offset 0, canonical program `A039723.P5851905124382503569`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 910 terms. -/
def A039723 (n : ℕ) : ℤ :=
  (A039723.P5851905124382503569.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 910 terms. -/
def A039723.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039725.P16560108256812213884

`A173490(n+1)/2`
-/

namespace A039725.P16560108256812213884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173490 (n + 1) : ℚ) / 2

end

end A039725.P16560108256812213884

noncomputable section

/-- A039725: Even abundant numbers divided by 2.

Offset 1, canonical program `A039725.P16560108256812213884`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A173490, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A039725 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A039725.P16560108256812213884.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A173490, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A039725.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A039727.P15659781134038850177

`((n+1)*A050821(A028310(n)))%A005408(n)`
-/

namespace A039727.P15659781134038850177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1 : ℤ) * A050821 (A028310 n).toNat) (A005408 n)

end

end A039727.P15659781134038850177

noncomputable section

/-- A039727: [ Even numbers in the sequence generated by b(n)=|b(n-1)+2b(n-2)-n| ], divided by 2.

Offset 1, canonical program `A039727.P15659781134038850177`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039727 (n : ℕ) : ℤ :=
  A039727.P15659781134038850177.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039727.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039728.P7910760847307526251

`A050823(1+n)/2`
-/

namespace A039728.P7910760847307526251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050823 (1 + n) : ℚ) / 2

end

end A039728.P7910760847307526251

noncomputable section

/-- A039728: (Even numbers in Hofstadter Q-sequence)/2.

Offset 1, canonical program `A039728.P7910760847307526251`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039728 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A039728.P7910760847307526251.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039728.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039736.P7194080173085563073

`∑{p}[A040976(n+1), A010051(#)]`
-/

namespace A039736.P7194080173085563073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A010051 p

end

end A039736.P7194080173085563073

noncomputable section

/-- A039736: a(n) = number of primes q<p having (p mod q) = 2, where p = n-th prime.

Offset 1, canonical program `A039736.P7194080173085563073`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9602 terms. -/
def A039736 (n : ℕ) : ℤ :=
  A039736.P7194080173085563073.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9602 terms. -/
def A039736.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039738.P13508271080770703887

`∑{p}[A040976(n+1)-2, A354354(#)]`
-/

namespace A039738.P13508271080770703887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A354354 p

end

end A039738.P13508271080770703887

noncomputable section

/-- A039738: a(n)=number of primes q<p having (p mod q)=4, where p=n-th prime.

Offset 1, canonical program `A039738.P13508271080770703887`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6544 terms. -/
def A039738 (n : ℕ) : ℤ :=
  A039738.P13508271080770703887.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6544 terms. -/
def A039738.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039769.P9411596185916552793

`lt[1, A318828(n+2)%(n+1)]+2`
-/

namespace A039769.P9411596185916552793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A318828 (n + 2)) (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A039769.P9411596185916552793

noncomputable section

/-- A039769: Composite integers k such that gcd(phi(k), k - 1) > 1.

Offset 1, canonical program `A039769.P9411596185916552793`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039769 (n : ℕ) : ℤ :=
  (A039769.P9411596185916552793.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039769.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039913.P15406212472898835494

`A108037(n)+A098356(n)`
-/

namespace A039913.P15406212472898835494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108037 n + A098356 n

end

end A039913.P15406212472898835494

noncomputable section

/-- A039913: Triangular "Fibonacci array".

Offset 0, canonical program `A039913.P15406212472898835494`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039913 (n : ℕ) : ℤ :=
  A039913.P15406212472898835494.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039913.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039955.P18334363973786166816

`eq[1, A105570(n)+A010873(n)]`
-/

namespace A039955.P18334363973786166816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n + A010873 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A039955.P18334363973786166816

noncomputable section

/-- A039955: Squarefree numbers congruent to 1 (mod 4).

Offset 1, canonical program `A039955.P18334363973786166816`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039955 (n : ℕ) : ℤ :=
  (A039955.P18334363973786166816.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039955.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039956.P6592204116604427737

`2*A056911(n+1)`
-/

namespace A039956.P6592204116604427737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A056911 (n + 1)

end

end A039956.P6592204116604427737

noncomputable section

/-- A039956: Even squarefree numbers.

Offset 1, canonical program `A039956.P6592204116604427737`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056911, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A039956 (n : ℕ) : ℤ :=
  A039956.P6592204116604427737.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056911, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A039956.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A039957.P1685131244349745100

`eq[A010873(n+1), A105570(n)]`
-/

namespace A039957.P1685131244349745100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A039957.P1685131244349745100

noncomputable section

/-- A039957: Squarefree numbers congruent to 3 mod 4.

Offset 1, canonical program `A039957.P1685131244349745100`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039957 (n : ℕ) : ℤ :=
  (A039957.P1685131244349745100.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039957.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A039975.P14961801530530894059

`A006318(n)%3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A039975.P14961801530530894059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006318 n) 3

end

end A039975.P14961801530530894059

noncomputable section

/-- A039975: An example of a d-perfect sequence: a(n) = A006318(n-1) mod 3.

Offset 1, canonical program `A039975.P14961801530530894059`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A039975 (n : ℕ) : ℤ :=
  A039975.P14961801530530894059.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A039975.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A039985.P12648521438215909424

`xor(A011655(n), A039983(n+1))`
-/

namespace A039985.P12648521438215909424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A011655 n) (A039983 (n + 1))

end

end A039985.P12648521438215909424

noncomputable section

/-- A039985: An example of a d-perfect sequence.

Offset 1, canonical program `A039985.P12648521438215909424`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039985 (n : ℕ) : ℤ :=
  A039985.P12648521438215909424.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A039985.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A040164.P3745061718925245902

`A040163(A000040(n+1))`
-/

namespace A040164.P3745061718925245902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040163 (A000040 (n + 1)).toNat

end

end A040164.P3745061718925245902

noncomputable section

/-- A040164: |First digit - last digit| for n-th prime.

Offset 1, canonical program `A040164.P3745061718925245902`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A040163, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A040164 (n : ℕ) : ℤ :=
  A040164.P3745061718925245902.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A040163, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A040164.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A041001.P7868168025577261724

`A042941(n+1)-A038845(n+1)`
-/

namespace A041001.P7868168025577261724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042941 (n + 1) - A038845 (n + 1)

end

end A041001.P7868168025577261724

noncomputable section

/-- A041001: Convolution of A000108(n+1), n >= 0, (Catalan numbers) with A038845 (3-fold convolution of powers of 4).

Offset 0, canonical program `A041001.P7868168025577261724`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 158 terms. -/
def A041001 (n : ℕ) : ℤ :=
  A041001.P7868168025577261724.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 158 terms. -/
def A041001.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A042939.P563178382816472669

`A040997(A000040(n+1))`
-/

namespace A042939.P563178382816472669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040997 (A000040 (n + 1)).toNat

end

end A042939.P563178382816472669

noncomputable section

/-- A042939: Absolute values between digits of primes.

Offset 1, canonical program `A042939.P563178382816472669`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A040997, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A042939 (n : ℕ) : ℤ :=
  A042939.P563178382816472669.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A040997, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A042939.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A042940.P12043076476543854168

`C(n+4, 2)*((n+8)*A001700(2)*4^(n+1)-A002457(n+4)/2)/A002457(2)`
-/

namespace A042940.P12043076476543854168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 4) 2 : ℚ) * (((n + 8 : ℤ) * A001700 2 * (4 ^ (n + 1) : ℤ) : ℚ) - (A002457 (n + 4) : ℚ) / 2) / (A002457 2 : ℚ)

end

end A042940.P12043076476543854168

noncomputable section

/-- A042940: Convolution of Catalan numbers A000108(n+1), n >= 0, with A038846.

Offset 0, canonical program `A042940.P12043076476543854168`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A042940 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A042940.P12043076476543854168.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A042940.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A042942.P7773469861340243061

`A001083(n+3)-1`
-/

namespace A042942.P7773469861340243061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001083 (n + 3) - 1

end

end A042942.P7773469861340243061

noncomputable section

/-- A042942: From substitutional generation of Kolakoski sequence (A000002).

Offset 1, canonical program `A042942.P7773469861340243061`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001083, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A042942 (n : ℕ) : ℤ :=
  A042942.P7773469861340243061.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001083, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A042942.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A042962.P10858511326811017970

`∑[A042951(n)]`
-/

namespace A042962.P10858511326811017970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A042962.P10858511326811017970

noncomputable section

/-- A042962: The sequence e when b=[ 1,0,1,0,1,0,1,0,... ].

Offset 0, canonical program `A042962.P10858511326811017970`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A042962 (n : ℕ) : ℤ :=
  A042962.P10858511326811017970.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A042962.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A042986.P11013070106792504483

`∪[A003631(n+1), A045349(n+1)]`
-/

namespace A042986.P11013070106792504483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003631 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045349 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A042986.P11013070106792504483

noncomputable section

/-- A042986: Primes congruent to {0, 1, 2, 3} mod 5.

Offset 1, canonical program `A042986.P11013070106792504483`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A042986 (n : ℕ) : ℤ :=
  (A042986.P11013070106792504483.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A042986.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A042989.P12066112418713372453

`∪[A045325(n+1), A042995(n+1)]`
-/

namespace A042989.P12066112418713372453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045325 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A042989.P12066112418713372453

noncomputable section

/-- A042989: Primes congruent to {0, 2, 3, 4, 5} mod 7.

Offset 1, canonical program `A042989.P12066112418713372453`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A042989 (n : ℕ) : ℤ :=
  (A042989.P12066112418713372453.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A042989.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A042994.P13618748023607742261

`∪[A042995(n+1), A045342(n+1)]`
-/

namespace A042994.P13618748023607742261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A042994.P13618748023607742261

noncomputable section

/-- A042994: Primes congruent to {0, 1, 2, 3, 5} (mod 7).

Offset 1, canonical program `A042994.P13618748023607742261`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A042994 (n : ℕ) : ℤ :=
  (A042994.P13618748023607742261.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A042994.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043290.P10258835075994519670

`val(A309002(n+1), 17)!`
-/

namespace A043290.P10258835075994519670
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (A309002 (n + 1)).toNat 17)

end

end A043290.P10258835075994519670

noncomputable section

/-- A043290: Maximum run length in the base-16 representation of n.

Offset 1, canonical program `A043290.P10258835075994519670`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 255 terms. -/
def A043290 (n : ℕ) : ℤ :=
  (A043290.P10258835075994519670.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 255 terms. -/
def A043290.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043321.P15318737483453569759

`eq[1, A077267(1+n)]+1`
-/

namespace A043321.P15318737483453569759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077267 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A043321.P15318737483453569759

noncomputable section

/-- A043321: Numbers having one 0 in base 3.

Offset 1, canonical program `A043321.P15318737483453569759`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1842 terms. -/
def A043321 (n : ℕ) : ℤ :=
  (A043321.P15318737483453569759.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1842 terms. -/
def A043321.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043322.P8664074313883487690

`eq[2, A077267(n)]`
-/

namespace A043322.P8664074313883487690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077267 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043322.P8664074313883487690

noncomputable section

/-- A043322: Numbers having two 0's in base 3.

Offset 1, canonical program `A043322.P8664074313883487690`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2859 terms. -/
def A043322 (n : ℕ) : ℤ :=
  (A043322.P8664074313883487690.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2859 terms. -/
def A043322.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043323.P2093063513859892722

`eq[3, A077267(n)]`
-/

namespace A043323.P2093063513859892722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077267 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043323.P2093063513859892722

noncomputable section

/-- A043323: Numbers having three 0's in base 3.

Offset 1, canonical program `A043323.P2093063513859892722`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2587 terms. -/
def A043323 (n : ℕ) : ℤ :=
  (A043323.P2093063513859892722.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2587 terms. -/
def A043323.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043324.P7627907059545154542

`eq[4, A077267(n)]`
-/

namespace A043324.P7627907059545154542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077267 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043324.P7627907059545154542

noncomputable section

/-- A043324: Numbers having four 0's in base 3.

Offset 1, canonical program `A043324.P7627907059545154542`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1479 terms. -/
def A043324 (n : ℕ) : ℤ :=
  (A043324.P7627907059545154542.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1479 terms. -/
def A043324.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A043348.P3016440459944543376

`eq[4, A000120(A292373(n))]`
-/

namespace A043348.P3016440459944543376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A292373 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A043348.P3016440459944543376

noncomputable section

/-- A043348: Numbers having four 3's in base 4.

Offset 1, canonical program `A043348.P3016440459944543376`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2881 terms. -/
def A043348 (n : ℕ) : ℤ :=
  (A043348.P3016440459944543376.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2881 terms. -/
def A043348.provenance : SequenceMachineLib.Provenance := .conjectured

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

