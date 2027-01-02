import SequenceMachineLib.Basic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C011
import Seq.B000.C028
import Seq.B000.C044
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C010
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001

/-!
# Canonical definitions

Each definition is given by its canonical program and only uses definitions written before it.
-/

/-! ## A374473.P16675953149575422784

`∪[A026424(n+1), A066427(n+1)]`
-/

namespace A374473.P16675953149575422784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026424 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A374473.P16675953149575422784

noncomputable section

/-- A374473: Numbers k such that bigomega(k) and A064547(k) are not both even, where A064547 is the count of 1-bits in the exponents of the prime factorization of n, and bigomega is the number of prime factors of n (with multiplicity).

Offset 1, canonical program `A374473.P16675953149575422784`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A374473 (n : ℕ) : ℤ :=
  (A374473.P16675953149575422784.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A374473.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A375034.P14557958102364292036

`A375032(n+1)-A375033(n+1)`
-/

namespace A375034.P14557958102364292036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375032 (n + 1) - A375033 (n + 1)

end

end A375034.P14557958102364292036

noncomputable section

/-- A375034: The difference between the maximum odd exponent and the maximum even exponent in the prime factorization of n, where 0 is assigned to each maximum exponent if no such exponent exists.

Offset 1, canonical program `A375034.P14557958102364292036`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A375032, A375033, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A375034 (n : ℕ) : ℤ :=
  A375034.P14557958102364292036.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A375032, A375033, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A375034.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A375144.P11032156288611190920

`filter[A338539(n+1), A212793(#)]`
-/

namespace A375144.P11032156288611190920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A375144.P11032156288611190920

noncomputable section

/-- A375144: Numbers whose prime factorization has exactly two exponents that equal 2 and has no higher exponents.

Offset 1, canonical program `A375144.P11032156288611190920`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2211 terms. -/
def A375144 (n : ℕ) : ℤ :=
  A375144.P11032156288611190920.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2211 terms. -/
def A375144.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A375341.P4031493364369694775

`A005361(A190641(n+1))`
-/

namespace A375341.P4031493364369694775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A190641 (n + 1)).toNat

end

end A375341.P4031493364369694775

noncomputable section

/-- A375341: The maximum exponent in the prime factorization of the numbers that have exactly one non-unitary prime factor.

Offset 1, canonical program `A375341.P4031493364369694775`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A190641, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A375341 (n : ℕ) : ℤ :=
  A375341.P4031493364369694775.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A190641, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A375341.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A376312.P17389790893385201761

`A078147(∑[A376267(n+1)])`
-/

namespace A376312.P17389790893385201761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376267 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A376312.P17389790893385201761

noncomputable section

/-- A376312: Run-compression of first differences (A078147) of nonsquarefree numbers (A013929).

Offset 1, canonical program `A376312.P17389790893385201761`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7062 terms. -/
def A376312 (n : ℕ) : ℤ :=
  A376312.P17389790893385201761.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7062 terms. -/
def A376312.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A376413.P5424911931536190496

`A276085(A048103(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A376413.P5424911931536190496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276085 (A048103 (n + 1)).toNat

end

end A376413.P5424911931536190496

noncomputable section

/-- A376413: a(n) = A276085(A048103(n)), where A276085 is the primorial base log-function, and A048103 is the range of the primorial base exp-function (A276086).

Offset 1, canonical program `A376413.P5424911931536190496`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048103, A276085, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A376413 (n : ℕ) : ℤ :=
  A376413.P5424911931536190496.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A048103, A276085, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A376413.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A376734.P16205018272451621134

`∩[A234099(n+1), A234102(n+1)]`
-/

namespace A376734.P16205018272451621134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234102 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376734.P16205018272451621134

noncomputable section

/-- A376734: Numbers k such that 2*k-1 and 2*k+1 are products of exactly three distinct odd primes (A046389).

Offset 1, canonical program `A376734.P16205018272451621134`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2003 terms. -/
def A376734 (n : ℕ) : ℤ :=
  (A376734.P16205018272451621134.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2003 terms. -/
def A376734.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A377818.P3955144140515496482

`∩[A377816(n+1), A393924(n+1)]`
-/

namespace A377818.P3955144140515496482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377816 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377818.P3955144140515496482

noncomputable section

/-- A377818: Powerful numbers that have a single even exponent in their prime factorization.

Offset 1, canonical program `A377818.P3955144140515496482`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A377818 (n : ℕ) : ℤ :=
  (A377818.P3955144140515496482.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A377818.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A377874.P7069178578801249354

`1-A369001(n+1)`
-/

namespace A377874.P7069178578801249354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A369001 (n + 1)

end

end A377874.P7069178578801249354

noncomputable section

/-- A377874: Parity of A083345(n), where A083345(n) = n' / gcd(n,n') = numerator of Sum(e/p: n=Product(p^e)).

Offset 1, canonical program `A377874.P7069178578801249354`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A377874 (n : ℕ) : ℤ :=
  A377874.P7069178578801249354.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A377874.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A378444.P4238475947147355882

`∑{d}[n+1, A369001(#)]`
-/

namespace A378444.P4238475947147355882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A369001 d

end

end A378444.P4238475947147355882

noncomputable section

/-- A378444: a(n) is the number of divisors d of n such that A083345(d) is even, where A083345(n) is the numerator of Sum(e/p: n=Product(p^e)).

Offset 1, canonical program `A378444.P4238475947147355882`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A378444 (n : ℕ) : ℤ :=
  A378444.P4238475947147355882.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A378444.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A378489.P15105494429949913084

`filter[A066427(1+n), A065043(#)]`
-/

namespace A378489.P15105494429949913084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066427 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A378489.P15105494429949913084

noncomputable section

/-- A378489: Intersection of A000028 and A028260.

Offset 1, canonical program `A378489.P15105494429949913084`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8378 terms. -/
def A378489 (n : ℕ) : ℤ :=
  A378489.P15105494429949913084.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8378 terms. -/
def A378489.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A378500.P6528699867994276169

`∑[A174275(n+1)+A123725(2*n+1)]`
-/

namespace A378500.P6528699867994276169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174275 (n + 1) + A123725 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378500.P6528699867994276169

noncomputable section

/-- A378500: a(1) = 2, then a(n) = a(n-1) - 2 for n even, a(n) = a(n-1) + 3 for n an odd prime or odd prime power, and a(n) = a(n-1) + 2 otherwise.

Offset 1, canonical program `A378500.P6528699867994276169`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A378500 (n : ℕ) : ℤ :=
  A378500.P6528699867994276169.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A378500.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A378544.P9360697851165105411

`∑{d}[n+1, #*A369001(#)]`
-/

namespace A378544.P9360697851165105411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A369001 d

end

end A378544.P9360697851165105411

noncomputable section

/-- A378544: a(n) is the sum of those divisors d of n for which A083345(d) is even, where A083345(n) is the numerator of Sum(e/p: n=Product(p^e)).

Offset 1, canonical program `A378544.P9360697851165105411`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A378544 (n : ℕ) : ℤ :=
  A378544.P9360697851165105411.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A378544.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A378546.P16383405044815034035

`∑{d}[n+1, A369001((n+1)/#)*#]`
-/

namespace A378546.P16383405044815034035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A369001 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * (d : ℤ)

end

end A378546.P16383405044815034035

noncomputable section

/-- A378546: a(n) is the sum of the divisors d of n for which A083345(n/d) is even, where A083345(n) is the numerator of Sum(e/p: n=Product(p^e)).

Offset 1, canonical program `A378546.P16383405044815034035`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A378546 (n : ℕ) : ℤ :=
  A378546.P16383405044815034035.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A378546.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A378717.P13119559545981971589

`filter[A046386(1+n), A294934(#)]`
-/

namespace A378717.P13119559545981971589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046386 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294934 (f1 j).toNat = 1) n)

end

end A378717.P13119559545981971589

noncomputable section

/-- A378717: Products of 4 distinct prime numbers (or tetraprimes) that are deficient.

Offset 1, canonical program `A378717.P13119559545981971589`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2539 terms. -/
def A378717 (n : ℕ) : ℤ :=
  A378717.P13119559545981971589.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2539 terms. -/
def A378717.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A379317.P3813912007208096874

`eq[1, A257992(1+n)]+1`
-/

namespace A379317.P3813912007208096874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A379317.P3813912007208096874

noncomputable section

/-- A379317: Positive integers with a unique even prime index.

Offset 1, canonical program `A379317.P3813912007208096874`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7996 terms. -/
def A379317 (n : ℕ) : ℤ :=
  (A379317.P3813912007208096874.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7996 terms. -/
def A379317.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A379342.P3691008895860038562

`A378684(A378684(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A379342.P3691008895860038562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378684 (A378684 (n + 1)).toNat

end

end A379342.P3691008895860038562

noncomputable section

/-- A379342: a(n) = A378684(A378684(n)).

Offset 1, canonical program `A379342.P3691008895860038562`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A378684, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A379342 (n : ℕ) : ℤ :=
  A379342.P3691008895860038562.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A378684, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A379342.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A379343.P2690974883127903731

`A056023(A378684(A056023(n+1)))`
-/

namespace A379343.P2690974883127903731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A378684 (A056023 (n + 1)).toNat).toNat

end

end A379343.P2690974883127903731

noncomputable section

/-- A379343: Square array read by upward antidiagonals: T(n,k) = (2*(k+n-1)^2 + 2*k - 2*n + 3 + (-2*k - 2*n + 3)*(-1)^n - (-1)^k + (-2*k - 2*n + 1)*(-1)^(k+n))/4.

Offset 1, canonical program `A379343.P2690974883127903731`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9731 terms. -/
def A379343 (n : ℕ) : ℤ :=
  A379343.P2690974883127903731.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9731 terms. -/
def A379343.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A379682.P18044843930117090055

`fo[A379681(n+1)-1]+1`
-/

namespace A379682.P18044843930117090055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379681 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A379682.P18044843930117090055

noncomputable section

/-- A379682: Least number whose prime indices have sum + product = n.

Offset 1, canonical program `A379682.P18044843930117090055`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1340 terms. -/
def A379682 (n : ℕ) : ℤ :=
  (A379682.P18044843930117090055.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1340 terms. -/
def A379682.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A379721.P1747342056901934270

`comp[2*comp[A325037(1+n)]]`
-/

namespace A379721.P1747342056901934270
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325037 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A379721.P1747342056901934270

noncomputable section

/-- A379721: Numbers whose prime indices have sum <= product.

Offset 1, canonical program `A379721.P1747342056901934270`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A379721 (n : ℕ) : ℤ :=
  (A379721.P1747342056901934270.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A379721.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A379722.P15114920224574688127

`comp[eq[0, A325036(n+1)]]+1`
-/

namespace A379722.P15114920224574688127
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325036 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A379722.P15114920224574688127

noncomputable section

/-- A379722: Numbers whose prime indices do not have the same sum as product.

Offset 1, canonical program `A379722.P15114920224574688127`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A379722 (n : ℕ) : ℤ :=
  (A379722.P15114920224574688127.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A379722.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A379762.P18428336242211905384

`∩[A046386(n+1), A087248(n+1)]`
-/

namespace A379762.P18428336242211905384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A379762.P18428336242211905384

noncomputable section

/-- A379762: Products of 4 distinct prime numbers (or tetraprimes) that are abundant.

Offset 1, canonical program `A379762.P18428336242211905384`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3651 terms. -/
def A379762 (n : ℕ) : ℤ :=
  (A379762.P18428336242211905384.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3651 terms. -/
def A379762.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A379915.P7134808796685260794

`A033879(A046388(n+1))/2`
-/

namespace A379915.P7134808796685260794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033879 (A046388 (n + 1)).toNat : ℚ) / 2

end

end A379915.P7134808796685260794

noncomputable section

/-- A379915: a(n) is the deficiency of the odd squarefree semiprime A046388(n), divided by 2.

Offset 1, canonical program `A379915.P7134808796685260794`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046388, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A379915 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A379915.P7134808796685260794.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046388, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A379915.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A379956.P3190231783488244958

`filter[A342256(n+1), A379955(#)]`
-/

namespace A379956.P3190231783488244958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342256 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379955 (f1 j).toNat = 1) n)

end

end A379956.P3190231783488244958

noncomputable section

/-- A379956: Numbers k that can be expressed in the form k = floor(prime(i)/2) * prime(i)^e, for some e, i > 0, where prime(i) = A000040(i).

Offset 1, canonical program `A379956.P3190231783488244958`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A379956 (n : ℕ) : ℤ :=
  A379956.P3190231783488244958.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A379956.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A380410.P17323352187474239144

`lt[0, A380344(n+1)]+1`
-/

namespace A380410.P17323352187474239144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380344 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A380410.P17323352187474239144

noncomputable section

/-- A380410: Numbers with greater product of prime indices than sum of prime factors.

Offset 1, canonical program `A380410.P17323352187474239144`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4599 terms. -/
def A380410 (n : ℕ) : ℤ :=
  (A380410.P17323352187474239144.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4599 terms. -/
def A380410.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A380535.P11146348935290098163

`eq[1, A380534(n+1)]+1`
-/

namespace A380535.P11146348935290098163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380534 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A380535.P11146348935290098163

noncomputable section

/-- A380535: Numbers such that the least significant nonzero digit in their primorial base representation (A049345) is greater than 1.

Offset 1, canonical program `A380535.P11146348935290098163`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A380535 (n : ℕ) : ℤ :=
  (A380535.P11146348935290098163.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A380535.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A380786.P6646570094551573593

`∩[A343258(n+1), A380788(n+1)]`
-/

namespace A380786.P6646570094551573593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343258 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380786.P6646570094551573593

noncomputable section

/-- A380786: Numbers with a prime number of bits, prime number of ones, and prime number of zeros in their binary representation.

Offset 1, canonical program `A380786.P6646570094551573593`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A380786 (n : ℕ) : ℤ :=
  (A380786.P6646570094551573593.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. -/
def A380786.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A380892.P2425458622169530326

`∩[A074315(n+1), A000384(n)]`
-/

namespace A380892.P2425458622169530326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A380892.P2425458622169530326

noncomputable section

/-- A380892: Hexagonal numbers that are abundant.

Offset 1, canonical program `A380892.P2425458622169530326`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4347 terms. -/
def A380892 (n : ℕ) : ℤ :=
  (A380892.P2425458622169530326.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4347 terms. -/
def A380892.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A380958.P14733008319918646715

`A001222(n+1)-A136565(n+1)`
-/

namespace A380958.P14733008319918646715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A136565 (n + 1)

end

end A380958.P14733008319918646715

noncomputable section

/-- A380958: Number of prime factors of n (with multiplicity) minus sum of distinct prime exponents of n.

Offset 1, canonical program `A380958.P14733008319918646715`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A380958 (n : ℕ) : ℤ :=
  A380958.P14733008319918646715.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A380958.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A380983.P3725565201376224738

`eq[1, ∑{e}[A063919(n+1)-1, #]]+1`
-/

namespace A380983.P3725565201376224738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063919 (n + 1) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A380983.P3725565201376224738

noncomputable section

/-- A380983: Numbers m whose sum of unitary divisors different from 1 and m is prime.

Offset 1, canonical program `A380983.P3725565201376224738`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1180 terms. -/
def A380983 (n : ℕ) : ℤ :=
  (A380983.P3725565201376224738.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1180 terms. -/
def A380983.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A381017.P10834525739329830361

`p?[A000328(n)]`
-/

namespace A381017.P10834525739329830361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000328 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A381017.P10834525739329830361

noncomputable section

/-- A381017: Prime terms of A000328.

Offset 1, canonical program `A381017.P10834525739329830361`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A381017 (n : ℕ) : ℤ :=
  A381017.P10834525739329830361.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A381017.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A381018.P9854880356364694655

`∑[A010051(A000328(1+n))]`
-/

namespace A381018.P9854880356364694655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A000328 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A381018.P9854880356364694655

noncomputable section

/-- A381018: a(n) is the number of primes in A000328 for r <= n.

Offset 1, canonical program `A381018.P9854880356364694655`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 178 terms. -/
def A381018 (n : ℕ) : ℤ :=
  A381018.P9854880356364694655.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 178 terms. -/
def A381018.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A381031.P16437040381512720752

`A380539(n+1)-A053669(n+1)`
-/

namespace A381031.P16437040381512720752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380539 (n + 1) - A053669 (n + 1)

end

end A381031.P16437040381512720752

noncomputable section

/-- A381031: The second smallest prime not dividing n minus the smallest prime not dividing n.

Offset 1, canonical program `A381031.P16437040381512720752`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A380539, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A381031 (n : ℕ) : ℤ :=
  A381031.P16437040381512720752.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A380539, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A381031.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A381034.P12565560718547816475

`filter[xor(1, n), A381033(#)]`
-/

namespace A381034.P12565560718547816475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A381033 (f1 j) = 1) n)

end

end A381034.P12565560718547816475

noncomputable section

/-- A381034: Numbers that have a digit > 1 in their primorial base expansion, and that are multiples of the corresponding radix prime of the least significant such digit.

Offset 1, canonical program `A381034.P12565560718547816475`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A381034 (n : ℕ) : ℤ :=
  (A381034.P12565560718547816475.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A381034.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A381311.P8099793778329607200

`∩[A072587(n+1), A190641(n+1)]`
-/

namespace A381311.P8099793778329607200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072587 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A381311.P8099793778329607200

noncomputable section

/-- A381311: Numbers whose powerful part (A057521) is a power of a prime with an even exponent >= 2.

Offset 1, canonical program `A381311.P8099793778329607200`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7211 terms. -/
def A381311 (n : ℕ) : ℤ :=
  (A381311.P8099793778329607200.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7211 terms. -/
def A381311.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A381314.P1696934832685863059

`∩[A386796(n+1), A393924(n+1)]`
-/

namespace A381314.P1696934832685863059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386796 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A381314.P1696934832685863059

noncomputable section

/-- A381314: Powerful numbers that have a single exponent in their prime factorization that equals 2.

Offset 1, canonical program `A381314.P1696934832685863059`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. -/
def A381314 (n : ℕ) : ℤ :=
  (A381314.P1696934832685863059.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. -/
def A381314.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A381805.P10094460428697218755

`A053669(n+1)*A380539(n+1)`
-/

namespace A381805.P10094460428697218755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (n + 1) * A380539 (n + 1)

end

end A381805.P10094460428697218755

noncomputable section

/-- A381805: Smallest composite squarefree number that is coprime to n.

Offset 1, canonical program `A381805.P10094460428697218755`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A380539, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A381805 (n : ℕ) : ℤ :=
  A381805.P10094460428697218755.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A380539, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A381805.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A381822.P13589790418829358810

`filter[2*n+1, A212793(#)]`
-/

namespace A381822.P13589790418829358810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j) = 1) n)

end

end A381822.P13589790418829358810

noncomputable section

/-- A381822: Odd cubefree numbers: odd numbers that are not divisible by any cube greater than 1.

Offset 1, canonical program `A381822.P13589790418829358810`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A381822 (n : ℕ) : ℤ :=
  (A381822.P13589790418829358810.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A381822.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A381823.P9333839630862203631

`filter[A053850(n+1), A212793(#)]`
-/

namespace A381823.P9333839630862203631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053850 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A381823.P9333839630862203631

noncomputable section

/-- A381823: Odd cubefree numbers that are not squarefree.

Offset 1, canonical program `A381823.P9333839630862203631`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7009 terms. -/
def A381823 (n : ℕ) : ℤ :=
  A381823.P9333839630862203631.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7009 terms. -/
def A381823.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A382133.P15663710745626438162

`∩[A046386(n+1), A162800(n)]`
-/

namespace A382133.P15663710745626438162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382133.P15663710745626438162

noncomputable section

/-- A382133: Products of 4 distinct primes that are the average of two consecutive primes.

Offset 1, canonical program `A382133.P15663710745626438162`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1061 terms. -/
def A382133 (n : ℕ) : ℤ :=
  (A382133.P15663710745626438162.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1061 terms. -/
def A382133.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A382186.P6044696986790569923

`A133796(A092108(n+1))`
-/

namespace A382186.P6044696986790569923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (A092108 (n + 1)).toNat

end

end A382186.P6044696986790569923

noncomputable section

/-- A382186: Prime numbers that are the sum of the m-th prime and the m-th semiprime for some m.

Offset 1, canonical program `A382186.P6044696986790569923`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A092108, A133796, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A382186 (n : ℕ) : ℤ :=
  A382186.P6044696986790569923.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A092108, A133796, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A382186.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A382248.P16252182916146785325

`A053669(n+1)²*A380539(n+1)`
-/

namespace A382248.P16252182916146785325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (n + 1) ^ 2 * A380539 (n + 1)

end

end A382248.P16252182916146785325

noncomputable section

/-- A382248: Smallest number k that is neither squarefree nor a prime power such that k is coprime to n.

Offset 1, canonical program `A382248.P16252182916146785325`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A380539, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A382248 (n : ℕ) : ℤ :=
  A382248.P16252182916146785325.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A380539, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A382248.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A382264.P13533478440173455442

`A133796(A092021(n+1))`
-/

namespace A382264.P13533478440173455442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133796 (A092021 (n + 1)).toNat

end

end A382264.P13533478440173455442

noncomputable section

/-- A382264: Semiprimes that are the sum of the m-th prime and the m-th semiprime for some m.

Offset 1, canonical program `A382264.P13533478440173455442`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A092021, A133796, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A382264 (n : ℕ) : ℤ :=
  A382264.P13533478440173455442.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A092021, A133796, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A382264.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A382943.P16715931258880000140

`∪[A059404(n+1), A130897(n+1)]`
-/

namespace A382943.P16715931258880000140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382943.P16715931258880000140

noncomputable section

/-- A382943: Numbers k such that A382883(k) = 0.

Offset 1, canonical program `A382943.P16715931258880000140`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A382943 (n : ℕ) : ℤ :=
  (A382943.P16715931258880000140.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A382943.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A383718.P12402657679353222347

`A318762(A382255(n))`
-/

namespace A383718.P12402657679353222347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (A382255 n).toNat

end

end A383718.P12402657679353222347

noncomputable section

/-- A383718: a(n) is the multinomial coefficient (length of n in binary) choose (the lengths of runs in n's binary expansion).

Offset 0, canonical program `A383718.P12402657679353222347`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A383718 (n : ℕ) : ℤ :=
  A383718.P12402657679353222347.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A383718.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A383785.P9174165813630133873

`comp[A383784(n+1)]`
-/

namespace A383785.P9174165813630133873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A383785.P9174165813630133873

noncomputable section

/-- A383785: Numbers not occurring as norms of vectors in any regular planar lattice.

Offset 1, canonical program `A383785.P9174165813630133873`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A383785 (n : ℕ) : ℤ :=
  (A383785.P9174165813630133873.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A383785.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A384084.P8131828957216496639

`eq[1, A353570(A181819(n+1))]+1`
-/

namespace A384084.P8131828957216496639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353570 (A181819 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A384084.P8131828957216496639

noncomputable section

/-- A384084: Numbers whose prime signatures are self-conjugate.

Offset 1, canonical program `A384084.P8131828957216496639`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. -/
def A384084 (n : ℕ) : ℤ :=
  (A384084.P8131828957216496639.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. -/
def A384084.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A385046.P393041273059483800

`A034448(n+1)/A385045(n+1)`
-/

namespace A385046.P393041273059483800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034448 (n + 1) : ℚ) / (A385045 (n + 1) : ℚ)

end

end A385046.P393041273059483800

noncomputable section

/-- A385046: The sum of the unitary divisors of n that are 3-smooth numbers (A003586).

Offset 1, canonical program `A385046.P393041273059483800`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A385045, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A385046 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A385046.P393041273059483800.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A385045, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A385046.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A385047.P12539771583859150340

`A034448(n+1)/A192066(n+1)`
-/

namespace A385047.P12539771583859150340
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034448 (n + 1) : ℚ) / (A192066 (n + 1) : ℚ)

end

end A385047.P12539771583859150340

noncomputable section

/-- A385047: The sum of the unitary divisors of n that are powers of 2.

Offset 1, canonical program `A385047.P12539771583859150340`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A192066, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A385047 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A385047.P12539771583859150340.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A192066, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A385047.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A385126.P17427846659983412721

`∩[A093688(n+1), A128603(n+1)]`
-/

namespace A385126.P17427846659983412721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093688 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128603 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A385126.P17427846659983412721

noncomputable section

/-- A385126: Hereditarily evil prime powers: numbers of the form p^k where p is prime and p^j is evil for 1 <= j <= k.

Offset 1, canonical program `A385126.P17427846659983412721`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4642 terms. -/
def A385126 (n : ℕ) : ℤ :=
  (A385126.P17427846659983412721.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4642 terms. -/
def A385126.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A385934.P15917893729798165172

`∩[A000040(n+1), A073491(n+1)+1]`
-/

namespace A385934.P15917893729798165172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A385934.P15917893729798165172

noncomputable section

/-- A385934: Numbers that are one greater than terms of A055932, and also prime.

Offset 1, canonical program `A385934.P15917893729798165172`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. -/
def A385934 (n : ℕ) : ℤ :=
  (A385934.P15917893729798165172.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. -/
def A385934.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A386040.P12680812709271459822

`∩[A386337(n+1), A054047(n)]`
-/

namespace A386040.P12680812709271459822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386337 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054047 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A386040.P12680812709271459822

noncomputable section

/-- A386040: Primes having only {0, 1, 8, 9} as digits.

Offset 1, canonical program `A386040.P12680812709271459822`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. -/
def A386040 (n : ℕ) : ℤ :=
  (A386040.P12680812709271459822.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. -/
def A386040.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A386087.P8096014675522522534

`∩[A057436(n+1), A386345(n+1)]`
-/

namespace A386087.P8096014675522522534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386345 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A386087.P8096014675522522534

noncomputable section

/-- A386087: Primes having only {1, 2, 3, 6} as digits.

Offset 1, canonical program `A386087.P8096014675522522534`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 204 terms. -/
def A386087 (n : ℕ) : ℤ :=
  (A386087.P8096014675522522534.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 204 terms. -/
def A386087.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A386088.P2858648878049144333

`∩[A001742(n+1), A386345(n+1)]`
-/

namespace A386088.P2858648878049144333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001742 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386345 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A386088.P2858648878049144333

noncomputable section

/-- A386088: Primes having only {1, 2, 3, 7} as digits.

Offset 1, canonical program `A386088.P2858648878049144333`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 578 terms. -/
def A386088 (n : ℕ) : ℤ :=
  (A386088.P2858648878049144333.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 578 terms. -/
def A386088.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A386093.P8909246624751845622

`∩[A247052(n+1), A380906(n+1)]`
-/

namespace A386093.P8909246624751845622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247052 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380906 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A386093.P8909246624751845622

noncomputable section

/-- A386093: Primes having only {1, 2, 4, 7} as digits.

Offset 1, canonical program `A386093.P8909246624751845622`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 497 terms. -/
def A386093 (n : ℕ) : ℤ :=
  (A386093.P8909246624751845622.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 497 terms. -/
def A386093.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A386096.P15885976382190563992

`∩[A190222(n+1), A247052(n+1)]`
-/

namespace A386096.P15885976382190563992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247052 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A386096.P15885976382190563992

noncomputable section

/-- A386096: Primes having only {1, 2, 5, 7} as digits.

Offset 1, canonical program `A386096.P15885976382190563992`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1277 terms. -/
def A386096 (n : ℕ) : ℤ :=
  (A386096.P15885976382190563992.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1277 terms. -/
def A386096.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A386120.P12265816021471172297

`∩[A247052(n+1), A386335(n+1)]`
-/

namespace A386120.P12265816021471172297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247052 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386335 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A386120.P12265816021471172297

noncomputable section

/-- A386120: Primes having only {1, 4, 5, 7} as digits.

Offset 1, canonical program `A386120.P12265816021471172297`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 487 terms. -/
def A386120 (n : ℕ) : ℤ :=
  (A386120.P12265816021471172297.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 487 terms. -/
def A386120.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A386622.P1574536080220516373

`(n+1)*A351112(n+1)+A386591(n+1)`
-/

namespace A386622.P1574536080220516373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A351112 (n + 1) + A386591 (n + 1)

end

end A386622.P1574536080220516373

noncomputable section

/-- A386622: a(n) = Sum_{d|n} n^c(d), where c = A351114.

Offset 1, canonical program `A386622.P1574536080220516373`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A351112, A386591, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A386622 (n : ℕ) : ℤ :=
  A386622.P1574536080220516373.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A351112, A386591, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A386622.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A386803.P4742083228395341026

`lt[0, A189023(n+1)+1]+1`
-/

namespace A386803.P4742083228395341026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189023 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A386803.P4742083228395341026

noncomputable section

/-- A386803: Numbers without an exponent 4 in their prime factorization.

Offset 1, canonical program `A386803.P4742083228395341026`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 960 terms. -/
def A386803 (n : ℕ) : ℤ :=
  (A386803.P4742083228395341026.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 960 terms. -/
def A386803.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A387220.P18196060376439450765

`A256465((n+1)²)`
-/

namespace A387220.P18196060376439450765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256465 ((n + 1) ^ 2)

end

end A387220.P18196060376439450765

noncomputable section

/-- A387220: Arithmetic mean of number of lattice points strictly inside circle of radius n centered on origin, and number of points not outside that circle.

Offset 1, canonical program `A387220.P18196060376439450765`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A256465, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A387220 (n : ℕ) : ℤ :=
  A387220.P18196060376439450765.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A256465, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A387220.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A388305.P1899733816285087499

`∩[A000977(n+1), A059404(n+1)]`
-/

namespace A388305.P1899733816285087499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A388305.P1899733816285087499

noncomputable section

/-- A388305: Numbers divisible by at least 3 primes where not all exponents in the factorization are equal.

Offset 1, canonical program `A388305.P1899733816285087499`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5120 terms. -/
def A388305 (n : ℕ) : ℤ :=
  (A388305.P1899733816285087499.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5120 terms. -/
def A388305.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A388985.P5764295466939194596

`lt[A325977(1+n), 1]+1`
-/

namespace A388985.P5764295466939194596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325977 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A388985.P5764295466939194596

noncomputable section

/-- A388985: Numbers k such that {sum of unitary divisors of k} plus {sum of squarefree divisors of k} does not exceed 2*k.

Offset 1, canonical program `A388985.P5764295466939194596`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3970 terms. -/
def A388985 (n : ℕ) : ℤ :=
  (A388985.P5764295466939194596.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3970 terms. -/
def A388985.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A389204.P15149027481728119098

`A325973(n+1)-A325974(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389204.P15149027481728119098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325973 (n + 1) - A325974 (n + 1)

end

end A389204.P15149027481728119098

noncomputable section

/-- A389204: a(n) = A325973(n) - A325974(n), where A325973 and A325974 are arithmetic means of {sum of unitary divisors and sum of squarefree divisors} and of {sum of non-unitary divisors and sum of nonsquarefree divisors}, respectively.

Offset 1, canonical program `A389204.P15149027481728119098`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A389204 (n : ℕ) : ℤ :=
  A389204.P15149027481728119098.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A389204.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A389210.P8060107186942371653

`lt[gcd(2, A325974(n+1)), 2]+1`
-/

namespace A389210.P8060107186942371653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A325974 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A389210.P8060107186942371653

noncomputable section

/-- A389210: Positions of odd terms in A325974, where A325974 is the arithmetic mean of {sum of non-unitary divisors} and {sum of nonsquarefree divisors}.

Offset 1, canonical program `A389210.P8060107186942371653`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. -/
def A389210 (n : ℕ) : ℤ :=
  (A389210.P8060107186942371653.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. -/
def A389210.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A389452.P7190933755538774917

`A000203(A368333(n+1))`
-/

namespace A389452.P7190933755538774917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A368333 (n + 1)).toNat

end

end A389452.P7190933755538774917

noncomputable section

/-- A389452: Sum of the divisors of the largest p-full divisor of n (a term of A054744 that divides n).

Offset 1, canonical program `A389452.P7190933755538774917`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A368333, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A389452 (n : ℕ) : ℤ :=
  A389452.P7190933755538774917.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A368333, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A389452.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A389453.P4363465983384085622

`A003415(A368333(n+1))`
-/

namespace A389453.P4363465983384085622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A368333 (n + 1)).toNat

end

end A389453.P4363465983384085622

noncomputable section

/-- A389453: Arithmetic derivative of the largest p-full divisor of n (a term of A054744 that divides n).

Offset 1, canonical program `A389453.P4363465983384085622`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A368333, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A389453 (n : ℕ) : ℤ :=
  A389453.P4363465983384085622.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A368333, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A389453.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A389455.P1455942974277617532

`(1+n)/A368333(n+1)`
-/

namespace A389455.P1455942974277617532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A368333 (n + 1) : ℚ)

end

end A389455.P1455942974277617532

noncomputable section

/-- A389455: The largest unitary divisor of n that is a term in A048103 (not divisible by p^p for any prime p).

Offset 1, canonical program `A389455.P1455942974277617532`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A389455 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A389455.P1455942974277617532.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A389455.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A390090.P8092828814088583868

`A228351(comp[∑[A000120(n)]]+1)`
-/

namespace A390090.P8092828814088583868
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228351 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A390090.P8092828814088583868

noncomputable section

/-- A390090: Irregular triangle read by rows where row n lists the first differences of the binary indices of n.

Offset 3, canonical program `A390090.P8092828814088583868`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8121 terms. -/
def A390090 (n : ℕ) : ℤ :=
  A390090.P8092828814088583868.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8121 terms. -/
def A390090.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A390093.P2007663628144528311

`∩[A244991(n+1), A391226(n+1)]`
-/

namespace A390093.P2007663628144528311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390093.P2007663628144528311

noncomputable section

/-- A390093: Numbers k > 1 such that the least prime index of k and the greatest prime index of k are both odd.

Offset 1, canonical program `A390093.P2007663628144528311`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6665 terms. -/
def A390093 (n : ℕ) : ℤ :=
  (A390093.P2007663628144528311.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6665 terms. -/
def A390093.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A390960.P1725280362300566501

`A348341(A162643(n+1))`
-/

namespace A390960.P1725280362300566501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348341 (A162643 (n + 1)).toNat

end

end A390960.P1725280362300566501

noncomputable section

/-- A390960: The number of noninfinitary divisors of the numbers whose number of divisors is not a power of 2 (A162643).

Offset 1, canonical program `A390960.P1725280362300566501`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A162643, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A390960 (n : ℕ) : ℤ :=
  A390960.P1725280362300566501.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A162643, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A390960.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A391232.P9763517087075985162

`∩[A244990(n+1), A391226(n+1)]`
-/

namespace A391232.P9763517087075985162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391232.P9763517087075985162

noncomputable section

/-- A391232: Numbers k > 1 such that the least prime index of k and the greatest prime index of k are both even.

Offset 1, canonical program `A391232.P9763517087075985162`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3335 terms. -/
def A391232 (n : ℕ) : ℤ :=
  (A391232.P9763517087075985162.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3335 terms. -/
def A391232.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A391711.P7269243793553933826

`A000045(A046470(n+1))`
-/

namespace A391711.P7269243793553933826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A046470 (n + 1)).toNat

end

end A391711.P7269243793553933826

noncomputable section

/-- A391711: Fibonacci numbers whose indices are even positive numbers with an odd number of prime factors (counted with multiplicity).

Offset 1, canonical program `A391711.P7269243793553933826`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046470, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A391711 (n : ℕ) : ℤ :=
  A391711.P7269243793553933826.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046470, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A391711.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A391863.P11409950270662709404

`filter[A048103(n+1), A373361(#)]`
-/

namespace A391863.P11409950270662709404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373361 (f1 j).toNat = 1) n)

end

end A391863.P11409950270662709404

noncomputable section

/-- A391863: Numbers k that are coprime to A276085(k) and that are not divisible by p^p for any prime p, where A276085 is the primorial base log-function.

Offset 1, canonical program `A391863.P11409950270662709404`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8851 terms. -/
def A391863 (n : ℕ) : ℤ :=
  A391863.P11409950270662709404.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8851 terms. -/
def A391863.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A391922.P16311952862466852475

`∩[A212164(n+1), A345381(n+1)]`
-/

namespace A391922.P16311952862466852475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345381 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391922.P16311952862466852475

noncomputable section

/-- A391922: Numbers that are neither cubefree nor powerful and have exactly 2 distinct prime factors.

Offset 1, canonical program `A391922.P16311952862466852475`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4423 terms. -/
def A391922 (n : ℕ) : ℤ :=
  (A391922.P16311952862466852475.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4423 terms. -/
def A391922.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392008.P17754512782616058179

`filter[A216918(n+1), A323154(#)]`
-/

namespace A392008.P17754512782616058179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323154 (f1 j).toNat = 1) n)

end

end A392008.P17754512782616058179

noncomputable section

/-- A392008: Odd squarefree integers with at least 3 prime factors.

Offset 1, canonical program `A392008.P17754512782616058179`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7071 terms. -/
def A392008 (n : ℕ) : ℤ :=
  A392008.P17754512782616058179.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7071 terms. -/
def A392008.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392016.P10047191097261441295

`A323309(record[A365296(n+1)])`
-/

namespace A392016.P10047191097261441295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323309 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A392016.P10047191097261441295

noncomputable section

/-- A392016: The sum of the exponential unitary divisors of the exponentially-2^n numbers.

Offset 1, canonical program `A392016.P10047191097261441295`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8727 terms. -/
def A392016 (n : ℕ) : ℤ :=
  A392016.P10047191097261441295.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8727 terms. -/
def A392016.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392449.P4738503714353542258

`A000007(A344616(n+1))*A367516(n+1)`
-/

namespace A392449.P4738503714353542258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A344616 (n + 1)).toNat * A367516 (n + 1)

end

end A392449.P4738503714353542258

noncomputable section

/-- A392449: The number of exponential unitary (or e-unitary) divisors of n that are squares.

Offset 1, canonical program `A392449.P4738503714353542258`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392449 (n : ℕ) : ℤ :=
  A392449.P4738503714353542258.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392449.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392696.P14874135894448349510

`eq[n+1, n+1-A292377(A348717(n+1))]+1`
-/

namespace A392696.P14874135894448349510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A292377 (A348717 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A392696.P14874135894448349510

noncomputable section

/-- A392696: Numbers whose reversed prime indices are the 0-prepended first sums of some finite sequence of nonnegative integers.

Offset 1, canonical program `A392696.P14874135894448349510`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1463 terms. -/
def A392696 (n : ℕ) : ℤ :=
  (A392696.P14874135894448349510.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1463 terms. -/
def A392696.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392926.P589853381726803686

`filter[A392288(1+n), A389905(#)]`
-/

namespace A392926.P589853381726803686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392288 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A392926.P589853381726803686

noncomputable section

/-- A392926: Numbers that are neither squarefree nor squareful, with at least 1 repeated exponent of prime power factors.

Offset 1, canonical program `A392926.P589853381726803686`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9864 terms. -/
def A392926 (n : ℕ) : ℤ :=
  A392926.P589853381726803686.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9864 terms. -/
def A392926.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393070.P6400155296792450391

`lt[A276086(n), A213911(n)+A064478(n)]`
-/

namespace A393070.P6400155296792450391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213911 n + A064478 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393070.P6400155296792450391

noncomputable section

/-- A393070: Numbers k such that A276086(k) <= A003959(k).

Offset 1, canonical program `A393070.P6400155296792450391`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. -/
def A393070 (n : ℕ) : ℤ :=
  (A393070.P6400155296792450391.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. -/
def A393070.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393213.P13843200019453395351

`filter[A128603(n+1), A181183(#)]`
-/

namespace A393213.P13843200019453395351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128603 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A181183 (f1 j).toNat = 1) n)

end

end A393213.P13843200019453395351

noncomputable section

/-- A393213: Primes and cubes of primes.

Offset 1, canonical program `A393213.P13843200019453395351`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6555 terms. -/
def A393213 (n : ℕ) : ℤ :=
  A393213.P13843200019453395351.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6555 terms. -/
def A393213.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A394860.P10650046253602753616

`filter[A177425(n+1), A389905(#)]`
-/

namespace A394860.P10650046253602753616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177425 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A394860.P10650046253602753616

noncomputable section

/-- A394860: Numbers that are neither squarefree nor squareful, with exponents of prime power factors that are distinct.

Offset 1, canonical program `A394860.P10650046253602753616`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8159 terms. -/
def A394860 (n : ℕ) : ℤ :=
  A394860.P10650046253602753616.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8159 terms. -/
def A394860.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396323.P6518160970652980328

`filter[A391319(n+1), A379958(#)]`
-/

namespace A396323.P6518160970652980328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379958 (f1 j).toNat = 1) n)

end

end A396323.P6518160970652980328

noncomputable section

/-- A396323: Numbers that are neither cubefree nor powerful with at least 3 distinct prime factors.

Offset 1, canonical program `A396323.P6518160970652980328`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7067 terms. -/
def A396323 (n : ℕ) : ℤ :=
  A396323.P6518160970652980328.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7067 terms. -/
def A396323.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396938.P11563617934266723761

`A003557(A071364(n+1))`
-/

namespace A396938.P11563617934266723761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A071364 (n + 1)).toNat

end

end A396938.P11563617934266723761

noncomputable section

/-- A396938: a(1) = 1, a(n) = Product_{i=1..omega(n)} prime(i)^(m_i-1), with n = Product_{i=1..omega(n)} p_i^m_i, omega = A001221, and p_i < p_(i+1).

Offset 1, canonical program `A396938.P11563617934266723761`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071364, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A396938 (n : ℕ) : ℤ :=
  A396938.P11563617934266723761.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071364, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A396938.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A397710.P1647549694478266187

`∪[A001248(n+1), A366825(n+1)]`
-/

namespace A397710.P1647549694478266187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P1647549694478266187

noncomputable section

/-- A397710: Composite numbers k such that k = rad(k) * lpf(k), where rad = A007947 and lpf is the least prime factor of k.

Offset 1, canonical program `A397710.P1647549694478266187`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397710 (n : ℕ) : ℤ :=
  (A397710.P1647549694478266187.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397710.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A397739.P2938001874219434296

`record[A007947(A397805(n+1))]`
-/

namespace A397739.P2938001874219434296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A397805 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A397739.P2938001874219434296

noncomputable section

/-- A397739: Squarefree composite numbers k whose second smallest distinct prime factor is smaller than the square of the least prime factor.

Offset 1, canonical program `A397739.P2938001874219434296`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5395 terms. -/
def A397739 (n : ℕ) : ℤ :=
  A397739.P2938001874219434296.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5395 terms. -/
def A397739.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A397962.P1462171921949038625

`comp[A397805(n+1)-1]+1`
-/

namespace A397962.P1462171921949038625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A397962.P1462171921949038625

noncomputable section

/-- A397962: Complement of A397805: numbers that have fewer than 3 divisors that are smaller than the square of their least prime factor.

Offset 1, canonical program `A397962.P1462171921949038625`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397962 (n : ℕ) : ℤ :=
  (A397962.P1462171921949038625.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397962.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398168.P6395778934504465479

`filter[A005117(n+2)-1, A212793(#)]`
-/

namespace A398168.P6395778934504465479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A398168.P6395778934504465479

noncomputable section

/-- A398168: Cubefree numbers k such that k+1 is squarefree.

Offset 1, canonical program `A398168.P6395778934504465479`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398168 (n : ℕ) : ℤ :=
  A398168.P6395778934504465479.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398168.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398169.P4358562404125714648

`record[A007947(A367695(1+n))]`
-/

namespace A398169.P4358562404125714648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A367695 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A398169.P4358562404125714648

noncomputable section

/-- A398169: Squarefree numbers k such that k+1 is an exponentially odd number.

Offset 1, canonical program `A398169.P4358562404125714648`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8348 terms. -/
def A398169 (n : ℕ) : ℤ :=
  A398169.P4358562404125714648.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8348 terms. -/
def A398169.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398264.P17143932447249405318

`eq[2, val(A071364(n+1), 2)]+1`
-/

namespace A398264.P17143932447249405318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A071364 (n + 1)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A398264.P17143932447249405318

noncomputable section

/-- A398264: Numbers divisible by the square but not the cube of their least prime factor.

Offset 1, canonical program `A398264.P17143932447249405318`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9139 terms. -/
def A398264 (n : ℕ) : ℤ :=
  (A398264.P17143932447249405318.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9139 terms. -/
def A398264.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398488.P6063951227161082576

`A000720(A046315(n+2))-A000720(A046315(n+1))`
-/

namespace A398488.P6063951227161082576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A046315 (n + 2)).toNat - A000720 (A046315 (n + 1)).toNat

end

end A398488.P6063951227161082576

noncomputable section

/-- A398488: Number of primes between the n-th odd semiprime and the following odd semiprime.

Offset 1, canonical program `A398488.P6063951227161082576`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046315, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A398488 (n : ℕ) : ℤ :=
  A398488.P6063951227161082576.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046315, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A398488.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A398526.P17968995175064697241

`∑{#}[n, A212793(floor((n+1)/(#+1)))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398526.P17968995175064697241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A212793 ⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋.toNat

end

end A398526.P17968995175064697241

noncomputable section

/-- A398526: a(n) = Sum_{k=1..n} A212793(floor(n/k)).

Offset 1, canonical program `A398526.P17968995175064697241`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A212793, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A398526 (n : ℕ) : ℤ :=
  A398526.P17968995175064697241.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A212793, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A398526.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A398754.P13494769797031985891

`filter[A375396(n+1), A212793(#)]`
-/

namespace A398754.P13494769797031985891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A398754.P13494769797031985891

noncomputable section

/-- A398754: Union of squarefree numbers k (in A005117) and products m = lpf(k)*k (in A397710), where lpf(k) is the smallest prime factor of k.

Offset 1, canonical program `A398754.P13494769797031985891`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8615 terms. -/
def A398754 (n : ℕ) : ℤ :=
  A398754.P13494769797031985891.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8615 terms. -/
def A398754.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398821.P1436620168790745760

`∩[A398820(n+1)-1, A398820(n+1)]`
-/

namespace A398821.P1436620168790745760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398820 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398820 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A398821.P1436620168790745760

noncomputable section

/-- A398821: Numbers k such that the powerful parts (A057521) of both k and k+1 are squares that are larger than 1.

Offset 1, canonical program `A398821.P1436620168790745760`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2113 terms. -/
def A398821 (n : ℕ) : ℤ :=
  (A398821.P1436620168790745760.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2113 terms. -/
def A398821.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398823.P17524817232743273424

`∩[A398822(n+1)-1, A398822(n+1)]`
-/

namespace A398823.P17524817232743273424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398822 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398822 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A398823.P17524817232743273424

noncomputable section

/-- A398823: Numbers k such that the powerful parts (A057521) of both k and k+1 are cubes that are larger than 1.

Offset 1, canonical program `A398823.P17524817232743273424`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 529 terms. -/
def A398823 (n : ℕ) : ℤ :=
  (A398823.P17524817232743273424.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 529 terms. -/
def A398823.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A399093.P13952728189661185523

`A051903(A367695(n+1))`
-/

namespace A399093.P13952728189661185523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A367695 (n + 1)).toNat

end

end A399093.P13952728189661185523

noncomputable section

/-- A399093: The maximum exponent in the prime factorization of the exponentially odd numbers k such that k+1 is also exponentially odd.

Offset 1, canonical program `A399093.P13952728189661185523`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, A367695, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A399093 (n : ℕ) : ℤ :=
  A399093.P13952728189661185523.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, A367695, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A399093.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A399734.P6634302789312156605

`(n+1)*A034448(n+1)/A399732(n+1)`
-/

namespace A399734.P6634302789312156605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A034448 (n + 1) : ℚ) / (A399732 (n + 1) : ℚ)

end

end A399734.P6634302789312156605

noncomputable section

/-- A399734: The sum of the unitary divisors d of n such that n/d is a cubefull number (A036966).

Offset 1, canonical program `A399734.P6634302789312156605`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A399732, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A399734 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399734.P6634302789312156605.a (n - 1))

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A399732, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A399734.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A400433.P121471542447752140

`filter[A190641(n+1), A319710(#)]`
-/

namespace A400433.P121471542447752140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319710 (f1 j).toNat = 1) n)

end

end A400433.P121471542447752140

noncomputable section

/-- A400433: Numbers k of the form rad(k) * lpf(k)^m, m > 1, where rad = A007947 and lpf(k) is the least prime factor of k.

Offset 1, canonical program `A400433.P121471542447752140`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8255 terms. -/
def A400433 (n : ℕ) : ℤ :=
  A400433.P121471542447752140.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8255 terms. -/
def A400433.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A400572.P6899762946665674541

`∩[A014613(n+1)+1, A000040(n+1)]`
-/

namespace A400572.P6899762946665674541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400572.P6899762946665674541

noncomputable section

/-- A400572: Primes of the form the product of two semiprimes plus 1.

Offset 1, canonical program `A400572.P6899762946665674541`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1420 terms. -/
def A400572 (n : ℕ) : ℤ :=
  (A400572.P6899762946665674541.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1420 terms. -/
def A400572.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A401084.P11150832154018647509

`∑{d}[A019554(1+n), A380322(#)]`
-/

namespace A401084.P11150832154018647509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A380322 d

end

end A401084.P11150832154018647509

noncomputable section

/-- A401084: The total sum of exponentially odd divisors of the exponentially odd divisors of n.

Offset 1, canonical program `A401084.P11150832154018647509`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401084 (n : ℕ) : ℤ :=
  A401084.P11150832154018647509.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401084.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A401422.P2863499948558819369

`A353898(A365296(n+1))`
-/

namespace A401422.P2863499948558819369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353898 (A365296 (n + 1)).toNat

end

end A401422.P2863499948558819369

noncomputable section

/-- A401422: The number of terms in A138302 that divide the smallest coreful infinitary divisor of n.

Offset 1, canonical program `A401422.P2863499948558819369`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A353898, A365296, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A401422 (n : ℕ) : ℤ :=
  A401422.P2863499948558819369.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A353898, A365296, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A401422.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A401423.P862875318019210488

`A005361(A365296(n+1))`
-/

namespace A401423.P862875318019210488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A365296 (n + 1)).toNat

end

end A401423.P862875318019210488

noncomputable section

/-- A401423: The number of coreful divisors of the smallest coreful infinitary divisor of n.

Offset 1, canonical program `A401423.P862875318019210488`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A365296, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A401423 (n : ℕ) : ℤ :=
  A401423.P862875318019210488.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A365296, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A401423.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A401424.P13827627055239304936

`A057723(A365296(n+1))`
-/

namespace A401424.P13827627055239304936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057723 (A365296 (n + 1)).toNat

end

end A401424.P13827627055239304936

noncomputable section

/-- A401424: The sum of coreful divisors of the smallest coreful infinitary divisor of n.

Offset 1, canonical program `A401424.P13827627055239304936`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A365296, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A401424 (n : ℕ) : ℤ :=
  A401424.P13827627055239304936.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A365296, whose definition is only conditional or conjectured, so it is only correct if that one is. -/
def A401424.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A401715.P1986271179111597576

`Δ[fp[A389215(n+1)]]`
-/

namespace A401715.P1986271179111597576
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389215 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A401715.P1986271179111597576

noncomputable section

/-- A401715: a(n) = 1 if {sum of unitary divisors of n} plus {sum of squarefree divisors of n} >= 2*n, otherwise 0.

Offset 1, canonical program `A401715.P1986271179111597576`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401715 (n : ℕ) : ℤ :=
  A401715.P1986271179111597576.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401715.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A402243.P7368100219335166266

`∑{d}[n+1, #*A353519(#)]`
-/

namespace A402243.P7368100219335166266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A353519 d

end

end A402243.P7368100219335166266

noncomputable section

/-- A402243: Sum of divisors of n that are terms in A252895.

Offset 1, canonical program `A402243.P7368100219335166266`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A402243 (n : ℕ) : ℤ :=
  A402243.P7368100219335166266.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A402243.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A402246.P18208456299775347097

`A051903(A375934(n+1))`
-/

namespace A402246.P18208456299775347097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A375934 (n + 1)).toNat

end

end A402246.P18208456299775347097

noncomputable section

/-- A402246: Maximum exponent in the prime factorization of the numbers whose prime factorization has a second-largest exponent that equals 1.

Offset 1, canonical program `A402246.P18208456299775347097`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, A375934, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A402246 (n : ℕ) : ℤ :=
  A402246.P18208456299775347097.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, A375934, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A402246.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A402262.P2472718941393965307

`eq[A243353(n), A278219(n)]`
-/

namespace A402262.P2472718941393965307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243353 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278219 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402262.P2472718941393965307

noncomputable section

/-- A402262: Integers whose binary expansions, when prefixed by 0, have nondecreasing lengths of maximal alternating-bit runs.

Offset 1, canonical program `A402262.P2472718941393965307`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. -/
def A402262 (n : ℕ) : ℤ :=
  (A402262.P2472718941393965307.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. -/
def A402262.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A402451.P15090510164143558014

`∪[A003657(n+1), A003658(n+1)]`
-/

namespace A402451.P15090510164143558014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003657 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003658 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402451.P15090510164143558014

noncomputable section

/-- A402451: Absolute values of fundamental discriminant of quadratic fields. Also conductors of real Dirichlet primitive characters.

Offset 1, canonical program `A402451.P15090510164143558014`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A402451 (n : ℕ) : ℤ :=
  (A402451.P15090510164143558014.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A402451.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A402597.P9879571306612895307

`∩[A048103(n+1), A247180(n+1)]`
-/

namespace A402597.P9879571306612895307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402597.P9879571306612895307

noncomputable section

/-- A402597: Numbers that have no p^p-factors and whose least prime factor appears with multiplicity 1.

Offset 1, canonical program `A402597.P9879571306612895307`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9143 terms. -/
def A402597 (n : ℕ) : ℤ :=
  (A402597.P9879571306612895307.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9143 terms. -/
def A402597.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A402651.P10268435161352999712

`A289383(A046072(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402651.P10268435161352999712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289383 (A046072 (n + 1)).toNat

end

end A402651.P10268435161352999712

noncomputable section

/-- A402651: a(n) = A289383(A046072(n)); for n >= 3, number of prime races modulo n.

Offset 1, canonical program `A402651.P10268435161352999712`. Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046072, A289383, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A402651 (n : ℕ) : ℤ :=
  A402651.P10268435161352999712.a (n - 1)

end

/-- Conditional: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046072, A289383, whose definitions are only conditional or conjectured, so it is only correct if theirs are. -/
def A402651.provenance : SequenceMachineLib.Provenance := .conditional

/-! ## A402768.P7689329672576552421

`A162296(n+1)+A402766(n+1)`
-/

namespace A402768.P7689329672576552421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162296 (n + 1) + A402766 (n + 1)

end

end A402768.P7689329672576552421

noncomputable section

/-- A402768: Sum of the numbers k in [1..n] such that gcd(n,k) is divisible by a square > 1.

Offset 1, canonical program `A402768.P7689329672576552421`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402768 (n : ℕ) : ℤ :=
  A402768.P7689329672576552421.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402768.provenance : SequenceMachineLib.Provenance := .assumedProven

