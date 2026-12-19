import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C034
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A382000: E.g.f. A(x) satisfies A(x) = 1 + x*exp(2*x)*A(x)^5.

The programs for A382000, the canonical program `A382000.P2814616290049928114` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382000 has offset 0).

The definition of A382000 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382000.P2814616290049928114

`n!*∑{#}[n, (2*#)^(n-#)*A002294(#)/(n-#)!]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A382000

/-- `n!*∑{#}[n, (2*#)^(n-#)*A002294(#)/(n-#)!]` -/
def P2814616290049928114.Spec : Prop :=
  ∀ n, P2814616290049928114.a n = (A382000 n : ℚ)

end A382000

/-!
# A382001: E.g.f. A(x) satisfies A(x) = 1 + x*exp(2*x)*A(x)^6.

The programs for A382001, the canonical program `A382001.P237483193008801159` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382001 has offset 0).

The definition of A382001 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382001.P237483193008801159

`n!*∑{#}[n, (2*#)^(n-#)*A002295(#)/(n-#)!]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A382001

/-- `n!*∑{#}[n, (2*#)^(n-#)*A002295(#)/(n-#)!]` -/
def P237483193008801159.Spec : Prop :=
  ∀ n, P237483193008801159.a n = (A382001 n : ℚ)

end A382001

/-!
# A382014: Partial sums of A377225.

The programs for A382014, there is no canonical definition to state claims against.
-/

/-! ## A382014.P7155482692683535801

`∑[A377225(n)]`
-/

namespace A382014.P7155482692683535801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382014.P7155482692683535801

/-!
# A382015: E.g.f. A(x) satisfies A(x) = exp(x*B(x*A(x))), where B(x) = 1 + x*B(x)^3 is the g.f. of A001764.

The programs for A382015, there is no canonical definition to state claims against.
-/

/-! ## A382015.P2463010255154028292

`A248219(∑[∑{p}[n+1, gcd(n, #)]]!)`
-/

namespace A382015.P2463010255154028292
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248219 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A382015.P2463010255154028292

/-!
# A382016: E.g.f. A(x) satisfies A(x) = exp(x*B(x*A(x))), where B(x) = 1 + x*B(x)^4 is the g.f. of A002293.

The programs for A382016, there is no canonical definition to state claims against.
-/

/-! ## A382016.P12769920620505792763

`A008621(A000258(n)²)`
-/

namespace A382016.P12769920620505792763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A000258 n ^ 2).toNat

end

end A382016.P12769920620505792763

/-!
# A382017: Record positions in A277847.

The programs for A382017, there is no canonical definition to state claims against.
-/

/-! ## A382017.P3822498767048660252

`record[∏{p}[A192420(n+1), #]]`
-/

namespace A382017.P3822498767048660252
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192420 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382017.P3822498767048660252

/-! ## A382017.P13205351706187318408

`record[A192420(A165413(1+n)+n)]`
-/

namespace A382017.P13205351706187318408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192420 (A165413 (1 + n) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382017.P13205351706187318408

/-! ## A382017.P6219758609346849268

`record[A192420(n+1)/A093178(n)]`
-/

namespace A382017.P6219758609346849268
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192420 (n + 1) : ℚ) / (A093178 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382017.P6219758609346849268

/-! ## A382017.P2379034595088654313

`record[A192420((A362176(n)%2)^n+n)]`
-/

namespace A382017.P2379034595088654313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192420 (Int.tmod (A362176 n) 2 ^ n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382017.P2379034595088654313

/-! ## A382017.P14626522764617101178

`record[A192420((A158954(n)%2)^n+n)]`
-/

namespace A382017.P14626522764617101178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192420 (Int.tmod (A158954 n) 2 ^ n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382017.P14626522764617101178

/-!
# A382018: Number of orbits under the action of the permutation group S(n) on the nonsingular n X n matrices over GF(2).

The programs for A382018, there is no canonical definition to state claims against.
-/

/-! ## A382018.P13582271189464990307

`A291280(a(n-1))*n` with `a(0)=1, a(1)=1`
-/

namespace A382018.P13582271189464990307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A291280 (a (n - 1)).toNat * (n : ℤ)

end

end A382018.P13582271189464990307

/-!
# A382019: Number of zeros (counted with multiplicity) inside and on the unit circle of the polynomial P(n,z) = Sum_{k=0..n} T(n,k)*z^k where T(n,k) = A214292(n,k) is the first differences of rows in Pascal's triangle.

The programs for A382019, there is no canonical definition to state claims against.
-/

/-! ## A382019.P2217885085148333587

`2*n-lt[and(n+1, -n), 5]`
-/

namespace A382019.P2217885085148333587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-(n : ℤ))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ)

end

end A382019.P2217885085148333587

/-! ## A382019.P1487719197972015021

`n-fp[lcm(2, n+3)+n+1]`
-/

namespace A382019.P1487719197972015021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 3) + (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A382019.P1487719197972015021

/-! ## A382019.P11764726854217024257

`n-lt[and(1+n, -n), 5]+n`
-/

namespace A382019.P11764726854217024257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (1 + n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) + (n : ℤ)

end

end A382019.P11764726854217024257

/-! ## A382019.P18002766690463701404

`a(n-6)+4` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=5, a(6)=6`
-/

namespace A382019.P18002766690463701404
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 3, 4, 5, 6] fun n a =>
  a (n - 6) + 4

end

end A382019.P18002766690463701404

/-! ## A382019.P15339632382904769717

`((n-1)%6+2*n+1)/3`
-/

namespace A382019.P15339632382904769717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod ((n : ℤ) - 1) 6 + (2 * n + 1 : ℤ) : ℚ) / 3

end

end A382019.P15339632382904769717

/-! ## A382019.P9500698613464869171

`2*n-lt[xor(n+1, n-1), 7]`
-/

namespace A382019.P9500698613464869171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) ((n : ℤ) - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ)

end

end A382019.P9500698613464869171

/-! ## A382019.P5161210986734761825

`A008611(record[A067016(n)])`
-/

namespace A382019.P5161210986734761825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067016 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A382019.P5161210986734761825

/-! ## A382019.P7314201981135235917

`A341311(n)+A158388(n)`
-/

namespace A382019.P7314201981135235917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341311 n + A158388 n

end

end A382019.P7314201981135235917

/-! ## A382019.P8211721811424470895

`A341311(n)-A153881(n+1)`
-/

namespace A382019.P8211721811424470895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341311 n - A153881 (n + 1)

end

end A382019.P8211721811424470895

/-! ## A382019.P15522203010605262301

`A163300(n+1)-A047563(n+1)`
-/

namespace A382019.P15522203010605262301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (n + 1) - A047563 (n + 1)

end

end A382019.P15522203010605262301

/-!
# A382023: Number of distinct pairs-only half-sets in Q_n that form an equitable partition with their complements and are interchangeable with their complements under an automorphism of the hypercube graph.

The programs for A382023, there is no canonical definition to state claims against.
-/

/-! ## A382023.P11461178768288922480

`A006318(n)-A212010(A289625(n+1))`
-/

namespace A382023.P11461178768288922480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006318 n - A212010 (A289625 (n + 1)).toNat

end

end A382023.P11461178768288922480

/-! ## A382023.P1283872033100894331

`A124696(2*n)%A352549(A271269(n+1))`
-/

namespace A382023.P1283872033100894331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124696 (2 * n)) (A352549 (A271269 (n + 1)).toNat)

end

end A382023.P1283872033100894331

/-!
# A382024: Maximum number of transversals in a Brown's diagonal Latin square of order 2n.

The programs for A382024, there is no canonical definition to state claims against.
-/

/-! ## A382024.P4027415015498303014

`A106189(n)*A203536(n+1)`
-/

namespace A382024.P4027415015498303014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106189 n * A203536 (n + 1)

end

end A382024.P4027415015498303014

/-!
# A382027: Primes whose decimal digits are in ascending order and also parity alternating.

The programs for A382027, there is no canonical definition to state claims against.
-/

/-! ## A382027.P4796316963691204725

`∩[A009993(n+1), A323578(n+1)]`
-/

namespace A382027.P4796316963691204725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382027.P4796316963691204725

/-! ## A382027.P14030800419626351187

`∩[A028864(n+1), A323578(n+1)]`
-/

namespace A382027.P14030800419626351187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382027.P14030800419626351187

/-! ## A382027.P10945555202993892325

`∩[A052015(n+1), A323578(n+1)]`
-/

namespace A382027.P10945555202993892325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052015 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382027.P10945555202993892325

/-! ## A382027.P6602309491970344704

`∩[A190218(n+1), A323578(n+1)]`
-/

namespace A382027.P6602309491970344704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382027.P6602309491970344704

/-! ## A382027.P6694630629767133187

`∩[A009993(n+1), A030144(n+1)]`
-/

namespace A382027.P6694630629767133187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030144 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382027.P6694630629767133187

/-!
# A382029: E.g.f. A(x) satisfies A(x) = exp(x*C(x*A(x)^2)), where C(x) = 1 + x*C(x)^2 is the g.f. of A000108.

The programs for A382029, there is no canonical definition to state claims against.
-/

/-! ## A382029.P14050001740694625463

`A004439(A243195(n))`
-/

namespace A382029.P14050001740694625463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004439 (A243195 n).toNat

end

end A382029.P14050001740694625463

/-!
# A382030: E.g.f. A(x) satisfies A(x) = exp(x*B(x*A(x)^2)), where B(x) = 1 + x*B(x)^3 is the g.f. of A001764.

The programs for A382030, there is no canonical definition to state claims against.
-/

/-! ## A382030.P12335490796306651242

`A321229(ceil(n²/2))`
-/

namespace A382030.P12335490796306651242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321229 ⌈(n ^ 2 : ℚ) / 2⌉.toNat

end

end A382030.P12335490796306651242

/-!
# A382031: E.g.f. A(x) satisfies A(x) = exp(x*B(x*A(x)^2)), where B(x) = 1 + x*B(x)^4 is the g.f. of A002293.

The programs for A382031, there is no canonical definition to state claims against.
-/

/-! ## A382031.P7316085573887146457

`A364498(n^∑{p}[n+1, gcd(n, #)])`
-/

namespace A382031.P7316085573887146457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364498 (n ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p))

end

end A382031.P7316085573887146457

/-!
# A382032: E.g.f. A(x) satisfies A(x) = exp(x*C(x*A(x))^2), where C(x) = 1 + x*C(x)^2 is the g.f. of A000108.

The programs for A382032, there is no canonical definition to state claims against.
-/

/-! ## A382032.P6235925499501776693

`A112509(A101052(n))`
-/

namespace A382032.P6235925499501776693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112509 (A101052 n).toNat

end

end A382032.P6235925499501776693

/-!
# A382033: E.g.f. A(x) satisfies A(x) = exp(x*B(x*A(x))^3), where B(x) = 1 + x*B(x)^3 is the g.f. of A001764.

The programs for A382033, there is no canonical definition to state claims against.
-/

/-! ## A382033.P16805252155061752971

`A260682(A007785(n))`
-/

namespace A382033.P16805252155061752971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260682 (A007785 n).toNat

end

end A382033.P16805252155061752971

/-!
# A382034: E.g.f. A(x) satisfies A(x) = exp(x*B(x*A(x))^4), where B(x) = 1 + x*B(x)^4 is the g.f. of A002293.

The programs for A382034, there is no canonical definition to state claims against.
-/

/-! ## A382034.P6698602652952710678

`A271980(A347014(n)+A347003(n))`
-/

namespace A382034.P6698602652952710678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271980 (A347014 n + A347003 n).toNat

end

end A382034.P6698602652952710678

/-!
# A382036: Expansion of e.g.f. (1/x) * Series_Reversion( x * exp(-x * C(x)^2) ), where C(x) = 1 + x*C(x)^2 is the g.f. of A000108.

The programs for A382036, there is no canonical definition to state claims against.
-/

/-! ## A382036.P14180223386268245292

`A124557(n)+A077600(A135742(n))`
-/

namespace A382036.P14180223386268245292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124557 n + A077600 (A135742 n).toNat

end

end A382036.P14180223386268245292

/-!
# A382037: Expansion of e.g.f. (1/x) * Series_Reversion( x * exp(-x * B(x)^3) ), where B(x) = 1 + x*B(x)^3 is the g.f. of A001764.

The programs for A382037, there is no canonical definition to state claims against.
-/

/-! ## A382037.P920580906750150783

`A365016(n)-A316402(A060223(n))`
-/

namespace A382037.P920580906750150783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365016 n - A316402 (A060223 n).toNat

end

end A382037.P920580906750150783

/-!
# A382039: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 - x*exp(3*x)) ).

The programs for A382039, the canonical program `A382039.P11315706166767124771` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382039 has offset 0).

The definition of A382039 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382039.P11315706166767124771

`1/(n+1)*∑{#}[n, (3*#)^(n-#)*(n+#)!/(#!*(n-#)!)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382039

/-- `1/(n+1)*∑{#}[n, (3*#)^(n-#)*(n+#)!/(#!*(n-#)!)]` -/
def P11315706166767124771.Spec : Prop :=
  ∀ n, P11315706166767124771.a n = (A382039 n : ℚ)

end A382039

/-!
# A382040: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 - x*exp(4*x)) ).

The programs for A382040, the canonical program `A382040.P1466719529718101249` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382040 has offset 0).

The definition of A382040 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382040.P1466719529718101249

`1/(n+1)*∑{#}[n, (4*#)^(n-#)*(n+#)!/(#!*(n-#)!)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382040

/-- `1/(n+1)*∑{#}[n, (4*#)^(n-#)*(n+#)!/(#!*(n-#)!)]` -/
def P1466719529718101249.Spec : Prop :=
  ∀ n, P1466719529718101249.a n = (A382040 n : ℚ)

end A382040

/-!
# A382042: E.g.f. A(x) satisfies A(x) = exp(x*C(x*A(x)^3)), where C(x) = 1 + x*C(x)^2 is the g.f. of A000108.

The programs for A382042, there is no canonical definition to state claims against.
-/

/-! ## A382042.P5785795337914451981

`A229511(A113130(n))`
-/

namespace A382042.P5785795337914451981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229511 (A113130 n).toNat

end

end A382042.P5785795337914451981

/-!
# A382043: E.g.f. A(x) satisfies A(x) = 1 + x*A(x)^3*exp(2*x*A(x)).

The programs for A382043, there is no canonical definition to state claims against.
-/

/-! ## A382043.P9633668548960047254

`A130714(A028345(n))`
-/

namespace A382043.P9633668548960047254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130714 (A028345 n).toNat

end

end A382043.P9633668548960047254

/-!
# A382044: E.g.f. A(x) satisfies A(x) = 1 + x*A(x)^4*exp(2*x*A(x)).

The programs for A382044, there is no canonical definition to state claims against.
-/

/-! ## A382044.P9504880575509440741

`∏{p}[4+A364705(A241600(n)), #-1]`
-/

namespace A382044.P9504880575509440741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 + A364705 (A241600 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((p : ℤ) - 1)

end

end A382044.P9504880575509440741

/-!
# A382048: Starting from n and decrement, d = 1 we repeatedly subtract d until we reach a multiple of d+1. Whereupon we set d := d+1 and continue the process. a(n) is the total number of subtractions required to reduce n to 0.

The programs for A382048, there is no canonical definition to state claims against.
-/

/-! ## A382048.P17692741846480412320

`A360679(A288814(n+4))`
-/

namespace A382048.P17692741846480412320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360679 (A288814 (n + 4)).toNat

end

end A382048.P17692741846480412320

/-! ## A382048.P9922786899189823015

`A000720(n+1)+char[A261699(n+1)]`
-/

namespace A382048.P9922786899189823015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261699 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A382048.P9922786899189823015

/-! ## A382048.P1186308439413282775

`A003849(A052952(n))+A000720(n+1)`
-/

namespace A382048.P1186308439413282775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (A052952 n).toNat + A000720 (n + 1)

end

end A382048.P1186308439413282775

/-! ## A382048.P7380430145166048747

`A063524(A087114(n))+A000720(n+1)`
-/

namespace A382048.P7380430145166048747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A087114 n).toNat + A000720 (n + 1)

end

end A382048.P7380430145166048747

/-! ## A382048.P15859965155083718521

`A121373(A147600(n))+A000720(n+1)`
-/

namespace A382048.P15859965155083718521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A147600 n).toNat + A000720 (n + 1)

end

end A382048.P15859965155083718521

/-!
# A382049: Numbers k such that k +- 2 and k +- 3 are all semiprimes.

The programs for A382049, there is no canonical definition to state claims against.
-/

/-! ## A382049.P4795844688783313864

`3*A014574(A194427(n+1))`
-/

namespace A382049.P4795844688783313864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A014574 (A194427 (n + 1)).toNat

end

end A382049.P4795844688783313864

/-! ## A382049.P8292122003138291659

`∩[A000203(A108605(n+1)), A054735(n+1)]`
-/

namespace A382049.P8292122003138291659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A108605 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382049.P8292122003138291659

/-! ## A382049.P17752019314924296324

`∩[A008486(A014574(n+1)), A054735(n+1)]`
-/

namespace A382049.P17752019314924296324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A014574 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382049.P17752019314924296324

/-! ## A382049.P8005968994706138132

`∩[A082496(n+1)+1, A324706(A108605(n+1))]`
-/

namespace A382049.P8005968994706138132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082496 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324706 (A108605 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382049.P8005968994706138132

/-! ## A382049.P6746698442109963247

`∩[A324706(A108605(n+1)), A176810(n+1)-2]`
-/

namespace A382049.P6746698442109963247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324706 (A108605 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176810 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382049.P6746698442109963247

/-!
# A382051: Primes prime(k) such that k*log(k)/prime(k) < (k-1)*log(k-1)/prime(k-1).

The programs for A382051, there is no canonical definition to state claims against.
-/

/-! ## A382051.P13133656521541872618

`A361823(A382083(n+2))`
-/

namespace A382051.P13133656521541872618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361823 (A382083 (n + 2)).toNat

end

end A382051.P13133656521541872618

/-! ## A382051.P11463255494964760012

`∩[A331417(n), A361823(n+1)]`
-/

namespace A382051.P11463255494964760012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331417 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382051.P11463255494964760012

/-! ## A382051.P8690724535840770399

`∩[A113626(n+1), A300097(n+1)]`
-/

namespace A382051.P8690724535840770399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382051.P8690724535840770399

/-! ## A382051.P7997619077054897237

`∩[A113626(n+1), A361823(n+1)]`
-/

namespace A382051.P7997619077054897237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382051.P7997619077054897237

/-!
# A382052: Primes prime(k) such that k*log(k)/prime(k) > (k-1)*log(k-1)/prime(k-1).

The programs for A382052, there is no canonical definition to state claims against.
-/

/-! ## A382052.P8618707860698810630

`eq[A182256(n), A192227(n+1)]`
-/

namespace A382052.P8618707860698810630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182256 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192227 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382052.P8618707860698810630

/-! ## A382052.P14705129444557446161

`record[A051698(A247665(n+1)/(A354255(n+1)%2+1))]`
-/

namespace A382052.P14705129444557446161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 (SequenceMachineLib.roundAway ((A247665 (n + 1) : ℚ) / (Int.tmod (A354255 (n + 1)) 2 + 1 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382052.P14705129444557446161

/-! ## A382052.P13247198865882124620

`record[A051698(A247665(n+1)/(A248379(n+1)%2+1))]`
-/

namespace A382052.P13247198865882124620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 (SequenceMachineLib.roundAway ((A247665 (n + 1) : ℚ) / (Int.tmod (A248379 (n + 1)) 2 + 1 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382052.P13247198865882124620

/-! ## A382052.P2078499730507500428

`or(A000002(A002426(n)), A023229(n+1))`
-/

namespace A382052.P2078499730507500428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000002 (A002426 n).toNat) (A023229 (n + 1))

end

end A382052.P2078499730507500428

/-! ## A382052.P17098227063039650667

`or(A000164(A320563(n)), A023229(n+1))`
-/

namespace A382052.P17098227063039650667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000164 (A320563 n).toNat) (A023229 (n + 1))

end

end A382052.P17098227063039650667

/-!
# A382053: Numbers k such that Fibonacci(k) has a Fibonacci number of 1's in its binary representation.

The programs for A382053, there is no canonical definition to state claims against.
-/

/-! ## A382053.P11197691031136728298

`lt[0, A010056(A011373(n))]`
-/

namespace A382053.P11197691031136728298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010056 (A011373 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A382053.P11197691031136728298

/-!
# A382054: a(n) = least positive integer m such that when m*(m+1) is written in base n, it does not contain the digit n-1 and contains every single digit from 0 to n-2 exactly once, or 0 if no such number exists.

The programs for A382054, there is no canonical definition to state claims against.
-/

/-! ## A382054.P4111337979114833711

`A333654(A163932(n+2))`
-/

namespace A382054.P4111337979114833711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333654 (A163932 (n + 2)).toNat

end

end A382054.P4111337979114833711

/-! ## A382054.P2433751927777986910

`A077183(A045520(n+1)^A089839(n))`
-/

namespace A382054.P2433751927777986910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077183 (SequenceMachineLib.roundAway ((A045520 (n + 1) : ℚ) ^ (A089839 n : ℤ))).toNat

end

end A382054.P2433751927777986910

/-!
# A382055: a(n) = least positive integer m such that when m*(m+1) is written in base n, it does not contain the digits 0 or n-1 and contains every single digit from 1 to n-2 exactly once, or 0 if no such number exists.

The programs for A382055, there is no canonical definition to state claims against.
-/

/-! ## A382055.P2328503522544276621

`A003963(A260006(n+4))%A001700(n)`
-/

namespace A382055.P2328503522544276621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003963 (A260006 (n + 4)).toNat) (A001700 n)

end

end A382055.P2328503522544276621

/-!
# A382056: Remove every copy of the largest digit of n; if any digits remain, return the number formed by arranging the remaining digits in nondecreasing order. If no digits remain, return 0.

The programs for A382056, there is no canonical definition to state claims against.
-/

/-! ## A382056.P8428904159436351028

`A054054(A056544(n+1)-A054055(n+1))`
-/

namespace A382056.P8428904159436351028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054054 (A056544 (n + 1) - A054055 (n + 1)).toNat

end

end A382056.P8428904159436351028

/-! ## A382056.P3413704886100202253

`A073730(n+1)%A054055(A056544(n+1))`
-/

namespace A382056.P3413704886100202253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073730 (n + 1)) (A054055 (A056544 (n + 1)).toNat)

end

end A382056.P3413704886100202253

/-! ## A382056.P17882577135385329109

`A088470(n+1)%9`
-/

namespace A382056.P17882577135385329109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088470 (n + 1)) 9

end

end A382056.P17882577135385329109

/-! ## A382056.P5947793459170337023

`A004184(A088470(n+1))`
-/

namespace A382056.P5947793459170337023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004184 (A088470 (n + 1)).toNat

end

end A382056.P5947793459170337023

/-!
# A382057: Z-sequence for the Riordan triangle A125166.

The programs for A382057, the canonical program `A382057.P18314422554164721107` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382057 has offset 0).

The definition of A382057 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382057.P18314422554164721107

`ogf((8+19x+18x^2+6x^3)/(1+7x+12x^2+6x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382057

/-- `ogf((8+19x+18x^2+6x^3)/(1+7x+12x^2+6x^3))` -/
def P18314422554164721107.Spec : Prop :=
  ∀ n, P18314422554164721107.a n = A382057 n

theorem P18314422554164721107.correct : P18314422554164721107.Spec := by
  intro n
  simp only [A382057]

end A382057

/-!
# A382058: E.g.f. A(x) satisfies A(x) = exp(x*B(x*A(x))^2), where B(x) = 1 + x*B(x)^3 is the g.f. of A001764.

The programs for A382058, there is no canonical definition to state claims against.
-/

/-! ## A382058.P10122802422225295276

`A066255((2*n+1)^(n-1))`
-/

namespace A382058.P10122802422225295276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066255 (SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A382058.P10122802422225295276

/-!
# A382059: E.g.f. A(x) satisfies A(x) = exp(x*B(x*A(x))^3), where B(x) = 1 + x*B(x)^4 is the g.f. of A002293.

The programs for A382059, there is no canonical definition to state claims against.
-/

/-! ## A382059.P9230000105678363717

`A005117(A026636(n²))`
-/

namespace A382059.P9230000105678363717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A026636 (n ^ 2)).toNat

end

end A382059.P9230000105678363717

/-!
# A382060: Number of rooted ordered trees with n nodes such that the degree of each node is less than or equal to its depth plus one.

The programs for A382060, there is no canonical definition to state claims against.
-/

/-! ## A382060.P7427172144095827713

`floor(A030195(n)/A010895(n+1))+1`
-/

namespace A382060.P7427172144095827713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A030195 n : ℚ) / (A010895 (n + 1) : ℚ)⌋ + 1

end

end A382060.P7427172144095827713

/-! ## A382060.P9107747415483507054

`A177849(A018039(n))`
-/

namespace A382060.P9107747415483507054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177849 (A018039 n).toNat

end

end A382060.P9107747415483507054

/-! ## A382060.P3859731364533860225

`A172152(A274882(n))`
-/

namespace A382060.P3859731364533860225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172152 (A274882 n).toNat

end

end A382060.P3859731364533860225

/-! ## A382060.P11047407914569158710

`A381434(A068031(n))`
-/

namespace A382060.P11047407914569158710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381434 (A068031 n).toNat

end

end A382060.P11047407914569158710

/-!
# A382061: Numbers whose number of divisors is divisible by their number of unitary divisors.

The programs for A382061, there is no canonical definition to state claims against.
-/

/-! ## A382061.P11655443622125797190

`comp[A368714(n+1)%A073692(3*n)]`
-/

namespace A382061.P11655443622125797190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A368714 (n + 1)) (A073692 (3 * n))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A382061.P11655443622125797190

/-! ## A382061.P26676819961028644

`comp[A368714(n+1)%A343104(n+1)]`
-/

namespace A382061.P26676819961028644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A368714 (n + 1)) (A343104 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A382061.P26676819961028644

/-! ## A382061.P14255420134328572200

`∪[A268335(n+1), A324333(A101870(n+1))]`
-/

namespace A382061.P14255420134328572200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324333 (A101870 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382061.P14255420134328572200

/-! ## A382061.P15215171903029951118

`lt[A348271(n+1), A349059(A071364(n+1))]+1`
-/

namespace A382061.P15215171903029951118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348271 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349059 (A071364 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A382061.P15215171903029951118

/-! ## A382061.P14103280195604766213

`∪[A268335(n+1), A377431(A136446(3*(n+1)))]`
-/

namespace A382061.P14103280195604766213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377431 (A136446 (3 * (n + 1))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382061.P14103280195604766213

/-! ## A382061.P6156620570901597837

`eq[A134824(A005250(n+1)), A376139(n+1)]+1`
-/

namespace A382061.P6156620570901597837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 (A005250 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376139 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A382061.P6156620570901597837

/-! ## A382061.P2535154522532398067

`lt[A348271(n+1), A349059(n+1)]+1`
-/

namespace A382061.P2535154522532398067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348271 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349059 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A382061.P2535154522532398067

/-!
# A382062: Powerful numbers whose number of divisors is divisible by their number of unitary divisors.

The programs for A382062, there is no canonical definition to state claims against.
-/

/-! ## A382062.P16956845563174222500

`record[A057521(A382061(n+1))]`
-/

namespace A382062.P16956845563174222500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A382061 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382062.P16956845563174222500

/-! ## A382062.P16143866080225557653

`∩[A001694(n+1), A382061(n+1)]`
-/

namespace A382062.P16143866080225557653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382062.P16143866080225557653

/-! ## A382062.P6598300904176840781

`∩[A377819(n+1), A382061(n+1)]`
-/

namespace A382062.P6598300904176840781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382062.P6598300904176840781

/-! ## A382062.P16623156248123248296

`filter[A382061(n+1), A112526(#)]`
-/

namespace A382062.P16623156248123248296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A382062.P16623156248123248296

/-! ## A382062.P4419644327338783755

`∪[A102834(n+1), A121217(A097733(n))]`
-/

namespace A382062.P4419644327338783755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121217 (A097733 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382062.P4419644327338783755

/-!
# A382063: Numbers whose number of coreful divisors is divisible by their number of exponential divisors.

The programs for A382063, there is no canonical definition to state claims against.
-/

/-! ## A382063.P13680728505990012210

`∪[A004709(n+1), A126004(A110474(n+1))]`
-/

namespace A382063.P13680728505990012210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126004 (A110474 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382063.P13680728505990012210

/-! ## A382063.P9658350888352102205

`∪[A004709(n+1), A126004(A166402(n+1))]`
-/

namespace A382063.P9658350888352102205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126004 (A166402 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382063.P9658350888352102205

/-!
# A382067: Lexicographically earliest sequence of distinct positive integers such that the product of two consecutive terms is always a factorial number.

The programs for A382067, there is no canonical definition to state claims against.
-/

/-! ## A382067.P10209942975437632023

`(n+1)*A000027(a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A382067.P10209942975437632023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n + 1 : ℤ) * A000027 (a (n - 2)).toNat

end

end A382067.P10209942975437632023

/-! ## A382067.P3624019829542652572

`(n+1)*a(A046660(2^(n-1)))` with `a(0)=1`
-/

namespace A382067.P3624019829542652572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a (A046660 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat).toNat

end

end A382067.P3624019829542652572

/-! ## A382067.P4299063221975783959

`(n+1-val(n, A075978(n)))*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A382067.P4299063221975783959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ((n + 1 : ℤ) - (SequenceMachineLib.valuation n (A075978 n).toNat : ℤ)) * a (n - 2)

end

end A382067.P4299063221975783959

/-! ## A382067.P6583774672817074079

`(n+1)%A107722(3*n+1)*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A382067.P6583774672817074079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.tmod (n + 1 : ℤ) (A107722 (3 * n + 1)) * a (n - 2)

end

end A382067.P6583774672817074079

/-!
# A382069: Row sums of the triangular array in A199408.

The programs for A382069, the canonical program `A382069.P7816256565130258159` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382069 has offset 1).

The definition of A382069 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382069.P7816256565130258159

`A000217(n+1)+A000290(n+1)-A018804(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382069

/-- `A000217(n+1)+A000290(n+1)-A018804(n+1)` -/
def P7816256565130258159.Spec : Prop :=
  ∀ n, P7816256565130258159.a n = A382069 (n + 1)

theorem P7816256565130258159.correct : P7816256565130258159.Spec := by
  intro n
  simp only [A382069, Nat.add_sub_cancel]

end A382069

/-! ## A382069.P8655288634907300571

`A344485(n+1)+∑[n+1]`
-/

namespace A382069.P8655288634907300571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344485 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A382069.P8655288634907300571

namespace A382069

/-- `A344485(n+1)+∑[n+1]` -/
def P8655288634907300571.Spec : Prop :=
  ∀ n, P8655288634907300571.a n = A382069 (n + 1)

end A382069

/-! ## A382069.P17013958468882213117

`∑[A016777(n)]-A006579(n+1)`
-/

namespace A382069.P17013958468882213117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A006579 (n + 1)

end

end A382069.P17013958468882213117

namespace A382069

/-- `∑[A016777(n)]-A006579(n+1)` -/
def P17013958468882213117.Spec : Prop :=
  ∀ n, P17013958468882213117.a n = A382069 (n + 1)

end A382069

/-! ## A382069.P11919975680725842261

`∑[A016789(n)]-A018804(n+1)`
-/

namespace A382069.P11919975680725842261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A018804 (n + 1)

end

end A382069.P11919975680725842261

namespace A382069

/-- `∑[A016789(n)]-A018804(n+1)` -/
def P11919975680725842261.Spec : Prop :=
  ∀ n, P11919975680725842261.a n = A382069 (n + 1)

end A382069

/-! ## A382069.P15373791067167741993

`A000326(n+1)-A006579(n+1)`
-/

namespace A382069.P15373791067167741993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 (n + 1) - A006579 (n + 1)

end

end A382069.P15373791067167741993

namespace A382069

/-- `A000326(n+1)-A006579(n+1)` -/
def P15373791067167741993.Spec : Prop :=
  ∀ n, P15373791067167741993.a n = A382069 (n + 1)

end A382069

/-! ## A382069.P11662221886410587155

`A049841(n+1)-A049829(n+1)`
-/

namespace A382069.P11662221886410587155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049841 (n + 1) - A049829 (n + 1)

end

end A382069.P11662221886410587155

namespace A382069

/-- `A049841(n+1)-A049829(n+1)` -/
def P11662221886410587155.Spec : Prop :=
  ∀ n, P11662221886410587155.a n = A382069 (n + 1)

end A382069

/-! ## A382069.P5554461186569874696

`A005448(n+1)-A268631(n+1)`
-/

namespace A382069.P5554461186569874696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005448 (n + 1) - A268631 (n + 1)

end

end A382069.P5554461186569874696

namespace A382069

/-- `A005448(n+1)-A268631(n+1)` -/
def P5554461186569874696.Spec : Prop :=
  ∀ n, P5554461186569874696.a n = A382069 (n + 1)

end A382069

/-! ## A382069.P8722610127094089896

`∑{d}[n+1, A000010(#)*A059028((n+1)/#)]`
-/

namespace A382069.P8722610127094089896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A059028 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A382069.P8722610127094089896

namespace A382069

/-- `∑{d}[n+1, A000010(#)*A059028((n+1)/#)]` -/
def P8722610127094089896.Spec : Prop :=
  ∀ n, P8722610127094089896.a n = A382069 (n + 1)

end A382069

/-! ## A382069.P9218705920085598073

`A000217(n+1)+(n+1)²-A018804(n+1)`
-/

namespace A382069.P9218705920085598073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + ((n + 1) ^ 2 : ℤ) - A018804 (n + 1)

end

end A382069.P9218705920085598073

namespace A382069

/-- `A000217(n+1)+(n+1)²-A018804(n+1)` -/
def P9218705920085598073.Spec : Prop :=
  ∀ n, P9218705920085598073.a n = A382069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9218705920085598073.correct : P9218705920085598073.Spec := by
  intro n
  simp only [A382069, Nat.add_sub_cancel, A382069.P9218705920085598073.a, A382069.P7816256565130258159.a, A000217, A000217.P10269402890581615239.a, A000290, A000290.P12206242496348924484.a, A018804, A018804.P4748681952283325633.f1, A018804.P4748681952283325633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A382069

/-! ## A382069.P1761371109422837124

`∑[1+3*n]-∑{#}[n-1, gcd(n+1, #+1)]`
-/

namespace A382069.P1761371109422837124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ k ∈ Finset.range (f2 n + 1).toNat, Nat.gcd (n + 1) (k + 1) : ℕ) : ℤ)

end

end A382069.P1761371109422837124

namespace A382069

/-- `∑[1+3*n]-∑{#}[n-1, gcd(n+1, #+1)]` -/
def P1761371109422837124.Spec : Prop :=
  ∀ n, P1761371109422837124.a n = A382069 (n + 1)

end A382069

/-! ## A382069.P15699938918663710845

`A064276(n)-A178881(n+1)`
-/

namespace A382069.P15699938918663710845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064276 n - A178881 (n + 1)

end

end A382069.P15699938918663710845

namespace A382069

/-- `A064276(n)-A178881(n+1)` -/
def P15699938918663710845.Spec : Prop :=
  ∀ n, P15699938918663710845.a n = A382069 (n + 1)

end A382069

/-!
# A382070: Semiperimeter of the unique primitive Pythagorean triple whose inradius is the n-th prime and whose short leg is an odd number.

The programs for A382070, the canonical program `A382070.P7201143770269954328` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382070 has offset 1).

The definition of A382070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382070.P7201143770269954328

`(A000040(n+1)+1)*(2*A000040(n+1)+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382070

/-- `(A000040(n+1)+1)*(2*A000040(n+1)+1)` -/
def P7201143770269954328.Spec : Prop :=
  ∀ n, P7201143770269954328.a n = A382070 (n + 1)

theorem P7201143770269954328.correct : P7201143770269954328.Spec := by
  intro n
  simp only [A382070, Nat.add_sub_cancel]

end A382070

/-! ## A382070.P14895012044446025897

`C(A089241(1+n), 2)`
-/

namespace A382070.P14895012044446025897
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A089241 (1 + n)).toNat 2

end

end A382070.P14895012044446025897

namespace A382070

/-- `C(A089241(1+n), 2)` -/
def P14895012044446025897.Spec : Prop :=
  ∀ n, (P14895012044446025897.a n : ℤ) = A382070 (n + 1)

end A382070

/-! ## A382070.P8144603636907162235

`C(1+A072055(n+1), 2)`
-/

namespace A382070.P8144603636907162235
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A072055 (n + 1)).toNat 2

end

end A382070.P8144603636907162235

namespace A382070

/-- `C(1+A072055(n+1), 2)` -/
def P8144603636907162235.Spec : Prop :=
  ∀ n, (P8144603636907162235.a n : ℤ) = A382070 (n + 1)

end A382070

/-! ## A382070.P6118967842841232021

`C(A100484(1+n)+2, 2)`
-/

namespace A382070.P6118967842841232021
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A100484 (1 + n) + 2).toNat 2

end

end A382070.P6118967842841232021

namespace A382070

/-- `C(A100484(1+n)+2, 2)` -/
def P6118967842841232021.Spec : Prop :=
  ∀ n, (P6118967842841232021.a n : ℤ) = A382070 (n + 1)

end A382070

/-! ## A382070.P3992461342571833513

`C(A129069(n+1)-1, 2)`
-/

namespace A382070.P3992461342571833513
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A129069 (n + 1) - 1).toNat 2

end

end A382070.P3992461342571833513

namespace A382070

/-- `C(A129069(n+1)-1, 2)` -/
def P3992461342571833513.Spec : Prop :=
  ∀ n, (P3992461342571833513.a n : ℤ) = A382070 (n + 1)

end A382070

/-! ## A382070.P17757481038399250019

`A110833(n+1)+A036690(n+1)`
-/

namespace A382070.P17757481038399250019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110833 (n + 1) + A036690 (n + 1)

end

end A382070.P17757481038399250019

namespace A382070

/-- `A110833(n+1)+A036690(n+1)` -/
def P17757481038399250019.Spec : Prop :=
  ∀ n, P17757481038399250019.a n = A382070 (n + 1)

end A382070

/-! ## A382070.P12606135223496435986

`A367573(n+1)+A008864(n+1)`
-/

namespace A382070.P12606135223496435986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367573 (n + 1) + A008864 (n + 1)

end

end A382070.P12606135223496435986

namespace A382070

/-- `A367573(n+1)+A008864(n+1)` -/
def P12606135223496435986.Spec : Prop :=
  ∀ n, P12606135223496435986.a n = A382070 (n + 1)

end A382070

/-! ## A382070.P12600843320989600486

`A382097(n+1)-A000040(n+1)`
-/

namespace A382070.P12600843320989600486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382097 (n + 1) - A000040 (n + 1)

end

end A382070.P12600843320989600486

namespace A382070

/-- `A382097(n+1)-A000040(n+1)` -/
def P12600843320989600486.Spec : Prop :=
  ∀ n, P12600843320989600486.a n = A382070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12600843320989600486.correct : P12600843320989600486.Spec := by
  intro n
  simp only [A382070, Nat.add_sub_cancel, A382070.P12600843320989600486.a, A382070.P7201143770269954328.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A382097, A382097.P6504080317338827745.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382070

/-! ## A382070.P12124408251202518993

`A008864(n+1)*A072055(n+1)`
-/

namespace A382070.P12124408251202518993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) * A072055 (n + 1)

end

end A382070.P12124408251202518993

namespace A382070

/-- `A008864(n+1)*A072055(n+1)` -/
def P12124408251202518993.Spec : Prop :=
  ∀ n, P12124408251202518993.a n = A382070 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12124408251202518993.correct : P12124408251202518993.Spec := by
  sequence_tactic Tactics.offset_window_closers [A382070] [A382070.P12124408251202518993.a, A382070.P7201143770269954328.a] []

end A382070

/-! ## A382070.P17614790797136489332

`A098996(n+1)/A000040(n+1)`
-/

namespace A382070.P17614790797136489332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098996 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A382070.P17614790797136489332

namespace A382070

/-- `A098996(n+1)/A000040(n+1)` -/
def P17614790797136489332.Spec : Prop :=
  ∀ n, P17614790797136489332.a n = (A382070 (n + 1) : ℚ)

end A382070

/-! ## A382070.P646486784834741151

`A036690(n+1)+A036690(n+1)+A008864(n+1)`
-/

namespace A382070.P646486784834741151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036690 (n + 1) + (A036690 (n + 1) + A008864 (n + 1))

end

end A382070.P646486784834741151

namespace A382070

/-- `A036690(n+1)+A036690(n+1)+A008864(n+1)` -/
def P646486784834741151.Spec : Prop :=
  ∀ n, P646486784834741151.a n = A382070 (n + 1)

end A382070

/-! ## A382070.P11910308852190385231

`A060800(n+1)+A060800(n+1)+A006093(n+1)`
-/

namespace A382070.P11910308852190385231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060800 (n + 1) + (A060800 (n + 1) + A006093 (n + 1))

end

end A382070.P11910308852190385231

namespace A382070

/-- `A060800(n+1)+A060800(n+1)+A006093(n+1)` -/
def P11910308852190385231.Spec : Prop :=
  ∀ n, P11910308852190385231.a n = A382070 (n + 1)

end A382070

/-! ## A382070.P10265653698962510316

`A110833(n+1)+A110833(n+1)-A008864(n+1)`
-/

namespace A382070.P10265653698962510316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110833 (n + 1) + (A110833 (n + 1) - A008864 (n + 1))

end

end A382070.P10265653698962510316

namespace A382070

/-- `A110833(n+1)+A110833(n+1)-A008864(n+1)` -/
def P10265653698962510316.Spec : Prop :=
  ∀ n, P10265653698962510316.a n = A382070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10265653698962510316.correct : P10265653698962510316.Spec := by
  intro n
  simp only [A382070, Nat.add_sub_cancel, A382070.P10265653698962510316.a, A382070.P7201143770269954328.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A110833, A110833.P2318291333998140493.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382070

/-! ## A382070.P5109860704962846608

`(A008864(n+1)+A000040(n+1))*A008864(n+1)`
-/

namespace A382070.P5109860704962846608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) + A000040 (n + 1)) * A008864 (n + 1)

end

end A382070.P5109860704962846608

namespace A382070

/-- `(A008864(n+1)+A000040(n+1))*A008864(n+1)` -/
def P5109860704962846608.Spec : Prop :=
  ∀ n, P5109860704962846608.a n = A382070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5109860704962846608.correct : P5109860704962846608.Spec := by
  intro n
  simp only [A382070, Nat.add_sub_cancel, A382070.P5109860704962846608.a, A382070.P7201143770269954328.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382070

/-! ## A382070.P17837900301981539144

`(A028815(n+1)+A000040(n+1))*A028815(n+1)`
-/

namespace A382070.P17837900301981539144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028815 (n + 1) + A000040 (n + 1)) * A028815 (n + 1)

end

end A382070.P17837900301981539144

namespace A382070

/-- `(A028815(n+1)+A000040(n+1))*A028815(n+1)` -/
def P17837900301981539144.Spec : Prop :=
  ∀ n, P17837900301981539144.a n = A382070 (n + 1)

end A382070

/-! ## A382070.P4116735642867184268

`A008864(n+1)+A008864(n+1)*A100484(n+1)`
-/

namespace A382070.P4116735642867184268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + A008864 (n + 1) * A100484 (n + 1)

end

end A382070.P4116735642867184268

namespace A382070

/-- `A008864(n+1)+A008864(n+1)*A100484(n+1)` -/
def P4116735642867184268.Spec : Prop :=
  ∀ n, P4116735642867184268.a n = A382070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4116735642867184268.correct : P4116735642867184268.Spec := by
  intro n
  simp only [A382070, Nat.add_sub_cancel, A382070.P4116735642867184268.a, A382070.P7201143770269954328.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382070

/-! ## A382070.P6015767870461683892

`A028815(n+1)*A089241(n+1)-A028815(n+1)`
-/

namespace A382070.P6015767870461683892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 (n + 1) * A089241 (n + 1) - A028815 (n + 1)

end

end A382070.P6015767870461683892

namespace A382070

/-- `A028815(n+1)*A089241(n+1)-A028815(n+1)` -/
def P6015767870461683892.Spec : Prop :=
  ∀ n, P6015767870461683892.a n = A382070 (n + 1)

end A382070

/-! ## A382070.P9876214185674333096

`A036690(n+1)+A178398(n+1)/A000040(n+1)`
-/

namespace A382070.P9876214185674333096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036690 (n + 1) : ℚ) + (A178398 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A382070.P9876214185674333096

namespace A382070

/-- `A036690(n+1)+A178398(n+1)/A000040(n+1)` -/
def P9876214185674333096.Spec : Prop :=
  ∀ n, P9876214185674333096.a n = (A382070 (n + 1) : ℚ)

end A382070

/-! ## A382070.P4717891456627653960

`A110833(n+1)+A178398(n+1)/A008864(n+1)`
-/

namespace A382070.P4717891456627653960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110833 (n + 1) : ℚ) + (A178398 (n + 1) : ℚ) / (A008864 (n + 1) : ℚ)

end

end A382070.P4717891456627653960

namespace A382070

/-- `A110833(n+1)+A178398(n+1)/A008864(n+1)` -/
def P4717891456627653960.Spec : Prop :=
  ∀ n, P4717891456627653960.a n = (A382070 (n + 1) : ℚ)

end A382070

/-! ## A382070.P405419062730650510

`(A008864(n+1)+A008578(n+2))*A008864(n+1)`
-/

namespace A382070.P405419062730650510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) + A008578 (n + 2)) * A008864 (n + 1)

end

end A382070.P405419062730650510

namespace A382070

/-- `(A008864(n+1)+A008578(n+2))*A008864(n+1)` -/
def P405419062730650510.Spec : Prop :=
  ∀ n, P405419062730650510.a n = A382070 (n + 1)

end A382070

/-!
# A382072: Lexicographically earliest sequence of distinct positive integers such that for any n > 0, n*a(n) is a factorial number.

The programs for A382072, there is no canonical definition to state claims against.
-/

/-! ## A382072.P8843298397429728776

`A373168(A119992(n+1)^(A326450(n+1)+1))`
-/

namespace A382072.P8843298397429728776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373168 (SequenceMachineLib.roundAway ((A119992 (n + 1) : ℚ) ^ (A326450 (n + 1) + 1 : ℤ))).toNat

end

end A382072.P8843298397429728776

/-!
# A382073: Semiprimes with sum of digits 4.

The programs for A382073, there is no canonical definition to state claims against.
-/

/-! ## A382073.P5604991727984918145

`∩[A052218(n+1), A118691(n+1)]`
-/

namespace A382073.P5604991727984918145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118691 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382073.P5604991727984918145

/-! ## A382073.P5913652434840836764

`∩[A052218(n+1), A244863(n+1)]`
-/

namespace A382073.P5913652434840836764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382073.P5913652434840836764

/-! ## A382073.P578826480733599229

`∩[A028838(n+1), A118688(n+1)]`
-/

namespace A382073.P578826480733599229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118688 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382073.P578826480733599229

/-! ## A382073.P5752342963080682796

`∩[A028838(n+1), A118691(n+1)]`
-/

namespace A382073.P5752342963080682796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118691 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382073.P5752342963080682796

/-! ## A382073.P17934945648026841060

`∩[A052218(n+1), A118688(n+1)]`
-/

namespace A382073.P17934945648026841060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118688 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382073.P17934945648026841060

/-!
# A382074: a(n) is the number of solutions to phi(x) + phi(n-x) = phi(n) where 1 <= x <= floor(n/2).

The programs for A382074, there is no canonical definition to state claims against.
-/

/-! ## A382074.P15613822974681606267

`ceil(A110174(1+n)/2)`
-/

namespace A382074.P15613822974681606267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A110174 (1 + n) : ℚ) / 2⌉

end

end A382074.P15613822974681606267

/-! ## A382074.P4814522896763795521

`round(A110174(n+1)/2)`
-/

namespace A382074.P4814522896763795521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A110174 (n + 1) : ℚ) / 2)

end

end A382074.P4814522896763795521

/-! ## A382074.P10966870106159744446

`A110654(A110174(1+n))`
-/

namespace A382074.P10966870106159744446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A110174 (1 + n)).toNat

end

end A382074.P10966870106159744446

/-! ## A382074.P4383140126639165231

`A004526(A110174(n+1)+1)`
-/

namespace A382074.P4383140126639165231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A110174 (n + 1) + 1).toNat

end

end A382074.P4383140126639165231

/-! ## A382074.P17179341432969545617

`floor((A110174(n+1)+A057427(n))/2)`
-/

namespace A382074.P17179341432969545617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A110174 (n + 1) + A057427 n : ℚ) / 2⌋

end

end A382074.P17179341432969545617

/-!
# A382076: Number of integer partitions of n whose run-sums are not all equal.

The programs for A382076, there is no canonical definition to state claims against.
-/

/-! ## A382076.P8527735265919413857

`A000041(n)-A304442(n)`
-/

namespace A382076.P8527735265919413857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A304442 n

end

end A382076.P8527735265919413857

/-! ## A382076.P14729879039374802260

`A213598(n)-A304442(n)`
-/

namespace A382076.P14729879039374802260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n - A304442 n

end

end A382076.P14729879039374802260

/-! ## A382076.P6069887969402998671

`∑[A002865(n)]-A304442(n)`
-/

namespace A382076.P6069887969402998671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A304442 n

end

end A382076.P6069887969402998671

/-! ## A382076.P383580551661442954

`1+A000065(n)-A304442(n)`
-/

namespace A382076.P383580551661442954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000065 n - A304442 n

end

end A382076.P383580551661442954

/-! ## A382076.P1772227369544149436

`A035363(2*n)-A304442(n)`
-/

namespace A382076.P1772227369544149436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) - A304442 n

end

end A382076.P1772227369544149436

/-!
# A382077: Number of integer partitions of n that can be partitioned into a set of sets.

The programs for A382077, there is no canonical definition to state claims against.
-/

/-! ## A382077.P2227799080837676477

`A000041(n)-A382078(n)`
-/

namespace A382077.P2227799080837676477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A382078 n

end

end A382077.P2227799080837676477

/-! ## A382077.P10138327137494894231

`sqrt(A001255(n))-A382078(n)`
-/

namespace A382077.P10138327137494894231
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A382078 n : ℝ)

end

end A382077.P10138327137494894231

/-! ## A382077.P7801059804701588746

`∑[A002865(n)]-A382078(n)`
-/

namespace A382077.P7801059804701588746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A382078 n

end

end A382077.P7801059804701588746

/-! ## A382077.P7010681789712692811

`A240305(n)+A240308(n)-A382078(n)`
-/

namespace A382077.P7010681789712692811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240305 n + (A240308 n - A382078 n)

end

end A382077.P7010681789712692811

/-! ## A382077.P5416910619320373851

`A240306(n)+A240309(n)-A382078(n)`
-/

namespace A382077.P5416910619320373851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240306 n + (A240309 n - A382078 n)

end

end A382077.P5416910619320373851

/-!
# A382078: Number of integer partitions of n that cannot be partitioned into a set of sets.

The programs for A382078, there is no canonical definition to state claims against.
-/

/-! ## A382078.P13867433541495585200

`A000041(n)-A382077(n)`
-/

namespace A382078.P13867433541495585200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A382077 n

end

end A382078.P13867433541495585200

/-! ## A382078.P11745259097180268852

`∑[A002865(n)]-A382077(n)`
-/

namespace A382078.P11745259097180268852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A382077 n

end

end A382078.P11745259097180268852

/-! ## A382078.P15252248413065007813

`A238121(A000217(n))-A382077(n)`
-/

namespace A382078.P15252248413065007813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238121 (A000217 n).toNat - A382077 n

end

end A382078.P15252248413065007813

/-! ## A382078.P3841007017615606553

`A240305(n)+A240308(n)-A382077(n)`
-/

namespace A382078.P3841007017615606553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240305 n + (A240308 n - A382077 n)

end

end A382078.P3841007017615606553

/-! ## A382078.P3013863789963533411

`A240306(n)+A240309(n)-A382077(n)`
-/

namespace A382078.P3013863789963533411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240306 n + (A240309 n - A382077 n)

end

end A382078.P3013863789963533411

/-!
# A382080: Number of ways to partition the prime indices of n into sets with a common sum.

The programs for A382080, there is no canonical definition to state claims against.
-/

/-! ## A382080.P1582040873743010349

`A346418(1+n)-A363127(n+1)`
-/

namespace A382080.P1582040873743010349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346418 (1 + n) - A363127 (n + 1)

end

end A382080.P1582040873743010349

/-! ## A382080.P5763402117024739626

`A346418(n+1)*A384667(n+1)`
-/

namespace A382080.P5763402117024739626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346418 (n + 1) * A384667 (n + 1)

end

end A382080.P5763402117024739626

/-! ## A382080.P3711961439860311609

`xor(A346418(n+1), A363127(n+1))`
-/

namespace A382080.P3711961439860311609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A346418 (n + 1)) (A363127 (n + 1))

end

end A382080.P3711961439860311609

/-! ## A382080.P14647338293593498820

`and(A335550(n+1), A346418(n+1))`
-/

namespace A382080.P14647338293593498820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A335550 (n + 1)) (A346418 (n + 1))

end

end A382080.P14647338293593498820

/-! ## A382080.P13381826196889396343

`C(A071625(A134611(n+1)), A071625(n+1))`
-/

namespace A382080.P13381826196889396343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A071625 (A134611 (n + 1)).toNat).toNat (A071625 (n + 1)).toNat

end

end A382080.P13381826196889396343

/-!
# A382081: a(n) = binomial(n,3) + 6*binomial(n,4) + 15*binomial(n,5) + 15*binomial(n,6).

The programs for A382081, the canonical program `A382081.P16347205408547733036` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382081 has offset 0).

The definition of A382081 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n, 3)+6*C(n, 4)+15*C(n, 5)+15*C(n, 6)` (program `A382081.P16347205408547733036`, by `A382081.P16347205408547733036.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382081.P3849280464597893441

`ogf((x^3+3x^4+6x^5+5x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A382081.P3849280464597893441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 3, 6, 5] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A382081.P3849280464597893441

namespace A382081

/-- `ogf((x^3+3x^4+6x^5+5x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P3849280464597893441.Spec : Prop :=
  ∀ n, P3849280464597893441.a n = A382081 n

/-- Found by the tactic `generating_function`. -/
theorem P3849280464597893441.correct : P3849280464597893441.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382081, Nat.add_sub_cancel, A382081.P3849280464597893441.a, A382081.P16347205408547733036.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A382081

/-! ## A382081.P16347205408547733036

`C(n, 3)+6*C(n, 4)+15*C(n, 5)+15*C(n, 6)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382081

/-- `C(n, 3)+6*C(n, 4)+15*C(n, 5)+15*C(n, 6)` -/
def P16347205408547733036.Spec : Prop :=
  ∀ n, (P16347205408547733036.a n : ℤ) = A382081 n

theorem P16347205408547733036.correct : P16347205408547733036.Spec := by
  intro n
  simp only [A382081]

end A382081

/-! ## A382081.P1270244790301346318

`(n-2)*(n-1)*n*(n^3-6*n²+17*n-16)/48`
-/

namespace A382081.P1270244790301346318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 2) * ((n : ℤ) - 1) * (n : ℤ) * ((n ^ 3 : ℤ) - (6 * n ^ 2 : ℤ) + (17 * n : ℤ) - 16) : ℚ) / 48

end

end A382081.P1270244790301346318

namespace A382081

/-- `(n-2)*(n-1)*n*(n^3-6*n²+17*n-16)/48` -/
def P1270244790301346318.Spec : Prop :=
  ∀ n, P1270244790301346318.a n = (A382081 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1270244790301346318.correct : P1270244790301346318.Spec := by
  intro n
  simp only [A382081, Nat.add_sub_cancel, A382081.P1270244790301346318.a, A382081.P16347205408547733036.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A382081

/-!
# A382082: F(k) such that F(k) + (F(k) reversed) is a palindrome, where F(k) is a Fibonacci number.

The programs for A382082, there is no canonical definition to state claims against.
-/

/-! ## A382082.P2489871602082370640

`∩[A142881(n), A293292(n+1)]`
-/

namespace A382082.P2489871602082370640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142881 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382082.P2489871602082370640

/-! ## A382082.P13938867446389381989

`filter[A007091(n), A010056(#)]`
-/

namespace A382082.P13938867446389381989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010056 (f1 j).toNat = 1) n)

end

end A382082.P13938867446389381989

/-! ## A382082.P741010342611931082

`eq[n, A035514(A167831(n))]`
-/

namespace A382082.P741010342611931082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035514 (A167831 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A382082.P741010342611931082

/-! ## A382082.P14596032953533221491

`eq[A035515(n), A167831(n)]`
-/

namespace A382082.P14596032953533221491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035515 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167831 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382082.P14596032953533221491

/-!
# A382083: a(n) is the ratio between A382067(n) and A382067(n+2).

The programs for A382083, there is no canonical definition to state claims against.
-/

/-! ## A382083.P11612286287009126370

`max(A382067(n+1), A382067(n+3))/min(A382067(n+1), A382067(n+3))`
-/

namespace A382083.P11612286287009126370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (max (A382067 (n + 1)) (A382067 (n + 3)) : ℚ) / (min (A382067 (n + 1)) (A382067 (n + 3)) : ℚ)

end

end A382083.P11612286287009126370

/-! ## A382083.P3858172976788196375

`A126762(A090106(2*(n+1)))-n`
-/

namespace A382083.P3858172976788196375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126762 (A090106 (2 * (n + 1))).toNat - (n : ℤ)

end

end A382083.P3858172976788196375

/-! ## A382083.P15072624079770365232

`A077662(or(1, C(A185327(2*n+1), n)))+2+n`
-/

namespace A382083.P15072624079770365232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077662 (Nat.lor 1 (Nat.choose (A185327 (2 * n + 1)).toNat n)) + 2 + (n : ℤ)

end

end A382083.P15072624079770365232

/-!
# A382084: a(n) = 90*binomial(n,6) + 18*binomial(n,4) + 3*binomial(n,2) + 1.

The programs for A382084, the canonical program `A382084.P17271633145304171838` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382084 has offset 0).

The definition of A382084 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `90*C(n, 6)+18*C(n, 4)+3*C(n, 2)+1` (program `A382084.P17271633145304171838`, by `A382084.P17271633145304171838.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382084.P7412000829424146669

`ogf((1-6x+18x^2-32x^3+51x^4-54x^5+112x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A382084.P7412000829424146669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 18, -32, 51, -54, 112] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A382084.P7412000829424146669

namespace A382084

/-- `ogf((1-6x+18x^2-32x^3+51x^4-54x^5+112x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P7412000829424146669.Spec : Prop :=
  ∀ n, P7412000829424146669.a n = A382084 n

/-- Found by the tactic `generating_function`. -/
theorem P7412000829424146669.correct : P7412000829424146669.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382084, Nat.add_sub_cancel, A382084.P7412000829424146669.a, A382084.P17271633145304171838.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A382084

/-! ## A382084.P17271633145304171838

`90*C(n, 6)+18*C(n, 4)+3*C(n, 2)+1`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382084

/-- `90*C(n, 6)+18*C(n, 4)+3*C(n, 2)+1` -/
def P17271633145304171838.Spec : Prop :=
  ∀ n, (P17271633145304171838.a n : ℤ) = A382084 n

theorem P17271633145304171838.correct : P17271633145304171838.Spec := by
  intro n
  simp only [A382084]

end A382084

/-! ## A382084.P10012368894044667283

`A266534(A371792(n))+A264428(n)`
-/

namespace A382084.P10012368894044667283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266534 (A371792 n).toNat + A264428 n

end

end A382084.P10012368894044667283

namespace A382084

/-- `A266534(A371792(n))+A264428(n)` -/
def P10012368894044667283.Spec : Prop :=
  ∀ n, P10012368894044667283.a n = A382084 n

end A382084

/-!
# A382086: Expansion of e.g.f. (1/x) * Series_Reversion( x * exp(-x * C(x)) ), where C(x) = 1 + x*C(x)^2 is the g.f. of A000108.

The programs for A382086, there is no canonical definition to state claims against.
-/

/-! ## A382086.P10196588080544528911

`A127450(n!²)`
-/

namespace A382086.P10196588080544528911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127450 (Nat.factorial n ^ 2)

end

end A382086.P10196588080544528911

/-!
# A382087: Expansion of e.g.f. (1/x) * Series_Reversion( x * exp(-x * B(x)^2) ), where B(x) = 1 + x*B(x)^3 is the g.f. of A001764.

The programs for A382087, there is no canonical definition to state claims against.
-/

/-! ## A382087.P2972861623154265798

`A025505(A050719(a(n-1)+a(n-2)+1))` with `a(0)=1, a(1)=1, a(2)=7`
-/

namespace A382087.P2972861623154265798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 7] fun n a =>
  A025505 (A050719 (a (n - 1) + a (n - 2) + 1).toNat).toNat

end

end A382087.P2972861623154265798

/-!
# A382088: Expansion of e.g.f. (1/x) * Series_Reversion( x * exp(-x * B(x)^3) ), where B(x) = 1 + x*B(x)^4 is the g.f. of A002293.

The programs for A382088, there is no canonical definition to state claims against.
-/

/-! ## A382088.P3582530187570242161

`A345930(A361283(n)+A158836(n))`
-/

namespace A382088.P3582530187570242161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345930 (A361283 n + A158836 n).toNat

end

end A382088.P3582530187570242161

/-!
# A382092: Values taken by gcd(a^2 + b^2 + c^2, a*b*c), where a, b, c are positive integers.

The programs for A382092, there is no canonical definition to state claims against.
-/

/-! ## A382092.P16358014244872314846

`∪[A001481(n+2), A237708(A235142(n+1))]`
-/

namespace A382092.P16358014244872314846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237708 (A235142 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382092.P16358014244872314846

/-! ## A382092.P6588042237834417224

`lt[A255248(2*n+1), A319362(A244543(2*n))]`
-/

namespace A382092.P6588042237834417224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255248 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319362 (A244543 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382092.P6588042237834417224

/-! ## A382092.P11628594141066198022

`lt[A194449(A325353(n)), A004018(n)]`
-/

namespace A382092.P11628594141066198022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194449 (A325353 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382092.P11628594141066198022

/-! ## A382092.P15036939995424275490

`lt[A070176(n), A347440(A211337(n+1))]`
-/

namespace A382092.P15036939995424275490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347440 (A211337 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382092.P15036939995424275490

/-! ## A382092.P5691799022214746974

`lt[A014594(A014557(2*(n+2))), A004018(n)]`
-/

namespace A382092.P5691799022214746974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014594 (A014557 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382092.P5691799022214746974

/-!
# A382093: Sequence where k is appended after every (k-1)! occurrences of 1, with multiple values following a 1 listed in order.

The programs for A382093, there is no canonical definition to state claims against.
-/

/-! ## A382093.P2203172735159259547

`A080237(lt[A215788(3*n+2), A244125(2*n+3)])`
-/

namespace A382093.P2203172735159259547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215788 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244125 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080237 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A382093.P2203172735159259547

/-! ## A382093.P7675128650081150096

`A135352(A071230(n+1))`
-/

namespace A382093.P7675128650081150096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135352 (A071230 (n + 1)).toNat

end

end A382093.P7675128650081150096

/-! ## A382093.P16333765101846401999

`A105740(A274973(n+1))`
-/

namespace A382093.P16333765101846401999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105740 (A274973 (n + 1)).toNat

end

end A382093.P16333765101846401999

/-! ## A382093.P12639418144608866078

`A135352(A100214(n))`
-/

namespace A382093.P12639418144608866078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135352 (A100214 n).toNat

end

end A382093.P12639418144608866078

/-! ## A382093.P8068562610882587944

`A225743(A158646(n))`
-/

namespace A382093.P8068562610882587944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225743 (A158646 n).toNat

end

end A382093.P8068562610882587944

/-!
# A382094: Integers k such that k*2^k + 3 is prime.

The programs for A382094, there is no canonical definition to state claims against.
-/

/-! ## A382094.P12574369682037570805

`eq[A108437(n+1), A331128(n)]`
-/

namespace A382094.P12574369682037570805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382094.P12574369682037570805

/-! ## A382094.P2143420405544814882

`lt[A274130(n+1), A001358(A020639(n+3))]`
-/

namespace A382094.P2143420405544814882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274130 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (A020639 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382094.P2143420405544814882

/-! ## A382094.P10066027429707698138

`eq[A320086(A320086(2*(n+2))), A348500(3*n+4)]`
-/

namespace A382094.P10066027429707698138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320086 (A320086 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348500 (3 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382094.P10066027429707698138

/-!
# A382096: Number of rooted ordered trees with node weights summing to n, where the root has weight 0, non-root node weights are in {1,2,3}, and no nodes have the same weight as their parent node.

The programs for A382096, there is no canonical definition to state claims against.
-/

/-! ## A382096.P14974462696564484982

`A294648(A000055(n))+A001462(A001764(n))`
-/

namespace A382096.P14974462696564484982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294648 (A000055 n).toNat + A001462 (A001764 n).toNat

end

end A382096.P14974462696564484982

/-! ## A382096.P18186575068267821767

`A227911(round(exp(n)))`
-/

namespace A382096.P18186575068267821767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227911 (SequenceMachineLib.roundAway (Real.exp (n : ℝ))).toNat

end

end A382096.P18186575068267821767

/-! ## A382096.P15967163825068872827

`A297571(A059529(n))`
-/

namespace A382096.P15967163825068872827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297571 (A059529 n).toNat

end

end A382096.P15967163825068872827

/-!
# A382097: Sum of the legs of the unique primitive Pythagorean triple whose inradius is the n-th prime and whose short leg is an odd number.

The programs for A382097, the canonical program `A382097.P6504080317338827745` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382097 has offset 1).

The definition of A382097 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382097.P6504080317338827745

`2*A000040(n+1)²+4*A000040(n+1)+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382097

/-- `2*A000040(n+1)²+4*A000040(n+1)+1` -/
def P6504080317338827745.Spec : Prop :=
  ∀ n, P6504080317338827745.a n = A382097 (n + 1)

theorem P6504080317338827745.correct : P6504080317338827745.Spec := by
  intro n
  simp only [A382097, Nat.add_sub_cancel]

end A382097

/-! ## A382097.P17593094299931130895

`2*A110833(1+n)-1`
-/

namespace A382097.P17593094299931130895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110833 (1 + n) - 1

end

end A382097.P17593094299931130895

namespace A382097

/-- `2*A110833(1+n)-1` -/
def P17593094299931130895.Spec : Prop :=
  ∀ n, P17593094299931130895.a n = A382097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17593094299931130895.correct : P17593094299931130895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382097] [A382097.P17593094299931130895.a, A382097.P6504080317338827745.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A110833, A110833.P2318291333998140493.a]

end A382097

/-! ## A382097.P13427011202236137248

`2*A008864(n+1)²-1`
-/

namespace A382097.P13427011202236137248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008864 (n + 1) ^ 2 - 1

end

end A382097.P13427011202236137248

namespace A382097

/-- `2*A008864(n+1)²-1` -/
def P13427011202236137248.Spec : Prop :=
  ∀ n, P13427011202236137248.a n = A382097 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13427011202236137248.correct : P13427011202236137248.Spec := by
  intro n
  simp only [A382097, Nat.add_sub_cancel, A382097.P13427011202236137248.a, A382097.P6504080317338827745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382097

/-! ## A382097.P15109473615856585327

`2*A028815(n+1)²-1`
-/

namespace A382097.P15109473615856585327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028815 (n + 1) ^ 2 - 1

end

end A382097.P15109473615856585327

namespace A382097

/-- `2*A028815(n+1)²-1` -/
def P15109473615856585327.Spec : Prop :=
  ∀ n, P15109473615856585327.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P7277721619812703837

`2*(Δ[A007504(n)]+1)²-1`
-/

namespace A382097.P7277721619812703837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n + 1) ^ 2 - 1

end

end A382097.P7277721619812703837

namespace A382097

/-- `2*(Δ[A007504(n)]+1)²-1` -/
def P7277721619812703837.Spec : Prop :=
  ∀ n, P7277721619812703837.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P10617466818598791494

`2*(1+A000040(1+n))²-1`
-/

namespace A382097.P10617466818598791494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 + A000040 (1 + n)) ^ 2 - 1

end

end A382097.P10617466818598791494

namespace A382097

/-- `2*(1+A000040(1+n))²-1` -/
def P10617466818598791494.Spec : Prop :=
  ∀ n, P10617466818598791494.a n = A382097 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10617466818598791494.correct : P10617466818598791494.Spec := by
  intro n
  simp only [A382097, Nat.add_sub_cancel, A382097.P10617466818598791494.a, A382097.P6504080317338827745.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A382097

/-! ## A382097.P363382268843406388

`2*(abs(Δ[A117128(n)])+1)²-1`
-/

namespace A382097.P363382268843406388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117128 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (|f1 (n + 1) - f1 n| + 1) ^ 2 - 1

end

end A382097.P363382268843406388

namespace A382097

/-- `2*(abs(Δ[A117128(n)])+1)²-1` -/
def P363382268843406388.Spec : Prop :=
  ∀ n, P363382268843406388.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P4131030801283038327

`A153480(n)+A129070(n+1)`
-/

namespace A382097.P4131030801283038327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153480 n + A129070 (n + 1)

end

end A382097.P4131030801283038327

namespace A382097

/-- `A153480(n)+A129070(n+1)` -/
def P4131030801283038327.Spec : Prop :=
  ∀ n, P4131030801283038327.a n = A382097 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4131030801283038327.correct : P4131030801283038327.Spec := by
  intro n
  simp only [A382097, Nat.add_sub_cancel, A382097.P4131030801283038327.a, A382097.P6504080317338827745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129070, A129070.P1599856947045960151.a, A153480, A153480.P7601742437354690742.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382097

/-! ## A382097.P5171283132060328363

`A382070(n+1)+A000040(n+1)`
-/

namespace A382097.P5171283132060328363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382070 (n + 1) + A000040 (n + 1)

end

end A382097.P5171283132060328363

namespace A382097

/-- `A382070(n+1)+A000040(n+1)` -/
def P5171283132060328363.Spec : Prop :=
  ∀ n, P5171283132060328363.a n = A382097 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5171283132060328363.correct : P5171283132060328363.Spec := by
  intro n
  simp only [A382097, Nat.add_sub_cancel, A382097.P5171283132060328363.a, A382097.P6504080317338827745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A382070, A382070.P7201143770269954328.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382097

/-! ## A382097.P10692493046951199036

`A367573(n+1)+A072055(n+1)`
-/

namespace A382097.P10692493046951199036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367573 (n + 1) + A072055 (n + 1)

end

end A382097.P10692493046951199036

namespace A382097

/-- `A367573(n+1)+A072055(n+1)` -/
def P10692493046951199036.Spec : Prop :=
  ∀ n, P10692493046951199036.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P5393922323155364560

`A078612(n+1)-A048974(n+1)`
-/

namespace A382097.P5393922323155364560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078612 (n + 1) - A048974 (n + 1)

end

end A382097.P5393922323155364560

namespace A382097

/-- `A078612(n+1)-A048974(n+1)` -/
def P5393922323155364560.Spec : Prop :=
  ∀ n, P5393922323155364560.a n = A382097 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5393922323155364560.correct : P5393922323155364560.Spec := by
  intro n
  simp only [A382097, Nat.add_sub_cancel, A382097.P5393922323155364560.a, A382097.P6504080317338827745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A048974, A048974.P12620924037349992420.a, A078612, A078612.P18002423566378534717.a, A065091, A065091.P6971844946592549357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382097

/-! ## A382097.P5369139475919539130

`A000040(n+1)+A110833(n+1)+A036690(n+1)`
-/

namespace A382097.P5369139475919539130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A110833 (n + 1) + A036690 (n + 1))

end

end A382097.P5369139475919539130

namespace A382097

/-- `A000040(n+1)+A110833(n+1)+A036690(n+1)` -/
def P5369139475919539130.Spec : Prop :=
  ∀ n, P5369139475919539130.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P18396133831191460690

`A072055(n+1)+A000040(n+1)*A089241(n+1)`
-/

namespace A382097.P18396133831191460690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1) + A000040 (n + 1) * A089241 (n + 1)

end

end A382097.P18396133831191460690

namespace A382097

/-- `A072055(n+1)+A000040(n+1)*A089241(n+1)` -/
def P18396133831191460690.Spec : Prop :=
  ∀ n, P18396133831191460690.a n = A382097 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18396133831191460690.correct : P18396133831191460690.Spec := by
  intro n
  simp only [A382097, Nat.add_sub_cancel, A382097.P18396133831191460690.a, A382097.P6504080317338827745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, A089241, A089241.P14705987553220613803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382097

/-! ## A382097.P4036998980290299579

`A382070(n+1)+A098996(n+1)/A382070(n+1)`
-/

namespace A382097.P4036998980290299579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382070 (n + 1) : ℚ) + (A098996 (n + 1) : ℚ) / (A382070 (n + 1) : ℚ)

end

end A382097.P4036998980290299579

namespace A382097

/-- `A382070(n+1)+A098996(n+1)/A382070(n+1)` -/
def P4036998980290299579.Spec : Prop :=
  ∀ n, P4036998980290299579.a n = (A382097 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4036998980290299579.correct : P4036998980290299579.Spec := by
  intro n
  simp only [A382097, Nat.add_sub_cancel, A382097.P4036998980290299579.a, A382097.P6504080317338827745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A098996, A098996.P17214224582851074437.a, A382070, A382070.P7201143770269954328.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382097

/-! ## A382097.P8800258870428060512

`2*((A008578(n+2)+1)²+1)-3`
-/

namespace A382097.P8800258870428060512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((A008578 (n + 2) + 1) ^ 2 + 1) - 3

end

end A382097.P8800258870428060512

namespace A382097

/-- `2*((A008578(n+2)+1)²+1)-3` -/
def P8800258870428060512.Spec : Prop :=
  ∀ n, P8800258870428060512.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P346053690438254959

`2*record[A051698(n)+1]²-1`
-/

namespace A382097.P346053690438254959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2 - 1

end

end A382097.P346053690438254959

namespace A382097

/-- `2*record[A051698(n)+1]²-1` -/
def P346053690438254959.Spec : Prop :=
  ∀ n, P346053690438254959.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P9056489923594752278

`2*(record[A014963(n+2)]+1)²-1`
-/

namespace A382097.P9056489923594752278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1) ^ 2 - 1

end

end A382097.P9056489923594752278

namespace A382097

/-- `2*(record[A014963(n+2)]+1)²-1` -/
def P9056489923594752278.Spec : Prop :=
  ∀ n, P9056489923594752278.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P17106290839722763506

`A056220(A008864(n+1))`
-/

namespace A382097.P17106290839722763506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (A008864 (n + 1)).toNat

end

end A382097.P17106290839722763506

namespace A382097

/-- `A056220(A008864(n+1))` -/
def P17106290839722763506.Spec : Prop :=
  ∀ n, P17106290839722763506.a n = A382097 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17106290839722763506.correct : P17106290839722763506.Spec := by
  sequence_tactic Tactics.window7_closers_references [A382097] [A382097.P17106290839722763506.a, A382097.P6504080317338827745.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A056220, A056220.P5045014962229294692.a]

end A382097

/-! ## A382097.P11595191042952399688

`A047838(A089241(n+1))`
-/

namespace A382097.P11595191042952399688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047838 (A089241 (n + 1)).toNat

end

end A382097.P11595191042952399688

namespace A382097

/-- `A047838(A089241(n+1))` -/
def P11595191042952399688.Spec : Prop :=
  ∀ n, P11595191042952399688.a n = A382097 (n + 1)

end A382097

/-! ## A382097.P11605177452368722034

`A074148(A072055(n+1))`
-/

namespace A382097.P11605177452368722034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074148 (A072055 (n + 1)).toNat

end

end A382097.P11605177452368722034

namespace A382097

/-- `A074148(A072055(n+1))` -/
def P11605177452368722034.Spec : Prop :=
  ∀ n, P11605177452368722034.a n = A382097 (n + 1)

end A382097

/-!
# A382098: a(n) is the numerator of the square of the n-th Lagrange number.

The programs for A382098, there is no canonical definition to state claims against.
-/

/-! ## A382098.P2335061124621605747

`lcm(A324250(n+1)+4, A324250(n+1))`
-/

namespace A382098.P2335061124621605747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A324250 (n + 1) + 4) (A324250 (n + 1))

end

end A382098.P2335061124621605747

/-! ## A382098.P6724357366148968302

`A305312(n+1)/A297402(A002559(n+1))`
-/

namespace A382098.P6724357366148968302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305312 (n + 1) : ℚ) / (A297402 (A002559 (n + 1)).toNat : ℚ)

end

end A382098.P6724357366148968302

/-! ## A382098.P17105547558787502028

`A171621(A086326(n+1))`
-/

namespace A382098.P17105547558787502028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171621 (A086326 (n + 1)).toNat

end

end A382098.P17105547558787502028

/-!
# A382099: a(n) is the denominator of the square of the n-th Lagrange number.

The programs for A382099, there is no canonical definition to state claims against.
-/

/-! ## A382099.P7484341908686482607

`A000265(A002559(n+1))²`
-/

namespace A382099.P7484341908686482607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A002559 (n + 1)).toNat ^ 2

end

end A382099.P7484341908686482607

/-! ## A382099.P7613361840449359936

`A000265(A086326(n+1)/3)^2`
-/

namespace A382099.P7613361840449359936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (SequenceMachineLib.roundAway ((A086326 (n + 1) : ℚ) / 3)).toNat ^ 2

end

end A382099.P7613361840449359936

/-! ## A382099.P5343971382722887269

`A000265(or(2, A324250(n+1))/3)²`
-/

namespace A382099.P5343971382722887269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (SequenceMachineLib.roundAway ((Int.lor 2 (A324250 (n + 1)) : ℚ) / 3)).toNat ^ 2

end

end A382099.P5343971382722887269

/-! ## A382099.P5451205246371479958

`A000265(ceil(A324250(n+1)/3))^2`
-/

namespace A382099.P5451205246371479958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 ⌈(A324250 (n + 1) : ℚ) / 3⌉.toNat ^ 2

end

end A382099.P5451205246371479958

/-! ## A382099.P15831578295543706493

`A000265(or(2, A324250(-xor(n, -1)))/3)^2`
-/

namespace A382099.P15831578295543706493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (SequenceMachineLib.roundAway ((Int.lor 2 (A324250 (-Int.xor (n : ℤ) (-1)).toNat) : ℚ) / 3)).toNat ^ 2

end

end A382099.P15831578295543706493

