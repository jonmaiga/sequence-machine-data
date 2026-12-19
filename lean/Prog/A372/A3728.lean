import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A372800: Smallest prime p such that the multiplicative order of 16 modulo p is 2*n, or 0 if no such prime exists.

The programs for A372800, there is no canonical definition to state claims against.
-/

/-! ## A372800.P7198796969050149155

`A265759(A000032(n+1)*A040001(n))`
-/

namespace A372800.P7198796969050149155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265759 (A000032 (n + 1) * A040001 n).toNat

end

end A372800.P7198796969050149155

/-!
# A372801: Order of 16 modulo the n-th prime: least k such that prime(n) divides 16^k-1.

The programs for A372801, there is no canonical definition to state claims against.
-/

/-! ## A372801.P17685360261581985081

`A014664(n+2)/gcd(4, A014664(n+2))`
-/

namespace A372801.P17685360261581985081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014664 (n + 2) : ℚ) / (Int.gcd 4 (A014664 (n + 2)) : ℚ)

end

end A372801.P17685360261581985081

/-! ## A372801.P7508638753996939537

`A082654(n+2)/gcd(2, A082654(n+2))`
-/

namespace A372801.P7508638753996939537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082654 (n + 2) : ℚ) / (Int.gcd 2 (A082654 (n + 2)) : ℚ)

end

end A372801.P7508638753996939537

/-! ## A372801.P10587334495073148039

`A082654(n+2)-A240659(n+2)`
-/

namespace A372801.P10587334495073148039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082654 (n + 2) - A240659 (n + 2)

end

end A372801.P10587334495073148039

/-! ## A372801.P3076058054726664768

`A026741(A082654(n+2))`
-/

namespace A372801.P3076058054726664768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A082654 (n + 2)).toNat

end

end A372801.P3076058054726664768

/-! ## A372801.P5007547845126222995

`A003569(A005097(n+1))`
-/

namespace A372801.P5007547845126222995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003569 (A005097 (n + 1)).toNat

end

end A372801.P5007547845126222995

/-! ## A372801.P12425676491602555079

`A060819(A014664(n+2))`
-/

namespace A372801.P12425676491602555079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (A014664 (n + 2)).toNat

end

end A372801.P12425676491602555079

/-! ## A372801.P12281927719098046543

`A054716(p?[2*n+1])`
-/

namespace A372801.P12281927719098046543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054716 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A372801.P12281927719098046543

/-!
# A372802: Number of partitions of [n] having exactly one block of maximal size and one block of minimal size (and any number of non-extremal blocks).

The programs for A372802, there is no canonical definition to state claims against.
-/

/-! ## A372802.P16907164266160545468

`A007837(n)%A076875(n)`
-/

namespace A372802.P16907164266160545468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007837 n) (A076875 n)

end

end A372802.P16907164266160545468

/-! ## A372802.P10437441475232641085

`and(A007837(n), A056041(n))`
-/

namespace A372802.P10437441475232641085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007837 n) (A056041 n)

end

end A372802.P10437441475232641085

/-! ## A372802.P2207940062023440052

`∑{e}[A000420(n), A007837(#)]`
-/

namespace A372802.P2207940062023440052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A007837 (Nat.factorization (f1 n).natAbs p)

end

end A372802.P2207940062023440052

/-! ## A372802.P1374964165086114079

`A007837(n)-A278073(∑[n])`
-/

namespace A372802.P1374964165086114079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007837 n - A278073 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A372802.P1374964165086114079

/-!
# A372808: a(n) = sum of the digits (mod 5) of 5^n.

The programs for A372808, the canonical program `A372808.P8392929225235514161` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372808 has offset 0).

The definition of A372808 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372808.P8392929225235514161

`∑{digits}[5^n, #%5]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372808

/-- `∑{digits}[5^n, #%5]` -/
def P8392929225235514161.Spec : Prop :=
  ∀ n, (P8392929225235514161.a n : ℤ) = A372808 n

theorem P8392929225235514161.correct : P8392929225235514161.Spec := by
  intro n
  simp only [A372808]

end A372808

/-! ## A372808.P17429817609645087932

`∑{digits}[5^n, A010874(#)]`
-/

namespace A372808.P17429817609645087932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A010874 x).sum

end

end A372808.P17429817609645087932

namespace A372808

/-- `∑{digits}[5^n, A010874(#)]` -/
def P17429817609645087932.Spec : Prop :=
  ∀ n, P17429817609645087932.a n = A372808 n

end A372808

/-! ## A372808.P7215657357016122888

`∑{digits}[A020729(n), floor(#/2)]`
-/

namespace A372808.P7215657357016122888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => ⌊(x : ℚ) / 2⌋).sum

end

end A372808.P7215657357016122888

namespace A372808

/-- `∑{digits}[A020729(n), floor(#/2)]` -/
def P7215657357016122888.Spec : Prop :=
  ∀ n, P7215657357016122888.a n = A372808 n

end A372808

/-!
# A372810: a(n) is the smallest number whose Collatz trajectory contains n, if trajectories do not terminate at 1 but continue to cycle through 1, 4, 2, 1, 4, 2, 1, ... .

The programs for A372810, there is no canonical definition to state claims against.
-/

/-! ## A372810.P9313701934694149360

`gcd(A070167(n+1), A182688(n+1))`
-/

namespace A372810.P9313701934694149360
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A070167 (n + 1)) (A182688 (n + 1))

end

end A372810.P9313701934694149360

/-! ## A372810.P3617428210240963830

`gcd(A010815(A017994(n)), A070167(n+1))`
-/

namespace A372810.P3617428210240963830
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010815 (A017994 n).toNat) (A070167 (n + 1))

end

end A372810.P3617428210240963830

/-! ## A372810.P11624674173570590884

`A070167(n+1)-A124762(A256229(2*n+1))`
-/

namespace A372810.P11624674173570590884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070167 (n + 1) - A124762 (A256229 (2 * n + 1)).toNat

end

end A372810.P11624674173570590884

/-!
# A372811: Expansion of e.g.f. C(x) satisfying C(x) = cosh( x*cosh(2*x*C(x)) ), where a(n) is the coefficient of x^(2*n)/(2*n)! in C(x) for n >= 0.

The programs for A372811, there is no canonical definition to state claims against.
-/

/-! ## A372811.P179930225022164250

`∑{#}[n, A370430(C(n+1, 2)+#)*2^(2*#)]`
-/

namespace A372811.P179930225022164250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370430 (Nat.choose (n + 1) 2 + k) * (2 ^ (2 * k) : ℤ)

end

end A372811.P179930225022164250

/-!
# A372812: Expansion of e.g.f. S(x) satisfying S(x) = sinh( x*cosh( 2*x*sqrt(1 + S(x)^2) ) ), where a(n) is the coefficient of x^(2*n+1)/(2*n+1)! in S(x) for n >= 0.

The programs for A372812, there is no canonical definition to state claims against.
-/

/-! ## A372812.P4642587706420560399

`∑{#}[n, A370431(C(n+1, 2)+#)*2^(2*#)]`
-/

namespace A372812.P4642587706420560399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370431 (Nat.choose (n + 1) 2 + k) * (2 ^ (2 * k) : ℤ)

end

end A372812.P4642587706420560399

/-!
# A372813: Expansion of e.g.f. D(x) satisfying D(x) = cosh( 2*x*cosh(x*D(x)) ), where a(n) is the coefficient of x^(2*n)/(2*n)! in D(x) for n >= 0.

The programs for A372813, there is no canonical definition to state claims against.
-/

/-! ## A372813.P14422641868906285945

`∑{#}[n, A370432(C(n+1, 2)+#)*2^(2*#)]`
-/

namespace A372813.P14422641868906285945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370432 (Nat.choose (n + 1) 2 + k) * (2 ^ (2 * k) : ℤ)

end

end A372813.P14422641868906285945

/-!
# A372814: Expansion of e.g.f. T(x) satisfying T(x) = (1/2) * sinh( 2*x*cosh( x*sqrt(1 + 4*T(x)^2) ) ), where a(n) is the coefficient of x^(2*n+1)/(2*n+1)! in T(x) for n >= 0.

The programs for A372814, there is no canonical definition to state claims against.
-/

/-! ## A372814.P2149484222565233915

`∑{#}[n, A370433(C(n+1, 2)+#)*2^(2*#)]`
-/

namespace A372814.P2149484222565233915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370433 (Nat.choose (n + 1) 2 + k) * (2 ^ (2 * k) : ℤ)

end

end A372814.P2149484222565233915

/-!
# A372815: The square of n minus (the largest divisor d of n with 2 <= d <= m-1, or 0 if there is no such divisor).

The programs for A372815, there is no canonical definition to state claims against.
-/

/-! ## A372815.P1125105521540395117

`A364391(n+1)+∑[2*n]`
-/

namespace A372815.P1125105521540395117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364391 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A372815.P1125105521540395117

/-! ## A372815.P2914865540362380706

`(n+1)²-A086971(A080926(n)+1)`
-/

namespace A372815.P2914865540362380706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A086971 (A080926 n + 1).toNat

end

end A372815.P2914865540362380706

/-!
# A372818: Table read by antidiagonals: T(m,n) = number of 2-metered (m,n)-parking functions.

The programs for A372818, there is no canonical definition to state claims against.
-/

/-! ## A372818.P15541551757512613390

`A372819(A219209(n+1))`
-/

namespace A372818.P15541551757512613390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372819 (A219209 (n + 1)).toNat

end

end A372818.P15541551757512613390

/-! ## A372818.P17941193691638404720

`A372820(n+1)%A128344(n+1)`
-/

namespace A372818.P17941193691638404720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372820 (n + 1)) (A128344 (n + 1))

end

end A372818.P17941193691638404720

/-! ## A372818.P1081657929624496364

`A372819(n+1)%A163797(n+1)`
-/

namespace A372818.P1081657929624496364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372819 (n + 1)) (A163797 (n + 1))

end

end A372818.P1081657929624496364

/-! ## A372818.P8205965476001991918

`A295658(C(n, floor(n/2)))*A372820(n+1)`
-/

namespace A372818.P8205965476001991918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295658 (Nat.choose n ⌊(n : ℚ) / 2⌋.toNat) * A372820 (n + 1)

end

end A372818.P8205965476001991918

/-!
# A372819: Table read by antidiagonals: T(m,n) = number of 3-metered (m,n)-parking functions.

The programs for A372819, there is no canonical definition to state claims against.
-/

/-! ## A372819.P7577686146749540915

`and(A086839(n+1), A372820(n+1))`
-/

namespace A372819.P7577686146749540915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A086839 (n + 1)) (A372820 (n + 1))

end

end A372819.P7577686146749540915

/-! ## A372819.P16885842196664036360

`and(A140330(n+1), A372820(n+1))`
-/

namespace A372819.P16885842196664036360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A140330 (n + 1)) (A372820 (n + 1))

end

end A372819.P16885842196664036360

/-! ## A372819.P15569598288587339680

`A372820(n+1)%A270929(comp[∑[n]])`
-/

namespace A372819.P15569598288587339680
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372820 (n + 1)) (A270929 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n))

end

end A372819.P15569598288587339680

/-! ## A372819.P3137625818370971345

`A372820(n+1)+A102683(A058710(n))`
-/

namespace A372819.P3137625818370971345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372820 (n + 1) + A102683 (A058710 n).toNat

end

end A372819.P3137625818370971345

/-! ## A372819.P14499593595422039108

`A372820(n+1)+A185013(A000330(n))`
-/

namespace A372819.P14499593595422039108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372820 (n + 1) + A185013 (A000330 n).toNat

end

end A372819.P14499593595422039108

/-!
# A372820: Table read by antidiagonals: T(m,n) = number of 4-metered (m,n)-parking functions.

The programs for A372820, there is no canonical definition to state claims against.
-/

/-! ## A372820.P15531961764281762197

`C(A372819(n+1), A224814(A364830(2*n+1)))`
-/

namespace A372820.P15531961764281762197
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A372819 (n + 1)).toNat (A224814 (A364830 (2 * n + 1)).toNat).toNat

end

end A372820.P15531961764281762197

/-!
# A372822: a(n) = floor(n*tanh(Pi/2)).

The programs for A372822, the canonical program `A372822.P6657335928837300334` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372822 has offset 0).

The definition of A372822 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*tanh(π/2))` (program `A372822.P6657335928837300334`, by `A372822.P6657335928837300334.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372822.P6657335928837300334

`floor(n*tanh(π/2))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372822

/-- `floor(n*tanh(π/2))` -/
def P6657335928837300334.Spec : Prop :=
  ∀ n, P6657335928837300334.a n = A372822 n

theorem P6657335928837300334.correct : P6657335928837300334.Spec := by
  intro n
  simp only [A372822]

end A372822

/-! ## A372822.P2613296830072442079

`∑[A047751(A047751(n+4)+1)]-1`
-/

namespace A372822.P2613296830072442079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047751 (A047751 (n + 4) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A372822.P2613296830072442079

namespace A372822

/-- `∑[A047751(A047751(n+4)+1)]-1` -/
def P2613296830072442079.Spec : Prop :=
  ∀ n, P2613296830072442079.a n = A372822 n

end A372822

/-! ## A372822.P15738253348237175026

`∑[A168185(A182986(n+1)*(n-1))]`
-/

namespace A372822.P15738253348237175026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168185 (A182986 (n + 1) * ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372822.P15738253348237175026

namespace A372822

/-- `∑[A168185(A182986(n+1)*(n-1))]` -/
def P15738253348237175026.Spec : Prop :=
  ∀ n, P15738253348237175026.a n = A372822 n

end A372822

/-! ## A372822.P12680874719198620276

`n+1-round(A089870(n+17)/12)`
-/

namespace A372822.P12680874719198620276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - SequenceMachineLib.roundAway ((A089870 (n + 17) : ℚ) / 12)

end

end A372822.P12680874719198620276

namespace A372822

/-- `n+1-round(A089870(n+17)/12)` -/
def P12680874719198620276.Spec : Prop :=
  ∀ n, P12680874719198620276.a n = A372822 n

end A372822

/-!
# A372823: Sequence formed as follows: for each k >= 0, insert between 3^k and 3^(k+1) the least power of 2 that is in the interval [3^k, 3^(k+1)], and then arrange the resulting numbers in nondecreasing order.

The programs for A372823, there is no canonical definition to state claims against.
-/

/-! ## A372823.P3752972243762373533

`A040382(2^n)^A372825(n)`
-/

namespace A372823.P3752972243762373533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A040382 (2 ^ n) : ℚ) ^ (A372825 n : ℤ)

end

end A372823.P3752972243762373533

/-! ## A372823.P3240979078418975884

`A309639(round(A163912(n)/2))`
-/

namespace A372823.P3240979078418975884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309639 (SequenceMachineLib.roundAway ((A163912 n : ℚ) / 2)).toNat

end

end A372823.P3240979078418975884

/-! ## A372823.P10955969363454488343

`A109814(∏[A338687(∑{d}[n+1, #])])`
-/

namespace A372823.P10955969363454488343
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338687 (∑ d ∈ Nat.divisors (f2 n), d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109814 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A372823.P10955969363454488343

/-!
# A372824: Sequence formed as follows: for each k >= 0, insert between 3^k and 3^(k+1) the greatest power of 2 that is in the interval [3^k, 3^(k+1)], and then arrange the resulting numbers in nondecreasing order.

The programs for A372824, there is no canonical definition to state claims against.
-/

/-! ## A372824.P11468478990763426201

`∪[A000244(n), A098232(n)]`
-/

namespace A372824.P11468478990763426201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098232 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372824.P11468478990763426201

/-! ## A372824.P14903510508016966056

`∪[A376478(n+1), A098232(n)]`
-/

namespace A372824.P14903510508016966056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376478 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098232 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372824.P14903510508016966056

/-! ## A372824.P10368274751923809304

`∪[A000244(n), A000079(A056576(n))]`
-/

namespace A372824.P10368274751923809304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A056576 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372824.P10368274751923809304

/-! ## A372824.P10380428405373345650

`A092067(A092067(n+1))^A372826(n)`
-/

namespace A372824.P10380428405373345650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092067 (A092067 (n + 1)).toNat : ℚ) ^ (A372826 n : ℤ)

end

end A372824.P10380428405373345650

/-! ## A372824.P8459730940517017472

`∪[A000244(n), A000079(A020914(n)-1)]`
-/

namespace A372824.P8459730940517017472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A020914 n - 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372824.P8459730940517017472

/-!
# A372825: Exponents of 3 and 2 in sequence A372823.

The programs for A372825, there is no canonical definition to state claims against.
-/

/-! ## A372825.P4271496603512527497

`ceil(log2((n%2+2)^floor(n/2)))`
-/

namespace A372825.P4271496603512527497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (((n % 2 + 2 : ℕ) : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) : ℝ)⌉

end

end A372825.P4271496603512527497

/-! ## A372825.P6370684016748102703

`ceil(log2(A098293(n)))`
-/

namespace A372825.P6370684016748102703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A098293 n : ℝ)⌉

end

end A372825.P6370684016748102703

/-! ## A372825.P4704968313650693424

`A064680(n)%A336109(n+1)`
-/

namespace A372825.P4704968313650693424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064680 n) (A336109 (n + 1))

end

end A372825.P4704968313650693424

/-! ## A372825.P3745119599263331956

`∑{e}[A372823(n), #]`
-/

namespace A372825.P3745119599263331956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372823 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A372825.P3745119599263331956

/-! ## A372825.P15271239008192117745

`A001222(A372823(n))`
-/

namespace A372825.P15271239008192117745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A372823 n).toNat

end

end A372825.P15271239008192117745

/-!
# A372826: Exponents of 3 and 2 in sequence A372824.

The programs for A372826, there is no canonical definition to state claims against.
-/

/-! ## A372826.P15592832824586000486

`floor(log2(A258439(n+1)))`
-/

namespace A372826.P15592832824586000486
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A258439 (n + 1)).toNat

end

end A372826.P15592832824586000486

/-! ## A372826.P12890568064690069143

`ceil(log2(A098293(2+n)))-1`
-/

namespace A372826.P12890568064690069143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A098293 (2 + n) : ℝ)⌉ - 1

end

end A372826.P12890568064690069143

/-! ## A372826.P10647450164047807555

`A271478(n)%A188040(n+1)`
-/

namespace A372826.P10647450164047807555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A271478 n) (A188040 (n + 1))

end

end A372826.P10647450164047807555

/-! ## A372826.P5878222060532647117

`A006370(n)%(A286904(n+1)-1)`
-/

namespace A372826.P5878222060532647117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006370 n) (A286904 (n + 1) - 1)

end

end A372826.P5878222060532647117

/-! ## A372826.P14301488402884763387

`A372825(n+2)-1`
-/

namespace A372826.P14301488402884763387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372825 (n + 2) - 1

end

end A372826.P14301488402884763387

/-! ## A372826.P14681695504041998519

`A004526(A372825(n+2)+A372825(n))`
-/

namespace A372826.P14681695504041998519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A372825 (n + 2) + A372825 n).toNat

end

end A372826.P14681695504041998519

/-!
# A372829: a(n) = n! * Sum_{k=0..floor(n/2)} k! / (2*k)!.

The programs for A372829, the canonical program `A372829.P1445094125206184503` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372829 has offset 0).

The definition of A372829 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372829.P1445094125206184503

`n!*∑{#}[floor(n/2), #!/(2*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372829

/-- `n!*∑{#}[floor(n/2), #!/(2*#)!]` -/
def P1445094125206184503.Spec : Prop :=
  ∀ n, P1445094125206184503.a n = (A372829 n : ℚ)

end A372829

/-! ## A372829.P114759772622798099

`A074840(A010051(n+3)+A000522(n))`
-/

namespace A372829.P114759772622798099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074840 (A010051 (n + 3) + A000522 n).toNat

end

end A372829.P114759772622798099

namespace A372829

/-- `A074840(A010051(n+3)+A000522(n))` -/
def P114759772622798099.Spec : Prop :=
  ∀ n, P114759772622798099.a n = A372829 n

end A372829

/-!
# A372832: a(n) is the numerator of Sum_{d|n, d <= sqrt(n)} 1/d.

The programs for A372832, there is no canonical definition to state claims against.
-/

/-! ## A372832.P3860197480185752464

`A325122(A076469(n+1))+A066839(n+1)`
-/

namespace A372832.P3860197480185752464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325122 (A076469 (n + 1)).toNat + A066839 (n + 1)

end

end A372832.P3860197480185752464

/-! ## A372832.P17120227049728285417

`∑{e}[A135079(A072499(n+1)), #]`
-/

namespace A372832.P17120227049728285417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135079 (A072499 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A372832.P17120227049728285417

/-! ## A372832.P5479722719107215193

`A316848(A066839(n+1)!+1)`
-/

namespace A372832.P5479722719107215193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316848 (Nat.factorial (A066839 (n + 1)).toNat + 1)

end

end A372832.P5479722719107215193

/-! ## A372832.P12650336815229867869

`∑{#}[A333753(n+1), A001511(A390237(#))]`
-/

namespace A372832.P12650336815229867869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A001511 (A390237 k).toNat

end

end A372832.P12650336815229867869

/-! ## A372832.P14935282103991729707

`A343958(A281703(n+2))+A066839(n+1)`
-/

namespace A372832.P14935282103991729707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343958 (A281703 (n + 2)).toNat + A066839 (n + 1)

end

end A372832.P14935282103991729707

/-!
# A372833: a(n) is the denominator of Sum_{d|n, d <= sqrt(n)} 1/d.

The programs for A372833, there is no canonical definition to state claims against.
-/

/-! ## A372833.P11940872274858799879

`A072504(n+1)%A125163(A099567(n))`
-/

namespace A372833.P11940872274858799879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072504 (n + 1)) (A125163 (A099567 n).toNat)

end

end A372833.P11940872274858799879

/-!
# A372834: a(n) is the numerator of Sum_{d|n, d < sqrt(n)} 1/d.

The programs for A372834, there is no canonical definition to state claims against.
-/

/-! ## A372834.P7168788976409172829

`A093040(A070039(n+1))%A326488(n+1)`
-/

namespace A372834.P7168788976409172829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A093040 (A070039 (n + 1)).toNat) (A326488 (n + 1))

end

end A372834.P7168788976409172829

/-!
# A372835: a(n) is the denominator of Sum_{d|n, d < sqrt(n)} 1/d.

The programs for A372835, there is no canonical definition to state claims against.
-/

/-! ## A372835.P7466857457646294382

`gcd(A072504(n+1), A100540(A060775(n+1)))`
-/

namespace A372835.P7466857457646294382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072504 (n + 1)) (A100540 (A060775 (n + 1)).toNat)

end

end A372835.P7466857457646294382

/-! ## A372835.P15556637271502772041

`A007948(A363520(n+1)%A274234(n+5))`
-/

namespace A372835.P15556637271502772041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007948 (Int.tmod (A363520 (n + 1)) (A274234 (n + 5))).toNat

end

end A372835.P15556637271502772041

/-! ## A372835.P4990109173240036490

`gcd(A278640(n), A363520(n+1))`
-/

namespace A372835.P4990109173240036490
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A278640 n) (A363520 (n + 1))

end

end A372835.P4990109173240036490

/-! ## A372835.P2145052484942462179

`A353897(A363520(n+1)%A293289(n+2))`
-/

namespace A372835.P2145052484942462179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353897 (Int.tmod (A363520 (n + 1)) (A293289 (n + 2))).toNat

end

end A372835.P2145052484942462179

/-! ## A372835.P18259731234131337947

`A000188(gcd(A003418(n), A007955(n+1)))`
-/

namespace A372835.P18259731234131337947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (Int.gcd (A003418 n) (A007955 (n + 1)))

end

end A372835.P18259731234131337947

/-!
# A372836: a(n) is the numerator of Sum_{d|n, 1 < d < n} 1/d.

The programs for A372836, the canonical program `A372836.P10211508365847595487` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372836 has offset 1).

The definition of A372836 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372836.P10211508365847595487

`A048050(n+1)/gcd(A039653(n+1), n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372836

/-- `A048050(n+1)/gcd(A039653(n+1), n+1)` -/
def P10211508365847595487.Spec : Prop :=
  ∀ n, P10211508365847595487.a n = (A372836 (n + 1) : ℚ)

end A372836

/-! ## A372836.P1824404420388122914

`A116416(A328337(n+1))`
-/

namespace A372836.P1824404420388122914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116416 (A328337 (n + 1)).toNat

end

end A372836.P1824404420388122914

namespace A372836

/-- `A116416(A328337(n+1))` -/
def P1824404420388122914.Spec : Prop :=
  ∀ n, P1824404420388122914.a n = A372836 (n + 1)

end A372836

/-! ## A372836.P17792427537662787007

`A214949(A106708(n+1))`
-/

namespace A372836.P17792427537662787007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214949 (A106708 (n + 1)).toNat

end

end A372836.P17792427537662787007

namespace A372836

/-- `A214949(A106708(n+1))` -/
def P17792427537662787007.Spec : Prop :=
  ∀ n, P17792427537662787007.a n = A372836 (n + 1)

end A372836

/-! ## A372836.P9188300887154722738

`A037143(A007661(n))%A205959(n+1)`
-/

namespace A372836.P9188300887154722738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037143 (A007661 n).toNat) (A205959 (n + 1))

end

end A372836.P9188300887154722738

namespace A372836

/-- `A037143(A007661(n))%A205959(n+1)` -/
def P9188300887154722738.Spec : Prop :=
  ∀ n, P9188300887154722738.a n = A372836 (n + 1)

end A372836

/-! ## A372836.P5633818167963931865

`A325130(A171251(n+1))%A048671(n+1)`
-/

namespace A372836.P5633818167963931865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325130 (A171251 (n + 1)).toNat) (A048671 (n + 1))

end

end A372836.P5633818167963931865

namespace A372836

/-- `A325130(A171251(n+1))%A048671(n+1)` -/
def P5633818167963931865.Spec : Prop :=
  ∀ n, P5633818167963931865.a n = A372836 (n + 1)

end A372836

/-!
# A372840: a(n) = 5-adic valuation of A008336(5*n).

The programs for A372840, there is no canonical definition to state claims against.
-/

/-! ## A372840.P14839695269399668016

`A196564(2*n)+A060953(∑[A022144(n)])`
-/

namespace A372840.P14839695269399668016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022144 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 (2 * n) + A060953 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A372840.P14839695269399668016

/-! ## A372840.P10292088252161394212

`and(A123201(n+1), A236000(A262544(n+1)))`
-/

namespace A372840.P10292088252161394212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A123201 (n + 1)) (A236000 (A262544 (n + 1)).toNat)

end

end A372840.P10292088252161394212

/-! ## A372840.P17503676332364056889

`A040081(A321471(n+1)+A129204(n))`
-/

namespace A372840.P17503676332364056889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040081 (A321471 (n + 1) + A129204 n).toNat

end

end A372840.P17503676332364056889

/-! ## A372840.P8755363398770853485

`A072170(A198514(n+1))-A227551(n)`
-/

namespace A372840.P8755363398770853485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072170 (A198514 (n + 1)).toNat - A227551 n

end

end A372840.P8755363398770853485

/-! ## A372840.P3377577742450062574

`A037911(A152773(3*n)+A022958(n))`
-/

namespace A372840.P3377577742450062574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037911 (A152773 (3 * n) + A022958 n).toNat

end

end A372840.P3377577742450062574

/-!
# A372841: 4-full numbers that are not prime powers.

The programs for A372841, there is no canonical definition to state claims against.
-/

/-! ## A372841.P11511147973337987890

`∩[A036967(1+n), A372695(n+1)]`
-/

namespace A372841.P11511147973337987890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372841.P11511147973337987890

/-! ## A372841.P14049803389745879317

`∩[A036967(n+1), A376936(n+1)]`
-/

namespace A372841.P14049803389745879317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372841.P14049803389745879317

/-! ## A372841.P6226255008916039222

`∩[A036967(n+1), A372404(n+1)]`
-/

namespace A372841.P6226255008916039222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372841.P6226255008916039222

/-! ## A372841.P8267952403633849572

`∩[A036967(n+1), A286708(n+1)]`
-/

namespace A372841.P8267952403633849572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372841.P8267952403633849572

/-! ## A372841.P9718268314346261944

`∩[A036967(n+1), A391968(n+1)]`
-/

namespace A372841.P9718268314346261944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391968 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372841.P9718268314346261944

/-!
# A372842: a(n) is the number of parking functions of order n for which the second spot is lucky.

The programs for A372842, the canonical program `A372842.P2397356972932678415` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372842 has offset 2).

The definition of A372842 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372842.P2397356972932678415

`3/4*(n+3)^(n+1)-1/4*(n+1)^(n+1)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372842

/-- `3/4*(n+3)^(n+1)-1/4*(n+1)^(n+1)` -/
def P2397356972932678415.Spec : Prop :=
  ∀ n, P2397356972932678415.a n = (A372842 (n + 2) : ℚ)

end A372842

/-! ## A372842.P9097639226237482671

`A374756(∑[n+1]+2)`
-/

namespace A372842.P9097639226237482671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374756 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A372842.P9097639226237482671

namespace A372842

/-- `A374756(∑[n+1]+2)` -/
def P9097639226237482671.Spec : Prop :=
  ∀ n, P9097639226237482671.a n = A372842 (n + 2)

end A372842

/-!
# A372843: a(n) is the number of parking functions of order n for which the third spot is lucky.

The programs for A372843, the canonical program `A372843.P13691355703014907915` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372843 has offset 3).

The definition of A372843 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372843.P13691355703014907915

`2/3*(n+4)^(n+2)-1/3*(2*(n+3)-1)*(n+1)^(n+1)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372843

/-- `2/3*(n+4)^(n+2)-1/3*(2*(n+3)-1)*(n+1)^(n+1)` -/
def P13691355703014907915.Spec : Prop :=
  ∀ n, P13691355703014907915.a n = (A372843 (n + 3) : ℚ)

end A372843

/-! ## A372843.P12622654151271282939

`A374756(A167614(n+1))`
-/

namespace A372843.P12622654151271282939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374756 (A167614 (n + 1)).toNat

end

end A372843.P12622654151271282939

namespace A372843

/-- `A374756(A167614(n+1))` -/
def P12622654151271282939.Spec : Prop :=
  ∀ n, P12622654151271282939.a n = A372843 (n + 3)

end A372843

/-!
# A372844: a(n) is the number of parking functions of order n for which the fourth spot is lucky.

The programs for A372844, there is no canonical definition to state claims against.
-/

/-! ## A372844.P16061272748905581121

`A374756(A020752(n+1))`
-/

namespace A372844.P16061272748905581121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374756 (A020752 (n + 1)).toNat

end

end A372844.P16061272748905581121

/-!
# A372850: Numbers whose distinct prime indices are the binary indices of some prime number.

The programs for A372850, there is no canonical definition to state claims against.
-/

/-! ## A372850.P7968892475749287563

`eq[1, A277322(A066638(n+1))]+1`
-/

namespace A372850.P7968892475749287563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277322 (A066638 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A372850.P7968892475749287563

/-! ## A372850.P543106167120893405

`A206284(A136002(n+1)%A334333(n+1))`
-/

namespace A372850.P543106167120893405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206284 (Int.tmod (A136002 (n + 1)) (A334333 (n + 1))).toNat

end

end A372850.P543106167120893405

/-!
# A372851: Squarefree numbers whose prime indices are the binary indices of some prime number.

The programs for A372851, there is no canonical definition to state claims against.
-/

/-! ## A372851.P4845505639814353397

`record[A007913(A277319(1+n))]`
-/

namespace A372851.P4845505639814353397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A277319 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372851.P4845505639814353397

/-! ## A372851.P2305973751799171938

`record[A097248(A277319(n+1))]`
-/

namespace A372851.P2305973751799171938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097248 (A277319 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372851.P2305973751799171938

/-! ## A372851.P8977043814060021954

`filter[A277319(n+1), A003557(#)]`
-/

namespace A372851.P8977043814060021954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003557 (f1 j).toNat = 1) n)

end

end A372851.P8977043814060021954

/-! ## A372851.P6798435920736974212

`filter[A277319(1+n), A008966(#)]`
-/

namespace A372851.P6798435920736974212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277319 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A372851.P6798435920736974212

/-! ## A372851.P5227866411926113317

`filter[A277319(n+1), A035316(#)]`
-/

namespace A372851.P5227866411926113317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035316 (f1 j).toNat = 1) n)

end

end A372851.P5227866411926113317

/-! ## A372851.P7495811991796483337

`filter[A277319(n+1), A347437(#)]`
-/

namespace A372851.P7495811991796483337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347437 (f1 j).toNat = 1) n)

end

end A372851.P7495811991796483337

/-! ## A372851.P8928760736723261573

`∩[A005117(n+1), A277319(n+1)]`
-/

namespace A372851.P8928760736723261573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372851.P8928760736723261573

/-! ## A372851.P6315964574624603551

`∩[A034044(n+1), A277319(n+1)]`
-/

namespace A372851.P6315964574624603551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034044 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372851.P6315964574624603551

/-! ## A372851.P15191228070392298427

`∩[A087249(n+1), A277319(n+1)]`
-/

namespace A372851.P15191228070392298427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372851.P15191228070392298427

/-! ## A372851.P12860625411747001172

`∩[A107998(n+1), A277319(n+1)]`
-/

namespace A372851.P12860625411747001172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372851.P12860625411747001172

/-!
# A372852: a(n) is the total number of runs of ascents over all flattened Catalan words of length n.

The programs for A372852, the canonical program `A372852.P15104788530967950264` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372852 has offset 1).

The definition of A372852 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372852.P7705018397727502091

`(3^n+1)*(n+2)/4`
-/

namespace A372852.P7705018397727502091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ n + 1) * (n + 2) : ℚ) / 4

end

end A372852.P7705018397727502091

namespace A372852

/-- `(3^n+1)*(n+2)/4` -/
def P7705018397727502091.Spec : Prop :=
  ∀ n, P7705018397727502091.a n = (A372852 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7705018397727502091.correct : P7705018397727502091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372852] [A372852.P7705018397727502091.a, A372852.P15104788530967950264.a] [A082133, A082133.P6488610623601259447.a, A372872, A372872.P5209676324782287963.a]

end A372852

/-! ## A372852.P1349986825193953053

`(1+n/2)*A007051(n)`
-/

namespace A372852.P1349986825193953053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (n : ℚ) / 2) * (A007051 n : ℚ)

end

end A372852.P1349986825193953053

namespace A372852

/-- `(1+n/2)*A007051(n)` -/
def P1349986825193953053.Spec : Prop :=
  ∀ n, P1349986825193953053.a n = (A372852 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1349986825193953053.correct : P1349986825193953053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372852] [A372852.P1349986825193953053.a, A372852.P15104788530967950264.a] [A007051, A007051.P7538091996316338365.a, A082133, A082133.P6488610623601259447.a, A372872, A372872.P5209676324782287963.a]

end A372852

/-! ## A372852.P9901633717908272790

`(n+2)/4*A034472(n)`
-/

namespace A372852.P9901633717908272790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 4 * (A034472 n : ℚ)

end

end A372852.P9901633717908272790

namespace A372852

/-- `(n+2)/4*A034472(n)` -/
def P9901633717908272790.Spec : Prop :=
  ∀ n, P9901633717908272790.a n = (A372852 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9901633717908272790.correct : P9901633717908272790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372852] [A372852.P9901633717908272790.a, A372852.P15104788530967950264.a] [A034472, A034472.P6935477064191477456.a, A082133, A082133.P6488610623601259447.a, A372872, A372872.P5209676324782287963.a]

end A372852

/-! ## A372852.P3935143287591564203

`∑{#}[n, C(n, #)*A098156(#)]`
-/

namespace A372852.P3935143287591564203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A098156 k

end

end A372852.P3935143287591564203

namespace A372852

/-- `∑{#}[n, C(n, #)*A098156(#)]` -/
def P3935143287591564203.Spec : Prop :=
  ∀ n, P3935143287591564203.a n = A372852 (n + 1)

end A372852

/-! ## A372852.P17723675246723637156

`(n+2)*(A000244(n)+1)/4`
-/

namespace A372852.P17723675246723637156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * ((A000244 n + 1 : ℚ) / 4)

end

end A372852.P17723675246723637156

namespace A372852

/-- `(n+2)*(A000244(n)+1)/4` -/
def P17723675246723637156.Spec : Prop :=
  ∀ n, P17723675246723637156.a n = (A372852 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17723675246723637156.correct : P17723675246723637156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372852] [A372852.P17723675246723637156.a, A372852.P15104788530967950264.a] [A000244, A000244.P17162167222172810417.a, A082133, A082133.P6488610623601259447.a, A372872, A372872.P5209676324782287963.a]

end A372852

/-! ## A372852.P15104788530967950264

`A372872(n+1)+A082133(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372852

/-- `A372872(n+1)+A082133(n)` -/
def P15104788530967950264.Spec : Prop :=
  ∀ n, P15104788530967950264.a n = A372852 (n + 1)

theorem P15104788530967950264.correct : P15104788530967950264.Spec := by
  intro n
  simp only [A372852, Nat.add_sub_cancel]

end A372852

/-! ## A372852.P3449985714121996358

`A372874(1+n)-A082133(n)`
-/

namespace A372852.P3449985714121996358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372874 (1 + n) - A082133 n

end

end A372852.P3449985714121996358

namespace A372852

/-- `A372874(1+n)-A082133(n)` -/
def P3449985714121996358.Spec : Prop :=
  ∀ n, P3449985714121996358.a n = A372852 (n + 1)

end A372852

/-! ## A372852.P14230084187705169304

`A145051(n+1)*A167205(n)`
-/

namespace A372852.P14230084187705169304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145051 (n + 1) * A167205 n

end

end A372852.P14230084187705169304

namespace A372852

/-- `A145051(n+1)*A167205(n)` -/
def P14230084187705169304.Spec : Prop :=
  ∀ n, P14230084187705169304.a n = A372852 (n + 1)

end A372852

/-! ## A372852.P2985227041415458087

`A212337(n)-A392084(n)`
-/

namespace A372852.P2985227041415458087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212337 n - A392084 n

end

end A372852.P2985227041415458087

namespace A372852

/-- `A212337(n)-A392084(n)` -/
def P2985227041415458087.Spec : Prop :=
  ∀ n, P2985227041415458087.a n = A372852 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2985227041415458087.correct : P2985227041415458087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372852] [A372852.P2985227041415458087.a, A372852.P15104788530967950264.a] [A082133, A082133.P6488610623601259447.a, A212337, A212337.P1622785282317948217.a, A372872, A372872.P5209676324782287963.a, A392084, A392084.P2703423043962625915.a]

end A372852

/-! ## A372852.P2898851876747220264

`A288834(n+1)-A261064(n+1)`
-/

namespace A372852.P2898851876747220264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288834 (n + 1) - A261064 (n + 1)

end

end A372852.P2898851876747220264

namespace A372852

/-- `A288834(n+1)-A261064(n+1)` -/
def P2898851876747220264.Spec : Prop :=
  ∀ n, P2898851876747220264.a n = A372852 (n + 1)

end A372852

/-!
# A372853: Numbers of uniquely embeddable planar connected graphs on n vertices.

The programs for A372853, there is no canonical definition to state claims against.
-/

/-! ## A372853.P5743433836572935292

`A217556(∑[(1-n)²])`
-/

namespace A372853.P5743433836572935292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217556 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A372853.P5743433836572935292

/-! ## A372853.P6049377884372444284

`A030454(A149347(n))`
-/

namespace A372853.P6049377884372444284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030454 (A149347 n).toNat

end

end A372853.P6049377884372444284

/-! ## A372853.P2232145161290786660

`A100196(A088311(n))+A018783(n)`
-/

namespace A372853.P2232145161290786660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A088311 n).toNat + A018783 n

end

end A372853.P2232145161290786660

/-!
# A372854: Maximum numbers of planar embeddings for connected planar graphs on n vertices.

The programs for A372854, there is no canonical definition to state claims against.
-/

/-! ## A372854.P4082215475894249546

`gcd(A000602(n)!, A018350(2*(n+2)))`
-/

namespace A372854.P4082215475894249546
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.factorial (A000602 n).toNat : ℤ) (A018350 (2 * (n + 2)))

end

end A372854.P4082215475894249546

/-! ## A372854.P14605996986203646072

`A118851(A038168(n+1)-A241914(n+1))`
-/

namespace A372854.P14605996986203646072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118851 (A038168 (n + 1) - A241914 (n + 1)).toNat

end

end A372854.P14605996986203646072

/-!
# A372855: Number of ways two dihexes can be placed on an n-th regular hexagonal board.

The programs for A372855, the canonical program `A372855.P13030181889914671667` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372855 has offset 1).

The definition of A372855 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372855.P13030181889914671667

`ogf((33x+537x^2+450x^3-51x^4+3x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372855

/-- `ogf((33x+537x^2+450x^3-51x^4+3x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P13030181889914671667.Spec : Prop :=
  ∀ n, P13030181889914671667.a n = A372855 (n + 1)

theorem P13030181889914671667.correct : P13030181889914671667.Spec := by
  intro n
  simp only [A372855, Nat.add_sub_cancel]

end A372855

/-!
# A372858: Decimal expansion of (1 + log(2))/2.

The programs for A372858, there is no canonical definition to state claims against.
-/

/-! ## A372858.P18254951085728647201

`9-A382854(n)`
-/

namespace A372858.P18254951085728647201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A382854 n

end

end A372858.P18254951085728647201

/-!
# A372865: a(n) = (Sum_{k = 1..n-1} k*a(k)) (mod n) with a(1) = 1.

The programs for A372865, the canonical program `A372865.P11154664772765820166` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372865 has offset 1).

The definition of A372865 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372865.P11154664772765820166

`ogf((1+2x+x^2+2x^3+x^4+2x^5+4x^6+4x^7+x^8)/(1+x-x^3-x^4-x^6-x^7+x^9+x^10))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372865

/-- `ogf((1+2x+x^2+2x^3+x^4+2x^5+4x^6+4x^7+x^8)/(1+x-x^3-x^4-x^6-x^7+x^9+x^10))` -/
def P11154664772765820166.Spec : Prop :=
  ∀ n, P11154664772765820166.a n = A372865 (n + 1)

theorem P11154664772765820166.correct : P11154664772765820166.Spec := by
  intro n
  simp only [A372865, Nat.add_sub_cancel]

end A372865

/-! ## A372865.P14439274848610670333

`Δ[a(n-1)+n*a(n-1)%n]/(n+1)` with `a(0)=0, a(1)=1`
-/

namespace A372865.P14439274848610670333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + n * (f1 (n - 1) % n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A372865.P14439274848610670333

namespace A372865

/-- `Δ[a(n-1)+n*a(n-1)%n]/(n+1)` -/
def P14439274848610670333.Spec : Prop :=
  ∀ n, P14439274848610670333.a n = (A372865 (n + 1) : ℚ)

end A372865

/-! ## A372865.P1254324136542955117

`A095238(1+n)/(n+1)`
-/

namespace A372865.P1254324136542955117
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A095238 (1 + n) : ℚ) / (n + 1 : ℚ)

end

end A372865.P1254324136542955117

namespace A372865

/-- `A095238(1+n)/(n+1)` -/
def P1254324136542955117.Spec : Prop :=
  ∀ n, P1254324136542955117.a n = (A372865 (n + 1) : ℚ)

end A372865

/-!
# A372866: a(n) is the sum, over all positive integers x, y such that x*y <= n, of phi(gcd(x,y)).

The programs for A372866, the canonical program `A372866.P5052813688178563770` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372866 has offset 1).

The definition of A372866 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372866.P15662195560742797970

`∑[A001616(1+n)]`
-/

namespace A372866.P15662195560742797970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001616 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372866.P15662195560742797970

namespace A372866

/-- `∑[A001616(1+n)]` -/
def P15662195560742797970.Spec : Prop :=
  ∀ n, P15662195560742797970.a n = A372866 (n + 1)

end A372866

/-! ## A372866.P10475244247273764986

`A001616(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A372866.P10475244247273764986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001616 (n + 1) + a (n - 1)

end

end A372866.P10475244247273764986

namespace A372866

/-- `A001616(n+1)+a(n-1)` -/
def P10475244247273764986.Spec : Prop :=
  ∀ n, P10475244247273764986.a n = A372866 (n + 1)

end A372866

/-! ## A372866.P15270277009482461203

`∑[∑{d}[n+1, A000010(gcd(#, (n+1)/#))]]`
-/

namespace A372866.P15270277009482461203
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A000010 (Int.gcd (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372866.P15270277009482461203

namespace A372866

/-- `∑[∑{d}[n+1, A000010(gcd(#, (n+1)/#))]]` -/
def P15270277009482461203.Spec : Prop :=
  ∀ n, P15270277009482461203.a n = A372866 (n + 1)

end A372866

/-! ## A372866.P12623229231556003468

`∑[A367203(1+n)/A000188(n+1)]`
-/

namespace A372866.P12623229231556003468
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367203 (1 + n) : ℚ) / (A000188 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372866.P12623229231556003468

namespace A372866

/-- `∑[A367203(1+n)/A000188(n+1)]` -/
def P12623229231556003468.Spec : Prop :=
  ∀ n, P12623229231556003468.a n = (A372866 (n + 1) : ℚ)

end A372866

/-! ## A372866.P7843579470948971776

`∑[∑{d}[A007947(n+1), A000188((n+1)/#)]]`
-/

namespace A372866.P7843579470948971776
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, A000188 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372866.P7843579470948971776

namespace A372866

/-- `∑[∑{d}[A007947(n+1), A000188((n+1)/#)]]` -/
def P7843579470948971776.Spec : Prop :=
  ∀ n, P7843579470948971776.a n = A372866 (n + 1)

end A372866

/-! ## A372866.P13232077730819008811

`∑[∑{d}[n+1, A000010(A000188(n%#+1))]]`
-/

namespace A372866.P13232077730819008811
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A000010 (A000188 (n % d + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372866.P13232077730819008811

namespace A372866

/-- `∑[∑{d}[n+1, A000010(A000188(n%#+1))]]` -/
def P13232077730819008811.Spec : Prop :=
  ∀ n, P13232077730819008811.a n = A372866 (n + 1)

end A372866

/-! ## A372866.P5052813688178563770

`∑[∑{d}[n+1, A055155(#)*A271102((n+1)/#)]]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372866

/-- `∑[∑{d}[n+1, A055155(#)*A271102((n+1)/#)]]` -/
def P5052813688178563770.Spec : Prop :=
  ∀ n, P5052813688178563770.a n = A372866 (n + 1)

theorem P5052813688178563770.correct : P5052813688178563770.Spec := by
  intro n
  simp only [A372866, Nat.add_sub_cancel]

end A372866

/-!
# A372867: Distinct terms in A242017, listed in the order of their appearance.

The programs for A372867, there is no canonical definition to state claims against.
-/

/-! ## A372867.P7526032071284860635

`filter[A057775(n+1), A088150(#)]`
-/

namespace A372867.P7526032071284860635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057775 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A088150 (f1 j).toNat = 1) n)

end

end A372867.P7526032071284860635

/-! ## A372867.P5905293687363605376

`A057775(A070939(n)+A062934(n+1))`
-/

namespace A372867.P5905293687363605376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057775 (A070939 n + A062934 (n + 1)).toNat

end

end A372867.P5905293687363605376

/-!
# A372868: Irregular triangle read by rows: T(n,k) is the number of flattened Catalan words of length n with exactly k runs of weak ascents, with 1 <= k <= ceiling(n/2).

The programs for A372868, there is no canonical definition to state claims against.
-/

/-! ## A372868.P14618613904077355210

`A193791(comp[n²]+n)`
-/

namespace A372868.P14618613904077355210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193791 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A372868.P14618613904077355210

/-! ## A372868.P3330502979502227532

`A038207(2*n-floor(sqrt(n)))`
-/

namespace A372868.P3330502979502227532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 (2 * n - Nat.sqrt n)

end

end A372868.P3330502979502227532

/-! ## A372868.P14225379540585111285

`A065109(n-floor(sqrt(n))+n)`
-/

namespace A372868.P14225379540585111285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065109 ((n : ℤ) - (Nat.sqrt n : ℤ) + (n : ℤ)).toNat

end

end A372868.P14225379540585111285

/-! ## A372868.P16271076754886746416

`A114192(A091018(n))`
-/

namespace A372868.P16271076754886746416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114192 (A091018 n).toNat

end

end A372868.P16271076754886746416

/-!
# A372870: G.f. A(x) satisfies A(x)^3 = A(x^3) / (1 - 3*x)^3 with A(0)=1.

The programs for A372870, there is no canonical definition to state claims against.
-/

/-! ## A372870.P13432185275368579857

`A057360(A132835(n+1))`
-/

namespace A372870.P13432185275368579857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057360 (A132835 (n + 1)).toNat

end

end A372870.P13432185275368579857

/-! ## A372870.P2881783496214948109

`A004526(A017982(3*n+2))`
-/

namespace A372870.P2881783496214948109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A017982 (3 * n + 2)).toNat

end

end A372870.P2881783496214948109

/-! ## A372870.P6798979598666851044

`A248186(A067771(n))`
-/

namespace A372870.P6798979598666851044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248186 (A067771 n).toNat

end

end A372870.P6798979598666851044

/-!
# A372871: Number of compositions of n into n nonnegative parts such that their xor-sum is not zero.

The programs for A372871, there is no canonical definition to state claims against.
-/

/-! ## A372871.P15416222361641706284

`ceil(n/2)*A003059((C(2*n, n)/(n+1))²)`
-/

namespace A372871.P15416222361641706284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ * A003059 (SequenceMachineLib.roundAway (((Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ)) ^ 2)).toNat

end

end A372871.P15416222361641706284

/-! ## A372871.P4737922948163387680

`A373070(A038407(n+1))`
-/

namespace A372871.P4737922948163387680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373070 (A038407 (n + 1)).toNat

end

end A372871.P4737922948163387680

/-!
# A372872: a(n) is the total number of runs of weak ascents over all flattened Catalan words of length n.

The programs for A372872, the canonical program `A372872.P5209676324782287963` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372872 has offset 1).

The definition of A372872 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372872.P3471611496117479346

`ogf((1-6x+12x^2-8x^3)/(1-8x+22x^2-24x^3+9x^4))`
-/

namespace A372872.P3471611496117479346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 12, -8] [1, -8, 22, -24, 9] n

end

end A372872.P3471611496117479346

namespace A372872

/-- `ogf((1-6x+12x^2-8x^3)/(1-8x+22x^2-24x^3+9x^4))` -/
def P3471611496117479346.Spec : Prop :=
  ∀ n, P3471611496117479346.a n = A372872 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3471611496117479346.correct : P3471611496117479346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A372872, Nat.add_sub_cancel, A372872.P3471611496117479346.a, A372872.P5209676324782287963.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A372872

/-! ## A372872.P5209676324782287963

`8*a(n-1)-22*a(n-2)+24*a(n-3)-9*a(n-4)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=20`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372872

/-- `8*a(n-1)-22*a(n-2)+24*a(n-3)-9*a(n-4)` -/
def P5209676324782287963.Spec : Prop :=
  ∀ n, P5209676324782287963.a n = A372872 (n + 1)

theorem P5209676324782287963.correct : P5209676324782287963.Spec := by
  intro n
  simp only [A372872, Nat.add_sub_cancel]

end A372872

/-! ## A372872.P1806153640921260891

`(27-9*(n+1)+(5+n+1)*3^(n+1))/36`
-/

namespace A372872.P1806153640921260891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (27 - (9 * (n + 1) : ℤ) + ((5 + (n + 1)) * 3 ^ (n + 1) : ℤ) : ℚ) / 36

end

end A372872.P1806153640921260891

namespace A372872

/-- `(27-9*(n+1)+(5+n+1)*3^(n+1))/36` -/
def P1806153640921260891.Spec : Prop :=
  ∀ n, P1806153640921260891.a n = (A372872 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1806153640921260891.correct : P1806153640921260891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A372872, Nat.add_sub_cancel, A372872.P1806153640921260891.a, A372872.P5209676324782287963.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A372872, Nat.add_sub_cancel, A372872.P1806153640921260891.a, A372872.P5209676324782287963.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A372872

/-! ## A372872.P9032204324757305967

`∑{#}[n, C(n, #)*A045891(#)]`
-/

namespace A372872.P9032204324757305967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A045891 k

end

end A372872.P9032204324757305967

namespace A372872

/-- `∑{#}[n, C(n, #)*A045891(#)]` -/
def P9032204324757305967.Spec : Prop :=
  ∀ n, P9032204324757305967.a n = A372872 (n + 1)

end A372872

/-! ## A372872.P10462660002340709526

`A121365(n+1)+∑[A003462(n)]`
-/

namespace A372872.P10462660002340709526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121365 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372872.P10462660002340709526

namespace A372872

/-- `A121365(n+1)+∑[A003462(n)]` -/
def P10462660002340709526.Spec : Prop :=
  ∀ n, P10462660002340709526.a n = A372872 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10462660002340709526.correct : P10462660002340709526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372872] [A372872.P10462660002340709526.f1, A372872.P10462660002340709526.a, A372872.P5209676324782287963.a] [A003462, A003462.P13985754852886705544.a, A121365, A121365.P3487118667794837779.a]

end A372872

/-! ## A372872.P8247196146220727342

`(3^n+1)*(n+2)/4-A082133(n)`
-/

namespace A372872.P8247196146220727342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ n + 1 : ℚ) * ((n + 2 : ℚ) / 4) - (A082133 n : ℚ)

end

end A372872.P8247196146220727342

namespace A372872

/-- `(3^n+1)*(n+2)/4-A082133(n)` -/
def P8247196146220727342.Spec : Prop :=
  ∀ n, P8247196146220727342.a n = (A372872 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8247196146220727342.correct : P8247196146220727342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372872] [A372872.P8247196146220727342.a, A372872.P5209676324782287963.a] [A082133, A082133.P6488610623601259447.a]

end A372872

/-!
# A372873: Triangle read by rows: T(n,k) is the number of flattened Catalan words of length n with exactly k runs of descents.

The programs for A372873, the canonical program `A372873.P8475125270225187405` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372873 has offset 1).

The definition of A372873 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372873.P7407521055952977787

`2^abs(row(n)-2*col(n))*A098158(n)`
-/

namespace A372873.P7407521055952977787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (|(SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ)| : ℤ) * (A098158 n : ℚ)

end

end A372873.P7407521055952977787

namespace A372873

/-- `2^abs(row(n)-2*col(n))*A098158(n)` -/
def P7407521055952977787.Spec : Prop :=
  ∀ n, P7407521055952977787.a n = (A372873 (n + 1) : ℚ)

end A372873

/-! ## A372873.P8475125270225187405

`A098158(n)*A116588(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372873

/-- `A098158(n)*A116588(n)` -/
def P8475125270225187405.Spec : Prop :=
  ∀ n, P8475125270225187405.a n = A372873 (n + 1)

theorem P8475125270225187405.correct : P8475125270225187405.Spec := by
  intro n
  simp only [A372873, Nat.add_sub_cancel]

end A372873

/-! ## A372873.P2033702908369257319

`A000079(A049581(n))*A098158(n)`
-/

namespace A372873.P2033702908369257319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A049581 n).toNat * A098158 n

end

end A372873.P2033702908369257319

namespace A372873

/-- `A000079(A049581(n))*A098158(n)` -/
def P2033702908369257319.Spec : Prop :=
  ∀ n, P2033702908369257319.a n = A372873 (n + 1)

end A372873

/-! ## A372873.P10512137998761647552

`and(A113106(A001615(n+1)), A340264(n))`
-/

namespace A372873.P10512137998761647552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A113106 (A001615 (n + 1)).toNat) (A340264 n)

end

end A372873.P10512137998761647552

namespace A372873

/-- `and(A113106(A001615(n+1)), A340264(n))` -/
def P10512137998761647552.Spec : Prop :=
  ∀ n, P10512137998761647552.a n = A372873 (n + 1)

end A372873

/-! ## A372873.P13823044690312058812

`A340264(A077168(n)-A008284(n+1))`
-/

namespace A372873.P13823044690312058812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340264 (A077168 n - A008284 (n + 1)).toNat

end

end A372873.P13823044690312058812

namespace A372873

/-- `A340264(A077168(n)-A008284(n+1))` -/
def P13823044690312058812.Spec : Prop :=
  ∀ n, P13823044690312058812.a n = A372873 (n + 1)

end A372873

/-!
# A372874: a(n) is the total number of runs of descents over all flattened Catalan words of length n.

The programs for A372874, the canonical program `A372874.P10526054154037340339` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372874 has offset 1).

The definition of A372874 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372874.P10526054154037340339

`ogf((1-4x+4x^2+2x^3)/(1-8x+22x^2-24x^3+9x^4))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372874

/-- `ogf((1-4x+4x^2+2x^3)/(1-8x+22x^2-24x^3+9x^4))` -/
def P10526054154037340339.Spec : Prop :=
  ∀ n, P10526054154037340339.a n = A372874 (n + 1)

theorem P10526054154037340339.correct : P10526054154037340339.Spec := by
  intro n
  simp only [A372874, Nat.add_sub_cancel]

end A372874

/-! ## A372874.P1085532594983295114

`(27*(n+1)-9+(5*(n+1)+1)*3^(n+1))/36`
-/

namespace A372874.P1085532594983295114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((27 * (n + 1) : ℤ) - 9 + ((5 * (n + 1) + 1) * 3 ^ (n + 1) : ℤ) : ℚ) / 36

end

end A372874.P1085532594983295114

namespace A372874

/-- `(27*(n+1)-9+(5*(n+1)+1)*3^(n+1))/36` -/
def P1085532594983295114.Spec : Prop :=
  ∀ n, P1085532594983295114.a n = (A372874 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1085532594983295114.correct : P1085532594983295114.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A372874, Nat.add_sub_cancel, A372874.P1085532594983295114.a, A372874.P10526054154037340339.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A372874

/-! ## A372874.P16618409602553486890

`A082133(n)+(3^n+1)*(n+2)/4`
-/

namespace A372874.P16618409602553486890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082133 n : ℚ) + (3 ^ n + 1 : ℚ) * ((n + 2 : ℚ) / 4)

end

end A372874.P16618409602553486890

namespace A372874

/-- `A082133(n)+(3^n+1)*(n+2)/4` -/
def P16618409602553486890.Spec : Prop :=
  ∀ n, P16618409602553486890.a n = (A372874 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16618409602553486890.correct : P16618409602553486890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A372874, Nat.add_sub_cancel, A372874.P16618409602553486890.a, A372874.P10526054154037340339.a, A082133, A082133.P6488610623601259447.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -4, 4, 2] [1, -8, 22, -24, 9] [1] [1, -8, 22, -24, 9] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -4, 5] [1, -8, 22, -24, 9] [1] [1, -8, 22, -24, 9] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A372874

/-! ## A372874.P7229211196897629670

`A392266(n)+(n+1)/4*(3^n+3)`
-/

namespace A372874.P7229211196897629670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A392266 n : ℚ) + (n + 1 : ℚ) / 4 * (3 ^ n + 3 : ℚ)

end

end A372874.P7229211196897629670

namespace A372874

/-- `A392266(n)+(n+1)/4*(3^n+3)` -/
def P7229211196897629670.Spec : Prop :=
  ∀ n, P7229211196897629670.a n = (A372874 (n + 1) : ℚ)

end A372874

/-! ## A372874.P9697511647106663049

`A372852(n+1)+A082133(n)`
-/

namespace A372874.P9697511647106663049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372852 (n + 1) + A082133 n

end

end A372874.P9697511647106663049

namespace A372874

/-- `A372852(n+1)+A082133(n)` -/
def P9697511647106663049.Spec : Prop :=
  ∀ n, P9697511647106663049.a n = A372874 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9697511647106663049.correct : P9697511647106663049.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372874] [A372874.P9697511647106663049.a, A372874.P10526054154037340339.a] [A082133, A082133.P6488610623601259447.a, A372852, A372852.P15104788530967950264.a, A372872, A372872.P5209676324782287963.a]

end A372874

/-! ## A372874.P9081598520576653588

`A372852(n+1)+A372852(n+1)-A372872(n+1)`
-/

namespace A372874.P9081598520576653588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372852 (n + 1) + (A372852 (n + 1) - A372872 (n + 1))

end

end A372874.P9081598520576653588

namespace A372874

/-- `A372852(n+1)+A372852(n+1)-A372872(n+1)` -/
def P9081598520576653588.Spec : Prop :=
  ∀ n, P9081598520576653588.a n = A372874 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9081598520576653588.correct : P9081598520576653588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372874] [A372874.P9081598520576653588.a, A372874.P10526054154037340339.a] [A372852, A372852.P15104788530967950264.a, A372872, A372872.P5209676324782287963.a, A082133, A082133.P6488610623601259447.a]

end A372874

/-!
# A372876: Row sums of A372877.

The programs for A372876, there is no canonical definition to state claims against.
-/

/-! ## A372876.P5532292212507155629

`A255920(A069124(n+1)+A006991(n+1))`
-/

namespace A372876.P5532292212507155629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255920 (A069124 (n + 1) + A006991 (n + 1)).toNat

end

end A372876.P5532292212507155629

/-!
# A372877: Jacobi's triangle read by rows. T(n, k) = J(n, k) where J(n, k) is the Jacobi symbol (n / k) provided k is odd and otherwise 0.

The programs for A372877, there is no canonical definition to state claims against.
-/

/-! ## A372877.P13235898847121582356

`A372728(n*char[comp[n²]+n])`
-/

namespace A372877.P13235898847121582356
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372728 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A372877.P13235898847121582356

/-! ## A372877.P5531701785010597257

`A060510(n)*A372728(n)`
-/

namespace A372877.P5531701785010597257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060510 n * A372728 n

end

end A372877.P5531701785010597257

/-! ## A372877.P6751769387313844341

`A372728(n)%A132728(n)`
-/

namespace A372877.P6751769387313844341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372728 n) (A132728 n)

end

end A372877.P6751769387313844341

/-! ## A372877.P10137282181428637096

`A177990(n+1)*A372728(n)`
-/

namespace A372877.P10137282181428637096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177990 (n + 1) * A372728 n

end

end A372877.P10137282181428637096

/-! ## A372877.P3714930107484803934

`(A002262(n)*A372728(n))%2`
-/

namespace A372877.P3714930107484803934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002262 n * A372728 n) 2

end

end A372877.P3714930107484803934

/-! ## A372877.P6142151762401100866

`A000035(A002262(n))*A372728(n)`
-/

namespace A372877.P6142151762401100866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A002262 n).toNat * A372728 n

end

end A372877.P6142151762401100866

/-! ## A372877.P6188686807310028158

`A344616(A059268(n))*A372728(n)`
-/

namespace A372877.P6188686807310028158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A059268 n).toNat * A372728 n

end

end A372877.P6188686807310028158

/-!
# A372878: a(n) is the sum of all symmetric valleys in the set of flattened Catalan words of length n.

The programs for A372878, the canonical program `A372878.P8173319460484665137` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372878 has offset 4).

The definition of A372878 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372878.P8173319460484665137

`ogf((1-2x)/(1-9x+30x^2-46x^3+33x^4-9x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372878

/-- `ogf((1-2x)/(1-9x+30x^2-46x^3+33x^4-9x^5))` -/
def P8173319460484665137.Spec : Prop :=
  ∀ n, P8173319460484665137.a n = A372878 (n + 4)

theorem P8173319460484665137.correct : P8173319460484665137.Spec := by
  intro n
  simp only [A372878, Nat.add_sub_cancel]

end A372878

/-! ## A372878.P11775883574361570933

`(3^(n+4)*(2*(n+4)-5)-18*(n+4)²+54*(n+4)-27)/144`
-/

namespace A372878.P11775883574361570933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ (n + 4) : ℤ) * ((2 * (n + 4) : ℤ) - 5) - (18 * (n + 4) ^ 2 : ℤ) + (54 * (n + 4) : ℤ) - 27 : ℚ) / 144

end

end A372878.P11775883574361570933

namespace A372878

/-- `(3^(n+4)*(2*(n+4)-5)-18*(n+4)²+54*(n+4)-27)/144` -/
def P11775883574361570933.Spec : Prop :=
  ∀ n, P11775883574361570933.a n = (A372878 (n + 4) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11775883574361570933.correct : P11775883574361570933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A372878, Nat.add_sub_cancel, A372878.P11775883574361570933.a, A372878.P8173319460484665137.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A372878

/-! ## A372878.P2185103882244681278

`∑[A261064(1+n)]`
-/

namespace A372878.P2185103882244681278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261064 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372878.P2185103882244681278

namespace A372878

/-- `∑[A261064(1+n)]` -/
def P2185103882244681278.Spec : Prop :=
  ∀ n, P2185103882244681278.a n = A372878 (n + 4)

end A372878

/-! ## A372878.P5538087032638150628

`∑[∑[A392266(n+1)]]`
-/

namespace A372878.P5538087032638150628
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392266 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372878.P5538087032638150628

namespace A372878

/-- `∑[∑[A392266(n+1)]]` -/
def P5538087032638150628.Spec : Prop :=
  ∀ n, P5538087032638150628.a n = A372878 (n + 4)

end A372878

/-! ## A372878.P16319001555675579413

`∑[∑[∑[A006234(n+3)]]]`
-/

namespace A372878.P16319001555675579413
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006234 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372878.P16319001555675579413

namespace A372878

/-- `∑[∑[∑[A006234(n+3)]]]` -/
def P16319001555675579413.Spec : Prop :=
  ∀ n, P16319001555675579413.a n = A372878 (n + 4)

end A372878

/-! ## A372878.P3255172598736784850

`∑[∑[∑[A199923(n+1)/2]]]`
-/

namespace A372878.P3255172598736784850
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199923 (n + 1) : ℚ) / 2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372878.P3255172598736784850

namespace A372878

/-- `∑[∑[∑[A199923(n+1)/2]]]` -/
def P3255172598736784850.Spec : Prop :=
  ∀ n, P3255172598736784850.a n = (A372878 (n + 4) : ℚ)

end A372878

/-! ## A372878.P9498448401268559408

`∑[∑[∑[2*A082306(n)-(n+1)]]]`
-/

namespace A372878.P9498448401268559408
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082306 n - (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372878.P9498448401268559408

namespace A372878

/-- `∑[∑[∑[2*A082306(n)-(n+1)]]]` -/
def P9498448401268559408.Spec : Prop :=
  ∀ n, P9498448401268559408.a n = A372878 (n + 4)

end A372878

/-! ## A372878.P7539628154253058387

`∑[∑[∑[A027471(n+1)+3^n]]]`
-/

namespace A372878.P7539628154253058387
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (n + 1) + (3 ^ n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372878.P7539628154253058387

namespace A372878

/-- `∑[∑[∑[A027471(n+1)+3^n]]]` -/
def P7539628154253058387.Spec : Prop :=
  ∀ n, P7539628154253058387.a n = A372878 (n + 4)

end A372878

/-!
# A372880: a(1) = 1; a(2) = 3; for n > 2, a(n) is the smallest proper multiple of a(n-1) that contains a(n-2) as subsequence of its digits.

The programs for A372880, there is no canonical definition to state claims against.
-/

/-! ## A372880.P6017874144279023480

`∏[A032741(A178746(2*n+3)+A049376(n))]`
-/

namespace A372880.P6017874144279023480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A178746 (2 * n + 3) + A049376 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A372880.P6017874144279023480

/-!
# A372881: a(n) = Sum_{j=1..n} Sum_{k=1..n} gcd(j*k,n).

The programs for A372881, there is no canonical definition to state claims against.
-/

/-! ## A372881.P4301264963191833619

`A352078(1+n)+A003215(n)`
-/

namespace A372881.P4301264963191833619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352078 (1 + n) + A003215 n

end

end A372881.P4301264963191833619

/-! ## A372881.P1873616775477246195

`A334215(A282418(n))+A000203(n+1)*A000720((n+1)²)`
-/

namespace A372881.P1873616775477246195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334215 (A282418 n).toNat + A000203 (n + 1) * A000720 ((n + 1) ^ 2)

end

end A372881.P1873616775477246195

/-!
# A372882: a(n) = Sum_{k=1..n} gcd(k^3,n).

The programs for A372882, the canonical program `A372882.P9543600919487371081` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372882 has offset 1).

The definition of A372882 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^3, n+1)]` (program `A372882.P9543600919487371081`, by `A372882.P9543600919487371081.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372882.P9543600919487371081

`∑{#}[n, gcd((#+1)^3, n+1)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372882

/-- `∑{#}[n, gcd((#+1)^3, n+1)]` -/
def P9543600919487371081.Spec : Prop :=
  ∀ n, (P9543600919487371081.a n : ℤ) = A372882 (n + 1)

theorem P9543600919487371081.correct : P9543600919487371081.Spec := by
  intro n
  simp only [A372882, Nat.add_sub_cancel]

end A372882

/-!
# A372884: a(n) is the sum of all symmetric peaks in the set of flattened Catalan words of length n.

The programs for A372884, the canonical program `A372884.P4192122307330677999` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372884 has offset 3).

The definition of A372884 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372884.P4192122307330677999

`ogf((1-4x+4x^2)/(1-9x+30x^2-46x^3+33x^4-9x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372884

/-- `ogf((1-4x+4x^2)/(1-9x+30x^2-46x^3+33x^4-9x^5))` -/
def P4192122307330677999.Spec : Prop :=
  ∀ n, P4192122307330677999.a n = A372884 (n + 3)

theorem P4192122307330677999.correct : P4192122307330677999.Spec := by
  intro n
  simp only [A372884, Nat.add_sub_cancel]

end A372884

/-! ## A372884.P8965271498334765251

`(63+3^(n+3)+2*(3^(n+3)-45)*(n+3)+18*(n+3)²)/144`
-/

namespace A372884.P8965271498334765251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((63 + 3 ^ (n + 3) : ℤ) + 2 * ((3 ^ (n + 3) : ℤ) - 45) * (n + 3 : ℤ) + (18 * (n + 3) ^ 2 : ℤ) : ℚ) / 144

end

end A372884.P8965271498334765251

namespace A372884

/-- `(63+3^(n+3)+2*(3^(n+3)-45)*(n+3)+18*(n+3)²)/144` -/
def P8965271498334765251.Spec : Prop :=
  ∀ n, P8965271498334765251.a n = (A372884 (n + 3) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8965271498334765251.correct : P8965271498334765251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A372884, Nat.add_sub_cancel, A372884.P8965271498334765251.a, A372884.P4192122307330677999.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A372884

/-! ## A372884.P11822860001837489135

`∑[∑[∑[A038765(n)]]]`
-/

namespace A372884.P11822860001837489135
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038765 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372884.P11822860001837489135

namespace A372884

/-- `∑[∑[∑[A038765(n)]]]` -/
def P11822860001837489135.Spec : Prop :=
  ∀ n, P11822860001837489135.a n = A372884 (n + 3)

end A372884

/-! ## A372884.P14349574340272234893

`A262592(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A372884.P14349574340272234893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A262592 n + 3 * a (n - 1)

end

end A372884.P14349574340272234893

namespace A372884

/-- `A262592(n)+3*a(n-1)` -/
def P14349574340272234893.Spec : Prop :=
  ∀ n, P14349574340272234893.a n = A372884 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14349574340272234893.correct : P14349574340272234893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372884] [A372884.P14349574340272234893.a, A372884.P4192122307330677999.a] [A262592, A262592.P8753985879385726584.a]

end A372884

/-! ## A372884.P11081160924016463222

`∑[A392266(n+1)-∑[A392266(n)]]`
-/

namespace A372884.P11081160924016463222
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392266 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392266 (n + 1) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372884.P11081160924016463222

namespace A372884

/-- `∑[A392266(n+1)-∑[A392266(n)]]` -/
def P11081160924016463222.Spec : Prop :=
  ∀ n, P11081160924016463222.a n = A372884 (n + 3)

end A372884

/-! ## A372884.P5875969393874718762

`2*∑[n+A006234(n+4)]/8`
-/

namespace A372884.P5875969393874718762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A006234 (n + 4)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 8)

end

end A372884.P5875969393874718762

namespace A372884

/-- `2*∑[n+A006234(n+4)]/8` -/
def P5875969393874718762.Spec : Prop :=
  ∀ n, P5875969393874718762.a n = (A372884 (n + 3) : ℚ)

end A372884

/-! ## A372884.P370437765620953939

`2*A261064(n+1)-A372878(n+4)`
-/

namespace A372884.P370437765620953939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A261064 (n + 1) - A372878 (n + 4)

end

end A372884.P370437765620953939

namespace A372884

/-- `2*A261064(n+1)-A372878(n+4)` -/
def P370437765620953939.Spec : Prop :=
  ∀ n, P370437765620953939.a n = A372884 (n + 3)

end A372884

/-!
# A372885: Prime numbers whose binary indices (positions of ones in reversed binary expansion) sum to another prime number.

The programs for A372885, the canonical program `A372885.P2835536282125461072` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372885 has offset 1).

The definition of A372885 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2535 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372885.P2835536282125461072

`A000040(A372886(1+n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A372885

/-- `A000040(A372886(1+n))` -/
def P2835536282125461072.Spec : Prop :=
  ∀ n, P2835536282125461072.a n = A372885 (n + 1)

theorem P2835536282125461072.correct : P2835536282125461072.Spec := by
  intro n
  simp only [A372885, Nat.add_sub_cancel]

end A372885

/-! ## A372885.P14755730504418894147

`A008578(1+A372886(n+1))`
-/

namespace A372885.P14755730504418894147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + A372886 (n + 1)).toNat

end

end A372885.P14755730504418894147

namespace A372885

/-- `A008578(1+A372886(n+1))` -/
def P14755730504418894147.Spec : Prop :=
  ∀ n, P14755730504418894147.a n = A372885 (n + 1)

end A372885

/-! ## A372885.P18025216636085115185

`A158611(A372886(n+1)+2)`
-/

namespace A372885.P18025216636085115185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A372886 (n + 1) + 2).toNat

end

end A372885.P18025216636085115185

namespace A372885

/-- `A158611(A372886(n+1)+2)` -/
def P18025216636085115185.Spec : Prop :=
  ∀ n, P18025216636085115185.a n = A372885 (n + 1)

end A372885

/-! ## A372885.P10990055357222893131

`lt[A171400(A029931(n))+A171400(n), 1]`
-/

namespace A372885.P10990055357222893131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171400 (A029931 n).toNat + A171400 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A372885.P10990055357222893131

namespace A372885

/-- `lt[A171400(A029931(n))+A171400(n), 1]` -/
def P10990055357222893131.Spec : Prop :=
  ∀ n, (P10990055357222893131.a n : ℤ) = A372885 (n + 1)

end A372885

/-! ## A372885.P6740458976038397674

`A388982(∑{#}[A372886(n+1), #])`
-/

namespace A372885.P6740458976038397674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372886 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388982 (∑ k ∈ Finset.range (f1 n + 1).toNat, k)

end

end A372885.P6740458976038397674

namespace A372885

/-- `A388982(∑{#}[A372886(n+1), #])` -/
def P6740458976038397674.Spec : Prop :=
  ∀ n, P6740458976038397674.a n = A372885 (n + 1)

end A372885

/-!
# A372886: Indices of prime numbers whose binary indices (positions of ones in reversed binary expansion) sum to another prime number.

The programs for A372886, the canonical program `A372886.P10607241733824153945` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372886 has offset 1).

The definition of A372886 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2535 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372886.P10607241733824153945

`eq[1, A001222(A372429(n+1))]+1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A372886

/-- `eq[1, A001222(A372429(n+1))]+1` -/
def P10607241733824153945.Spec : Prop :=
  ∀ n, (P10607241733824153945.a n : ℤ) = A372886 (n + 1)

theorem P10607241733824153945.correct : P10607241733824153945.Spec := by
  intro n
  simp only [A372886, Nat.add_sub_cancel]

end A372886

/-! ## A372886.P16120316954507792872

`A000720(A372885(1+n))`
-/

namespace A372886.P16120316954507792872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A372885 (1 + n)).toNat

end

end A372886.P16120316954507792872

namespace A372886

/-- `A000720(A372885(1+n))` -/
def P16120316954507792872.Spec : Prop :=
  ∀ n, P16120316954507792872.a n = A372886 (n + 1)

end A372886

/-! ## A372886.P15399579243066903734

`A061395(2*A372885(n+1))`
-/

namespace A372886.P15399579243066903734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A372885 (n + 1)).toNat

end

end A372886.P15399579243066903734

namespace A372886

/-- `A061395(2*A372885(n+1))` -/
def P15399579243066903734.Spec : Prop :=
  ∀ n, P15399579243066903734.a n = A372886 (n + 1)

end A372886

/-! ## A372886.P7286749877938983808

`A055396(A372885(n+1))`
-/

namespace A372886.P7286749877938983808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A372885 (n + 1)).toNat

end

end A372886.P7286749877938983808

namespace A372886

/-- `A055396(A372885(n+1))` -/
def P7286749877938983808.Spec : Prop :=
  ∀ n, P7286749877938983808.a n = A372886 (n + 1)

end A372886

/-! ## A372886.P7947445879446233103

`∏{p}[A372885(n+1), A056239(#)]`
-/

namespace A372886.P7947445879446233103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372885 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A056239 p

end

end A372886.P7947445879446233103

namespace A372886

/-- `∏{p}[A372885(n+1), A056239(#)]` -/
def P7947445879446233103.Spec : Prop :=
  ∀ n, P7947445879446233103.a n = A372886 (n + 1)

end A372886

/-! ## A372886.P6308496009890945534

`A056239(and(-1, A372885(n+1)))`
-/

namespace A372886.P6308496009890945534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (Int.land (-1) (A372885 (n + 1))).toNat

end

end A372886.P6308496009890945534

namespace A372886

/-- `A056239(and(-1, A372885(n+1)))` -/
def P6308496009890945534.Spec : Prop :=
  ∀ n, P6308496009890945534.a n = A372886 (n + 1)

end A372886

/-! ## A372886.P5679581163795144275

`A252464(A372885(n+1)%A085001(n))`
-/

namespace A372886.P5679581163795144275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252464 (Int.tmod (A372885 (n + 1)) (A085001 n)).toNat

end

end A372886.P5679581163795144275

namespace A372886

/-- `A252464(A372885(n+1)%A085001(n))` -/
def P5679581163795144275.Spec : Prop :=
  ∀ n, P5679581163795144275.a n = A372886 (n + 1)

end A372886

/-! ## A372886.P18332862163635388458

`A056172(2*A372885(n+1))`
-/

namespace A372886.P18332862163635388458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (2 * A372885 (n + 1)).toNat

end

end A372886.P18332862163635388458

namespace A372886

/-- `A056172(2*A372885(n+1))` -/
def P18332862163635388458.Spec : Prop :=
  ∀ n, P18332862163635388458.a n = A372886 (n + 1)

end A372886

/-! ## A372886.P15140289501424021497

`A153452(2*A372885(n+1))`
-/

namespace A372886.P15140289501424021497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153452 (2 * A372885 (n + 1)).toNat

end

end A372886.P15140289501424021497

namespace A372886

/-- `A153452(2*A372885(n+1))` -/
def P15140289501424021497.Spec : Prop :=
  ∀ n, P15140289501424021497.a n = A372886 (n + 1)

end A372886

/-!
# A372888: Sum of binary ranks of all strict integer partitions of n, where the binary rank of a partition y is given by Sum_i 2^(y_i-1).

The programs for A372888, there is no canonical definition to state claims against.
-/

/-! ## A372888.P12639227585625328830

`A291728(n)-A000005(A001862(n))`
-/

namespace A372888.P12639227585625328830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291728 n - A000005 (A001862 n).toNat

end

end A372888.P12639227585625328830

/-! ## A372888.P14455489376897431230

`A165190(A211476(n+2))-A000005(A001862(n))`
-/

namespace A372888.P14455489376897431230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 (A211476 (n + 2)).toNat - A000005 (A001862 n).toNat

end

end A372888.P14455489376897431230

/-! ## A372888.P9021380697418858971

`A217038(A148883(n+1))`
-/

namespace A372888.P9021380697418858971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217038 (A148883 (n + 1)).toNat

end

end A372888.P9021380697418858971

/-!
# A372889: Greatest squarefree number <= 2^n.

The programs for A372889, the canonical program `A372889.P15805631827507383` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372889 has offset 0).

The definition of A372889 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372889.P7373198545138175460

`A005117(A143658(n))`
-/

namespace A372889.P7373198545138175460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A143658 n).toNat

end

end A372889.P7373198545138175460

namespace A372889

/-- `A005117(A143658(n))` -/
def P7373198545138175460.Spec : Prop :=
  ∀ n, P7373198545138175460.a n = A372889 n

end A372889

/-! ## A372889.P15805631827507383

`A070321(2^n)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A372889

/-- `A070321(2^n)` -/
def P15805631827507383.Spec : Prop :=
  ∀ n, P15805631827507383.a n = A372889 n

theorem P15805631827507383.correct : P15805631827507383.Spec := by
  intro n
  simp only [A372889]

end A372889

/-! ## A372889.P17591952680388734260

`2^n-A373126(n)`
-/

namespace A372889.P17591952680388734260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A373126 n

end

end A372889.P17591952680388734260

namespace A372889

/-- `2^n-A373126(n)` -/
def P17591952680388734260.Spec : Prop :=
  ∀ n, P17591952680388734260.a n = A372889 n

/-- Found by the tactic `unfold_references`. -/
theorem P17591952680388734260.correct : P17591952680388734260.Spec := by
  intro n
  simp only [A372889, Nat.add_sub_cancel, A372889.P17591952680388734260.a, A372889.P15805631827507383.a, A070321, A070321.P7130479332265893626.a, A373126, A373126.P14612012098336311250.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372889

/-! ## A372889.P3311567115514993638

`A000051(n)-(A373126(n)+1)`
-/

namespace A372889.P3311567115514993638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A373126 n + 1)

end

end A372889.P3311567115514993638

namespace A372889

/-- `A000051(n)-(A373126(n)+1)` -/
def P3311567115514993638.Spec : Prop :=
  ∀ n, P3311567115514993638.a n = A372889 n

/-- Found by the tactic `unfold_references`. -/
theorem P3311567115514993638.correct : P3311567115514993638.Spec := by
  intro n
  simp only [A372889, Nat.add_sub_cancel, A372889.P3311567115514993638.a, A372889.P15805631827507383.a, A000051, A000051.P14067217022188782580.a, A070321, A070321.P7130479332265893626.a, A373126, A373126.P14612012098336311250.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372889

/-! ## A372889.P14160039359740123165

`A014210(n)-(A373126(n)+A013597(n))`
-/

namespace A372889.P14160039359740123165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014210 n - (A373126 n + A013597 n)

end

end A372889.P14160039359740123165

namespace A372889

/-- `A014210(n)-(A373126(n)+A013597(n))` -/
def P14160039359740123165.Spec : Prop :=
  ∀ n, P14160039359740123165.a n = A372889 n

/-- Found by the tactic `unfold_references`. -/
theorem P14160039359740123165.correct : P14160039359740123165.Spec := by
  intro n
  simp only [A372889, Nat.add_sub_cancel, A372889.P14160039359740123165.a, A372889.P15805631827507383.a, A013597, A013597.P2064454081418839404.a, A014210, A014210.P8900791388522812635.a, A070321, A070321.P7130479332265893626.a, A373126, A373126.P14612012098336311250.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A013632, A013632.P6559946879985956067.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A230980, A230980.P7768329975809437652.f2, A230980.P7768329975809437652.f1, A230980.P7768329975809437652.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372889

/-! ## A372889.P2491393714583020956

`A372683(n)-(A373126(n)+A373125(n))`
-/

namespace A372889.P2491393714583020956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372683 n - (A373126 n + A373125 n)

end

end A372889.P2491393714583020956

namespace A372889

/-- `A372683(n)-(A373126(n)+A373125(n))` -/
def P2491393714583020956.Spec : Prop :=
  ∀ n, P2491393714583020956.a n = A372889 n

/-- Found by the tactic `unfold_references`. -/
theorem P2491393714583020956.correct : P2491393714583020956.Spec := by
  intro n
  simp only [A372889, Nat.add_sub_cancel, A372889.P2491393714583020956.a, A372889.P15805631827507383.a, A070321, A070321.P7130479332265893626.a, A372683, A372683.P240190754825945608.a, A373125, A373125.P1876854732026961662.a, A373126, A373126.P14612012098336311250.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A067535, A067535.P7822610676121949191.f1, A067535.P7822610676121949191.a, A007913, A007913.P8131970495124731496.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372889

/-!
# A372890: Sum of binary ranks of all integer partitions of n, where the binary rank of a partition y is given by Sum_i 2^(y_i-1).

The programs for A372890, there is no canonical definition to state claims against.
-/

/-! ## A372890.P5807456080616445816

`A085945(n+1)-A360540(A001764(n))`
-/

namespace A372890.P5807456080616445816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085945 (n + 1) - A360540 (A001764 n).toNat

end

end A372890.P5807456080616445816

/-! ## A372890.P10230549950462615313

`A085945(n+1)-A327354(A112972(n+1))`
-/

namespace A372890.P10230549950462615313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085945 (n + 1) - A327354 (A112972 (n + 1)).toNat

end

end A372890.P10230549950462615313

/-! ## A372890.P18087354177414796989

`A023566(A017961(n))`
-/

namespace A372890.P18087354177414796989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023566 (A017961 n).toNat

end

end A372890.P18087354177414796989

/-!
# A372891: Anti-elite primes (A128852) that are not prime factors of Fermat primes (A023394).

The programs for A372891, there is no canonical definition to state claims against.
-/

/-! ## A372891.P10181575929613915105

`∩[A128852(n+1), A260488(n)]`
-/

namespace A372891.P10181575929613915105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128852 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260488 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372891.P10181575929613915105

/-! ## A372891.P8936375462810907700

`∩[A057128(n+1), A128852(n+1)]`
-/

namespace A372891.P8936375462810907700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128852 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372891.P8936375462810907700

/-! ## A372891.P267339772257066688

`∩[A097503(n+1), A128852(n+1)]`
-/

namespace A372891.P267339772257066688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097503 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128852 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372891.P267339772257066688

/-! ## A372891.P8035261912357449205

`∩[A128852(n+1), A200088(n+1)]`
-/

namespace A372891.P8035261912357449205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128852 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372891.P8035261912357449205

/-! ## A372891.P7451983371940577394

`filter[A128852(n+1), A088911(#)]`
-/

namespace A372891.P7451983371940577394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128852 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A088911 (f1 j).toNat = 1) n)

end

end A372891.P7451983371940577394

/-!
# A372892: Total number of unlabeled simple maps on the sphere with n vertices.

The programs for A372892, there is no canonical definition to state claims against.
-/

/-! ## A372892.P1283104436556042217

`A061017(A047797(n))`
-/

namespace A372892.P1283104436556042217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061017 (A047797 n).toNat

end

end A372892.P1283104436556042217

/-! ## A372892.P9777816497781877234

`A122620(A019439(n))`
-/

namespace A372892.P9777816497781877234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122620 (A019439 n).toNat

end

end A372892.P9777816497781877234

/-!
# A372893: Number of distinct partitions p of n such that max(p) == 0 mod 3.

The programs for A372893, there is no canonical definition to state claims against.
-/

/-! ## A372893.P2415048192220292819

`A000009(n)-(A373013(n)+A373012(n))`
-/

namespace A372893.P2415048192220292819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - (A373013 n + A373012 n)

end

end A372893.P2415048192220292819

/-!
# A372894: A positive integer 2^k*m, where m is odd and k >= 0, belongs to this sequence iff the Jacobi symbol (F_n/m) = -1 for only a finite number of Fermat numbers F_n = A000215(n).

The programs for A372894, there is no canonical definition to state claims against.
-/

/-! ## A372894.P2948572885897752189

`lt[A014376(A360595(n+1)), A165471(n)]`
-/

namespace A372894.P2948572885897752189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014376 (A360595 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165471 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372894.P2948572885897752189

/-! ## A372894.P7990561632129694632

`eq[A124778(A086571(n+1)), A165471(n)]`
-/

namespace A372894.P7990561632129694632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A086571 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165471 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372894.P7990561632129694632

/-! ## A372894.P11200118311097654619

`eq[A165471(n), A289508(A200785(n+1))]`
-/

namespace A372894.P11200118311097654619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165471 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A200785 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372894.P11200118311097654619

/-! ## A372894.P15322732592087875669

`eq[A165471(n), A350388(A355319(3*n+7))]`
-/

namespace A372894.P15322732592087875669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165471 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350388 (A355319 (3 * n + 7)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372894.P15322732592087875669

/-! ## A372894.P5538982842148009128

`lt[A010815(A075161(n)), A011584(n)]`
-/

namespace A372894.P5538982842148009128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A075161 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011584 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372894.P5538982842148009128

/-!
# A372898: Numbers k that divide the k-th Padovan number.

The programs for A372898, there is no canonical definition to state claims against.
-/

/-! ## A372898.P16773209885237003087

`record[gcd(n, A000931(n))]`
-/

namespace A372898.P16773209885237003087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A000931 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372898.P16773209885237003087

/-! ## A372898.P11351291818094812773

`record[gcd(n-2, A078027(n))]`
-/

namespace A372898.P11351291818094812773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) - 2) (A078027 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372898.P11351291818094812773

/-! ## A372898.P14736362089336286907

`lt[A000931(n+1)%(n+1), 1]+1`
-/

namespace A372898.P14736362089336286907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000931 (n + 1)) (n + 1 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A372898.P14736362089336286907

/-! ## A372898.P11671303014383093402

`eq[A000931(n)%A028310(n), A000038(n)]`
-/

namespace A372898.P11671303014383093402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000931 n) (A028310 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372898.P11671303014383093402

/-!
# A372899: Numbers k that divide the k-th companion Pell number.

The programs for A372899, there is no canonical definition to state claims against.
-/

/-! ## A372899.P4706062691816870893

`∩[A140494(n+1), A191120(n+1)]`
-/

namespace A372899.P4706062691816870893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191120 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372899.P4706062691816870893

/-! ## A372899.P11197920416855032050

`∩[A140494(n+1), A191229(n+1)]`
-/

namespace A372899.P11197920416855032050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191229 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372899.P11197920416855032050

/-! ## A372899.P15750521396739874331

`∩[A191120(n+1), A191612(n+1)]`
-/

namespace A372899.P15750521396739874331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191120 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372899.P15750521396739874331

/-! ## A372899.P1478718898445290022

`∩[A191229(n+1), A191612(n+1)]`
-/

namespace A372899.P1478718898445290022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372899.P1478718898445290022

