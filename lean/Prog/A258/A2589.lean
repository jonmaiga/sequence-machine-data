import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A258902: Expansion of e.g.f. Series_Reversion(x - x^2/2 - x^3/3).

The programs for A258902, there is no canonical definition to state claims against.
-/

/-! ## A258902.P3371947975733135321

`A244567((n+1)^n-(n-1))`
-/

namespace A258902.P3371947975733135321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244567 (((n + 1) ^ n : ℤ) - ((n : ℤ) - 1)).toNat

end

end A258902.P3371947975733135321

/-!
# A258903: E.g.f.: 2 - exp(2) + Sum_{n>=1} 2^n * exp(3*x^n) / n!.

The programs for A258903, there is no canonical definition to state claims against.
-/

/-! ## A258903.P8090235933853568918

`∏{p}[A073852(A096260(n)), #]`
-/

namespace A258903.P8090235933853568918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073852 (A096260 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A258903.P8090235933853568918

/-!
# A258904: Number of (n+2)X(2+2) 0..1 arrays with every 3X3 subblock diagonal median plus antidiagonal median nondecreasing horizontally and vertically.

The programs for A258904, there is no canonical definition to state claims against.
-/

/-! ## A258904.P2534562301782510088

`A258910(∑[n+1]+2)`
-/

namespace A258904.P2534562301782510088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A258904.P2534562301782510088

/-! ## A258904.P16472781161250154636

`record[A010054(n)*A258910(n+2)]`
-/

namespace A258904.P16472781161250154636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A258910 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258904.P16472781161250154636

/-! ## A258904.P2038134818437025003

`record[A258910(A198455(n+1))]`
-/

namespace A258904.P2038134818437025003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (A198455 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258904.P2038134818437025003

/-! ## A258904.P11905444471924069290

`record[A258910(A333530(n+1))]`
-/

namespace A258904.P11905444471924069290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (A333530 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258904.P11905444471924069290

/-! ## A258904.P11484244216212601702

`record[A258910(record[A316669(n+2)])]`
-/

namespace A258904.P11484244216212601702
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316669 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258904.P11484244216212601702

/-!
# A258905: Number of (n+2)X(3+2) 0..1 arrays with every 3X3 subblock diagonal median plus antidiagonal median nondecreasing horizontally and vertically.

The programs for A258905, there is no canonical definition to state claims against.
-/

/-! ## A258905.P4739312740234905634

`A258910(∑[n+2]+4)`
-/

namespace A258905.P4739312740234905634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A258905.P4739312740234905634

/-!
# A258906: Number of (n+2) X (4+2) 0..1 arrays with every 3 X 3 subblock diagonal median plus antidiagonal median nondecreasing horizontally and vertically.

The programs for A258906, there is no canonical definition to state claims against.
-/

/-! ## A258906.P17222815295270022261

`A258910(A374004(n+1))`
-/

namespace A258906.P17222815295270022261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (A374004 (n + 1)).toNat

end

end A258906.P17222815295270022261

/-! ## A258906.P7702096526716998831

`A258910(A141214(n+1))`
-/

namespace A258906.P7702096526716998831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (A141214 (n + 1)).toNat

end

end A258906.P7702096526716998831

/-!
# A258907: Number of (n+2)X(5+2) 0..1 arrays with every 3X3 subblock diagonal median plus antidiagonal median nondecreasing horizontally and vertically.

The programs for A258907, there is no canonical definition to state claims against.
-/

/-! ## A258907.P4807302625786202963

`A258910(A374005(n+1))`
-/

namespace A258907.P4807302625786202963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (A374005 (n + 1)).toNat

end

end A258907.P4807302625786202963

/-!
# A258908: Number of (n+2)X(6+2) 0..1 arrays with every 3X3 subblock diagonal median plus antidiagonal median nondecreasing horizontally and vertically.

The programs for A258908, there is no canonical definition to state claims against.
-/

/-! ## A258908.P876004171277440612

`A258910(A374007(n+1))`
-/

namespace A258908.P876004171277440612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (A374007 (n + 1)).toNat

end

end A258908.P876004171277440612

/-!
# A258909: Number of (n+2)X(7+2) 0..1 arrays with every 3X3 subblock diagonal median plus antidiagonal median nondecreasing horizontally and vertically.

The programs for A258909, there is no canonical definition to state claims against.
-/

/-! ## A258909.P5594765459934528731

`A258910(A374008(n+1))`
-/

namespace A258909.P5594765459934528731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258910 (A374008 (n + 1)).toNat

end

end A258909.P5594765459934528731

/-!
# A258911: a(1)=a(2)=1, a(n) = ceiling(Pi*a(n-1) - a(n-2)), n>2.

The programs for A258911, the canonical program `A258911.P5888538456929254349` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258911 has offset 1).

The definition of A258911 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 226 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258911.P5888538456929254349

`ceil(π*a(n-1)-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258911

/-- `ceil(π*a(n-1)-a(n-2))` -/
def P5888538456929254349.Spec : Prop :=
  ∀ n, P5888538456929254349.a n = A258911 (n + 1)

theorem P5888538456929254349.correct : P5888538456929254349.Spec := by
  intro n
  simp only [A258911, Nat.add_sub_cancel]

end A258911

/-! ## A258911.P927752634114529281

`A121381(a(n-1))-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A258911.P927752634114529281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A121381 (a (n - 1)).toNat - a (n - 2)

end

end A258911.P927752634114529281

namespace A258911

/-- `A121381(a(n-1))-a(n-2)` -/
def P927752634114529281.Spec : Prop :=
  ∀ n, P927752634114529281.a n = A258911 (n + 1)

end A258911

/-! ## A258911.P17865698499213960422

`A343609(11*A318905(n+9))`
-/

namespace A258911.P17865698499213960422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343609 (11 * A318905 (n + 9)).toNat

end

end A258911.P17865698499213960422

namespace A258911

/-- `A343609(11*A318905(n+9))` -/
def P17865698499213960422.Spec : Prop :=
  ∀ n, P17865698499213960422.a n = A258911 (n + 1)

end A258911

/-! ## A258911.P2506131861513046547

`A054899(A268261(∑[n+2])-2*n²+4)`
-/

namespace A258911.P2506131861513046547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054899 (A268261 (∑ j ∈ Finset.range (n + 1), f1 j) - (2 * n ^ 2 : ℤ) + 4).toNat

end

end A258911.P2506131861513046547

namespace A258911

/-- `A054899(A268261(∑[n+2])-2*n²+4)` -/
def P2506131861513046547.Spec : Prop :=
  ∀ n, P2506131861513046547.a n = A258911 (n + 1)

end A258911

/-!
# A258913: a(n) is the sum of all numbers k for which sigma(k) = n.

The programs for A258913, there is no canonical definition to state claims against.
-/

/-! ## A258913.P967267386983084150

`∑{d}[n+1, A008683(#)*A378913((n+1)/#)]`
-/

namespace A258913.P967267386983084150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A378913 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A258913.P967267386983084150

/-! ## A258913.P3105500298917560623

`A196904(A301331(n))*A240667(n+1)`
-/

namespace A258913.P3105500298917560623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196904 (A301331 n).toNat * A240667 (n + 1)

end

end A258913.P3105500298917560623

/-! ## A258913.P14103341879109681350

`A299762(A101318(n+1))`
-/

namespace A258913.P14103341879109681350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299762 (A101318 (n + 1)).toNat

end

end A258913.P14103341879109681350

/-!
# A258914: Numbers k such that A258913(k) > k.

The programs for A258914, there is no canonical definition to state claims against.
-/

/-! ## A258914.P1968055713939121459

`lt[n+1, A258913(n+1)]+1`
-/

namespace A258914.P1968055713939121459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258913 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A258914.P1968055713939121459

/-! ## A258914.P14993207767138553263

`lt[n+1, A258913(A028310(n))]`
-/

namespace A258914.P14993207767138553263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258913 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A258914.P14993207767138553263

/-! ## A258914.P2574638154976907108

`A020725(lt[n+1, A258913(n+1)])`
-/

namespace A258914.P2574638154976907108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258913 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A258914.P2574638154976907108

/-! ## A258914.P4753300340249977863

`record[A159886(n+1)%A258913(A159886(n+1))]`
-/

namespace A258914.P4753300340249977863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A159886 (n + 1)) (A258913 (A159886 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258914.P4753300340249977863

/-! ## A258914.P15299848511152222795

`lt[A065033(2*n), A258913(A065033(2*n))]`
-/

namespace A258914.P15299848511152222795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258913 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A258914.P15299848511152222795

/-!
# A258915: The number of n-digit near-repdigit primes (A164937).

The programs for A258915, there is no canonical definition to state claims against.
-/

/-! ## A258915.P3823825056448825158

`A157928(n)*A385280(n+1)`
-/

namespace A258915.P3823825056448825158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n * A385280 (n + 1)

end

end A258915.P3823825056448825158

/-! ## A258915.P17223207454722882880

`A385280(n+1)%A000144(n)`
-/

namespace A258915.P17223207454722882880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A385280 (n + 1)) (A000144 n)

end

end A258915.P17223207454722882880

/-! ## A258915.P17321552241510487052

`and(A134824(n), A385280(n+1))`
-/

namespace A258915.P17321552241510487052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A134824 n) (A385280 (n + 1))

end

end A258915.P17321552241510487052

/-! ## A258915.P17302840264881365852

`A057427(A003415(n))*A385280(n+1)`
-/

namespace A258915.P17302840264881365852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A003415 n).toNat * A385280 (n + 1)

end

end A258915.P17302840264881365852

/-! ## A258915.P7554870290142544548

`A057427(A234361(3*(n+1)))*A385280(n+1)`
-/

namespace A258915.P7554870290142544548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A234361 (3 * (n + 1))).toNat * A385280 (n + 1)

end

end A258915.P7554870290142544548

/-! ## A258915.P8467809572527610781

`and(A198693(n), A385280(n+1))`
-/

namespace A258915.P8467809572527610781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198693 n) (A385280 (n + 1))

end

end A258915.P8467809572527610781

/-! ## A258915.P3022535884049131756

`and(A198695(n), A385280(n+1))`
-/

namespace A258915.P3022535884049131756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198695 n) (A385280 (n + 1))

end

end A258915.P3022535884049131756

/-!
# A258916: n*a(n+1) = (2*n^2+2*n+1)*a(n)+(n+1)*a(n-1); a(0)=1, a(1)=0.

The programs for A258916, the canonical program `A258916.P12146902241456680086` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258916 has offset 0).

The definition of A258916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A258916.P12146902241456680086

`((2*n²-2*n+1)*a(n-1)+n*a(n-2))/(n-1)` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258916

/-- `((2*n²-2*n+1)*a(n-1)+n*a(n-2))/(n-1)` -/
def P12146902241456680086.Spec : Prop :=
  ∀ n, P12146902241456680086.a n = (A258916 n : ℚ)

end A258916

/-! ## A258916.P13862289937376690086

`xor(A029578(A002110(n)), A280580(n))`
-/

namespace A258916.P13862289937376690086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A029578 (A002110 n).toNat) (A280580 n)

end

end A258916.P13862289937376690086

namespace A258916

/-- `xor(A029578(A002110(n)), A280580(n))` -/
def P13862289937376690086.Spec : Prop :=
  ∀ n, P13862289937376690086.a n = A258916 n

end A258916

/-!
# A258917: McKay-Thompson series of class 3A for the Monster group with a(0) = -66.

The programs for A258917, there is no canonical definition to state claims against.
-/

/-! ## A258917.P2787961416390064560

`∑{#}[n, A007260(#)*A007260(n-#)]`
-/

namespace A258917.P2787961416390064560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A007260 k * A007260 (n - k)

end

end A258917.P2787961416390064560

/-!
# A258918: Number of (n+2) X (1+2) 0..1 arrays with no 3 x 3 subblock diagonal sum equal to the antidiagonal sum or central row sum equal to the central column sum.

The programs for A258918, there is no canonical definition to state claims against.
-/

/-! ## A258918.P6340368081607754675

`A258921(1+∑[n])`
-/

namespace A258918.P6340368081607754675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258921 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A258918.P6340368081607754675

/-! ## A258918.P16537003982914142441

`record[A258921(1+n)]`
-/

namespace A258918.P16537003982914142441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258921 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258918.P16537003982914142441

/-!
# A258919: Number of (n+2)X(2+2) 0..1 arrays with no 3x3 subblock diagonal sum equal to the antidiagonal sum or central row sum equal to the central column sum.

The programs for A258919, there is no canonical definition to state claims against.
-/

/-! ## A258919.P14986446240756139247

`A258921(∑[n+1]+2)`
-/

namespace A258919.P14986446240756139247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258921 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A258919.P14986446240756139247

/-!
# A258920: Number of (n+2) X (3+2) 0..1 arrays with no 3 x 3 subblock diagonal sum equal to the antidiagonal sum or central row sum equal to the central column sum.

The programs for A258920, there is no canonical definition to state claims against.
-/

/-! ## A258920.P3170711670476188026

`A258921(A167614(n+1))`
-/

namespace A258920.P3170711670476188026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258921 (A167614 (n + 1)).toNat

end

end A258920.P3170711670476188026

/-! ## A258920.P808501851458966899

`A258921(∑[n+3]+1)`
-/

namespace A258920.P808501851458966899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258921 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A258920.P808501851458966899

/-!
# A258922: E.g.f. satisfies A(x) = 1/(3 - 2*exp(x*A(x))).

The programs for A258922, there is no canonical definition to state claims against.
-/

/-! ## A258922.P483973823674457414

`A259063(n+1)/(n+1)`
-/

namespace A258922.P483973823674457414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259063 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A258922.P483973823674457414

/-!
# A258923: E.g.f. satisfies A(x) = 1/(4 - 3*exp(x*A(x))).

The programs for A258923, there is no canonical definition to state claims against.
-/

/-! ## A258923.P5277891321420684314

`A259064(n+1)/(n+1)`
-/

namespace A258923.P5277891321420684314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259064 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A258923.P5277891321420684314

/-!
# A258929: a(n) is the unique even-valued residue modulo 5^n of a number m such that m^2+1 is divisible by 5^n.

The programs for A258929, there is no canonical definition to state claims against.
-/

/-! ## A258929.P12812535871383844018

`A000351(n+1)-A259266(n+1)`
-/

namespace A258929.P12812535871383844018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 (n + 1) - A259266 (n + 1)

end

end A258929.P12812535871383844018

/-! ## A258929.P5102645111129861587

`A048898(n+1)+A048899(n+1)-A259266(n+1)`
-/

namespace A258929.P5102645111129861587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048898 (n + 1) + (A048899 (n + 1) - A259266 (n + 1))

end

end A258929.P5102645111129861587

/-!
# A258932: Numbers k such that 10^k + 103 is prime.

The programs for A258932, there is no canonical definition to state claims against.
-/

/-! ## A258932.P15451476010113875319

`∑[gcd(A193352(n+1), A218868(n+1))]`
-/

namespace A258932.P15451476010113875319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A193352 (n + 1)) (A218868 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A258932.P15451476010113875319

/-! ## A258932.P12257705328223271653

`eq[A214685(A302081(n+1)), A214713(n+1)]`
-/

namespace A258932.P12257705328223271653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214685 (A302081 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214713 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A258932.P12257705328223271653

/-! ## A258932.P15375464300224108617

`eq[A050370(n+5), A182134(A302939(n+1))]`
-/

namespace A258932.P15375464300224108617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050370 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182134 (A302939 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A258932.P15375464300224108617

/-! ## A258932.P3806384807590747520

`lt[A240046(n+1), A014486(A001222(n+5))]`
-/

namespace A258932.P3806384807590747520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014486 (A001222 (n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A258932.P3806384807590747520

/-! ## A258932.P8214685046951243617

`eq[A026836(A100818(n+1)), A037801(2*(n+1))]`
-/

namespace A258932.P8214685046951243617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026836 (A100818 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037801 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A258932.P8214685046951243617

/-!
# A258934: Half the difference between the 2n-th prime and the n-th prime, starting from n=2.

The programs for A258934, the canonical program `A258934.P655756384477978096` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258934 has offset 2).

The definition of A258934 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A258934.P655756384477978096

`A072473(n+2)/2`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A258934

/-- `A072473(n+2)/2` -/
def P655756384477978096.Spec : Prop :=
  ∀ n, P655756384477978096.a n = (A258934 (n + 2) : ℚ)

end A258934

/-! ## A258934.P11474950708001353335

`(A000040(2*(n+2))-A000040(n+2))/2`
-/

namespace A258934.P11474950708001353335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (2 * (n + 2)) - A000040 (n + 2) : ℚ) / 2

end

end A258934.P11474950708001353335

namespace A258934

/-- `(A000040(2*(n+2))-A000040(n+2))/2` -/
def P11474950708001353335.Spec : Prop :=
  ∀ n, P11474950708001353335.a n = (A258934 (n + 2) : ℚ)

end A258934

/-! ## A258934.P8899308222743734036

`A087461(n+2)-A065091(n+1)`
-/

namespace A258934.P8899308222743734036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087461 (n + 2) - A065091 (n + 1)

end

end A258934.P8899308222743734036

namespace A258934

/-- `A087461(n+2)-A065091(n+1)` -/
def P8899308222743734036.Spec : Prop :=
  ∀ n, P8899308222743734036.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P5032187081072543451

`A087461(n+2)-A000040(n+2)`
-/

namespace A258934.P5032187081072543451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087461 (n + 2) - A000040 (n + 2)

end

end A258934.P5032187081072543451

namespace A258934

/-- `A087461(n+2)-A000040(n+2)` -/
def P5032187081072543451.Spec : Prop :=
  ∀ n, P5032187081072543451.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P4532614377414666341

`A087461(n+2)-A006005(n+2)`
-/

namespace A258934.P4532614377414666341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087461 (n + 2) - A006005 (n + 2)

end

end A258934.P4532614377414666341

namespace A258934

/-- `A087461(n+2)-A006005(n+2)` -/
def P4532614377414666341.Spec : Prop :=
  ∀ n, P4532614377414666341.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P3198678892285330057

`A031215(n+2)-A087461(n+2)`
-/

namespace A258934.P3198678892285330057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 2) - A087461 (n + 2)

end

end A258934.P3198678892285330057

namespace A258934

/-- `A031215(n+2)-A087461(n+2)` -/
def P3198678892285330057.Spec : Prop :=
  ∀ n, P3198678892285330057.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P16142395455070180441

`(A066066(n+2)+A000040(n+2))/2`
-/

namespace A258934.P16142395455070180441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066066 (n + 2) + A000040 (n + 2) : ℚ) / 2

end

end A258934.P16142395455070180441

namespace A258934

/-- `(A066066(n+2)+A000040(n+2))/2` -/
def P16142395455070180441.Spec : Prop :=
  ∀ n, P16142395455070180441.a n = (A258934 (n + 2) : ℚ)

end A258934

/-! ## A258934.P3994267861156755440

`(A031215(n+2)-A000040(n+2))/2`
-/

namespace A258934.P3994267861156755440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031215 (n + 2) - A000040 (n + 2) : ℚ) / 2

end

end A258934.P3994267861156755440

namespace A258934

/-- `(A031215(n+2)-A000040(n+2))/2` -/
def P3994267861156755440.Spec : Prop :=
  ∀ n, P3994267861156755440.a n = (A258934 (n + 2) : ℚ)

end A258934

/-! ## A258934.P2357644404027113064

`A092390(n+2)/2-A000040(n+2)`
-/

namespace A258934.P2357644404027113064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092390 (n + 2) : ℚ) / 2 - (A000040 (n + 2) : ℚ)

end

end A258934.P2357644404027113064

namespace A258934

/-- `A092390(n+2)/2-A000040(n+2)` -/
def P2357644404027113064.Spec : Prop :=
  ∀ n, P2357644404027113064.a n = (A258934 (n + 2) : ℚ)

end A258934

/-! ## A258934.P9185349127616165329

`(A116368(n+2)-A001043(n+2))/2`
-/

namespace A258934.P9185349127616165329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116368 (n + 2) - A001043 (n + 2) : ℚ) / 2

end

end A258934.P9185349127616165329

namespace A258934

/-- `(A116368(n+2)-A001043(n+2))/2` -/
def P9185349127616165329.Spec : Prop :=
  ∀ n, P9185349127616165329.a n = (A258934 (n + 2) : ℚ)

end A258934

/-! ## A258934.P722557713451951054

`(A092390(n+2)-A100484(n+2))/2`
-/

namespace A258934.P722557713451951054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092390 (n + 2) - A100484 (n + 2) : ℚ) / 2

end

end A258934.P722557713451951054

namespace A258934

/-- `(A092390(n+2)-A100484(n+2))/2` -/
def P722557713451951054.Spec : Prop :=
  ∀ n, P722557713451951054.a n = (A258934 (n + 2) : ℚ)

end A258934

/-! ## A258934.P2641885198521862988

`A066066(n+2)+A087461(n+2)-A072473(n+2)`
-/

namespace A258934.P2641885198521862988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066066 (n + 2) + (A087461 (n + 2) - A072473 (n + 2))

end

end A258934.P2641885198521862988

namespace A258934

/-- `A066066(n+2)+A087461(n+2)-A072473(n+2)` -/
def P2641885198521862988.Spec : Prop :=
  ∀ n, P2641885198521862988.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P720834033699726839

`A272042(n+2)-(A087461(n+2)+A072473(n+2))`
-/

namespace A258934.P720834033699726839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272042 (n + 2) - (A087461 (n + 2) + A072473 (n + 2))

end

end A258934.P720834033699726839

namespace A258934

/-- `A272042(n+2)-(A087461(n+2)+A072473(n+2))` -/
def P720834033699726839.Spec : Prop :=
  ∀ n, P720834033699726839.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P16557542702287502790

`A005097(2*n+3)-A005097(n+1)`
-/

namespace A258934.P16557542702287502790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (2 * n + 3) - A005097 (n + 1)

end

end A258934.P16557542702287502790

namespace A258934

/-- `A005097(2*n+3)-A005097(n+1)` -/
def P16557542702287502790.Spec : Prop :=
  ∀ n, P16557542702287502790.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P11466293381445110960

`A006254(2*n+3)-A006254(n+1)`
-/

namespace A258934.P11466293381445110960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (2 * n + 3) - A006254 (n + 1)

end

end A258934.P11466293381445110960

namespace A258934

/-- `A006254(2*n+3)-A006254(n+1)` -/
def P11466293381445110960.Spec : Prop :=
  ∀ n, P11466293381445110960.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P7153391053939444728

`A067076(2*n+3)-A067076(n+1)`
-/

namespace A258934.P7153391053939444728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (2 * n + 3) - A067076 (n + 1)

end

end A258934.P7153391053939444728

namespace A258934

/-- `A067076(2*n+3)-A067076(n+1)` -/
def P7153391053939444728.Spec : Prop :=
  ∀ n, P7153391053939444728.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P10093614265864409496

`A089192(2*n+3)-A089192(n+1)`
-/

namespace A258934.P10093614265864409496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089192 (2 * n + 3) - A089192 (n + 1)

end

end A258934.P10093614265864409496

namespace A258934

/-- `A089192(2*n+3)-A089192(n+1)` -/
def P10093614265864409496.Spec : Prop :=
  ∀ n, P10093614265864409496.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P4855661426674407679

`A089253(2*n+3)-A089253(n+1)`
-/

namespace A258934.P4855661426674407679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089253 (2 * n + 3) - A089253 (n + 1)

end

end A258934.P4855661426674407679

namespace A258934

/-- `A089253(2*n+3)-A089253(n+1)` -/
def P4855661426674407679.Spec : Prop :=
  ∀ n, P4855661426674407679.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P11678480147898626977

`A097069(2*n+3)-A097069(n+1)`
-/

namespace A258934.P11678480147898626977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097069 (2 * n + 3) - A097069 (n + 1)

end

end A258934.P11678480147898626977

namespace A258934

/-- `A097069(2*n+3)-A097069(n+1)` -/
def P11678480147898626977.Spec : Prop :=
  ∀ n, P11678480147898626977.a n = A258934 (n + 2)

end A258934

/-! ## A258934.P7614172770696297090

`A097338(2*n+3)-A097338(n+1)`
-/

namespace A258934.P7614172770696297090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097338 (2 * n + 3) - A097338 (n + 1)

end

end A258934.P7614172770696297090

namespace A258934

/-- `A097338(2*n+3)-A097338(n+1)` -/
def P7614172770696297090.Spec : Prop :=
  ∀ n, P7614172770696297090.a n = A258934 (n + 2)

end A258934

/-!
# A258935: Independence number of Keller graphs.

The programs for A258935, the canonical program `A258935.P7755595989331626841` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258935 has offset 1).

The definition of A258935 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A258935.P7755595989331626841

`ogf((4-3x-2x^2)/(1-2x))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258935

/-- `ogf((4-3x-2x^2)/(1-2x))` -/
def P7755595989331626841.Spec : Prop :=
  ∀ n, P7755595989331626841.a n = A258935 (n + 1)

theorem P7755595989331626841.correct : P7755595989331626841.Spec := by
  intro n
  simp only [A258935, Nat.add_sub_cancel]

end A258935

/-! ## A258935.P4275544967526542938

`record[4*T(n-1,k)]` with `a(0)=4, a(1)=5, a(2)=1, a(3)=2`
-/

namespace A258935.P4275544967526542938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 5, 1, 2] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258935.P4275544967526542938

namespace A258935

/-- `record[4*T(n-1,k)]` -/
def P4275544967526542938.Spec : Prop :=
  ∀ n, (P4275544967526542938.a n : ℤ) = A258935 (n + 1)

end A258935

/-! ## A258935.P9336899814763210604

`2*a(n-1)` with `a(0)=4, a(1)=5, a(2)=8`
-/

namespace A258935.P9336899814763210604
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 5, 8] fun n a =>
  2 * a (n - 1)

end

end A258935.P9336899814763210604

namespace A258935

/-- `2*a(n-1)` -/
def P9336899814763210604.Spec : Prop :=
  ∀ n, (P9336899814763210604.a n : ℤ) = A258935 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9336899814763210604.correct : P9336899814763210604.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A258935, Nat.add_sub_cancel, A258935.P9336899814763210604.a, A258935.P7755595989331626841.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A258935

/-! ## A258935.P8077677575289922069

`record[char[1]+lcm(4, 2^n)]`
-/

namespace A258935.P8077677575289922069
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + Nat.lcm 4 (2 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258935.P8077677575289922069

namespace A258935

/-- `record[char[1]+lcm(4, 2^n)]` -/
def P8077677575289922069.Spec : Prop :=
  ∀ n, (P8077677575289922069.a n : ℤ) = A258935 (n + 1)

end A258935

/-! ## A258935.P4556166239770443080

`round(acot(n)+2^(n+1))`
-/

namespace A258935.P4556166239770443080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (2 ^ (n + 1) : ℝ))

end

end A258935.P4556166239770443080

namespace A258935

/-- `round(acot(n)+2^(n+1))` -/
def P4556166239770443080.Spec : Prop :=
  ∀ n, P4556166239770443080.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P13725897130032185312

`a(n-1)+2^n` with `a(0)=4, a(1)=5, a(2)=8`
-/

namespace A258935.P13725897130032185312
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 5, 8] fun n a =>
  a (n - 1) + 2 ^ n

end

end A258935.P13725897130032185312

namespace A258935

/-- `a(n-1)+2^n` -/
def P13725897130032185312.Spec : Prop :=
  ∀ n, (P13725897130032185312.a n : ℤ) = A258935 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13725897130032185312.correct : P13725897130032185312.Spec := by
  sequence_tactic Tactics.keepers_merged [A258935] [A258935.P13725897130032185312.a, A258935.P7755595989331626841.a] []

end A258935

/-! ## A258935.P2757633241681833326

`C(2, n+1)+2^(n+1)`
-/

namespace A258935.P2757633241681833326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 1) + 2 ^ (n + 1)

end

end A258935.P2757633241681833326

namespace A258935

/-- `C(2, n+1)+2^(n+1)` -/
def P2757633241681833326.Spec : Prop :=
  ∀ n, (P2757633241681833326.a n : ℤ) = A258935 (n + 1)

end A258935

/-! ## A258935.P1768904847908801946

`floor(2/(n+1))+2^(n+1)`
-/

namespace A258935.P1768904847908801946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / (n + 1 : ℚ)⌋ + (2 ^ (n + 1) : ℤ)

end

end A258935.P1768904847908801946

namespace A258935

/-- `floor(2/(n+1))+2^(n+1)` -/
def P1768904847908801946.Spec : Prop :=
  ∀ n, P1768904847908801946.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P2201418960873824456

`record[lcm(2^(n-1), a(n-1))]` with `a(0)=4, a(1)=5, a(2)=1`
-/

namespace A258935.P2201418960873824456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 5, 1] fun n f1 =>
  Int.lcm (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) (f1 (n - 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258935.P2201418960873824456

namespace A258935

/-- `record[lcm(2^(n-1), a(n-1))]` -/
def P2201418960873824456.Spec : Prop :=
  ∀ n, (P2201418960873824456.a n : ℤ) = A258935 (n + 1)

end A258935

/-! ## A258935.P4540093962565454435

`floor(a(n-1)+floor(a(n-1)))` with `a(0)=4, a(1)=5, a(2)=8`

`floor` is left out, it is the identity on integers.
-/

namespace A258935.P4540093962565454435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 5, 8] fun n a =>
  a (n - 1) + a (n - 1)

end

end A258935.P4540093962565454435

namespace A258935

/-- `floor(a(n-1)+floor(a(n-1)))` -/
def P4540093962565454435.Spec : Prop :=
  ∀ n, (P4540093962565454435.a n : ℤ) = A258935 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4540093962565454435.correct : P4540093962565454435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A258935, Nat.add_sub_cancel, A258935.P4540093962565454435.a, A258935.P7755595989331626841.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A258935

/-! ## A258935.P12492947459157760709

`record[A239678(n)+1]`
-/

namespace A258935.P12492947459157760709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239678 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258935.P12492947459157760709

namespace A258935

/-- `record[A239678(n)+1]` -/
def P12492947459157760709.Spec : Prop :=
  ∀ n, P12492947459157760709.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P3058371343488191599

`(char[1]+4)*A011782(n)`
-/

namespace A258935.P3058371343488191599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0) + 4 : ℕ) : ℤ) * A011782 n

end

end A258935.P3058371343488191599

namespace A258935

/-- `(char[1]+4)*A011782(n)` -/
def P3058371343488191599.Spec : Prop :=
  ∀ n, P3058371343488191599.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P12648671407162514402

`round(A000079(n+1)+acot(n))`
-/

namespace A258935.P12648671407162514402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000079 (n + 1) : ℝ) + SequenceMachineLib.acot (n : ℝ))

end

end A258935.P12648671407162514402

namespace A258935

/-- `round(A000079(n+1)+acot(n))` -/
def P12648671407162514402.Spec : Prop :=
  ∀ n, P12648671407162514402.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P9185605936668137726

`round(A135530(2*n)+acot(n))`
-/

namespace A258935.P9185605936668137726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A135530 (2 * n) : ℝ) + SequenceMachineLib.acot (n : ℝ))

end

end A258935.P9185605936668137726

namespace A258935

/-- `round(A135530(2*n)+acot(n))` -/
def P9185605936668137726.Spec : Prop :=
  ∀ n, P9185605936668137726.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P16008086892752724622

`record[lcm(a(n-1), A117575(n+1))]` with `a(0)=4, a(1)=5, a(2)=1`
-/

namespace A258935.P16008086892752724622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 5, 1] fun n f1 =>
  Int.lcm (f1 (n - 1) : ℤ) (A117575 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258935.P16008086892752724622

namespace A258935

/-- `record[lcm(a(n-1), A117575(n+1))]` -/
def P16008086892752724622.Spec : Prop :=
  ∀ n, (P16008086892752724622.a n : ℤ) = A258935 (n + 1)

end A258935

/-! ## A258935.P16996128584491014274

`A029749(A402293(n+1))`
-/

namespace A258935.P16996128584491014274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 (A402293 (n + 1)).toNat

end

end A258935.P16996128584491014274

namespace A258935

/-- `A029749(A402293(n+1))` -/
def P16996128584491014274.Spec : Prop :=
  ∀ n, P16996128584491014274.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P12705836050855632360

`A228305(A004278(n+2))`
-/

namespace A258935.P12705836050855632360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228305 (A004278 (n + 2)).toNat

end

end A258935.P12705836050855632360

namespace A258935

/-- `A228305(A004278(n+2))` -/
def P12705836050855632360.Spec : Prop :=
  ∀ n, P12705836050855632360.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P17420803376251616548

`A200947(A175787(n+2))`
-/

namespace A258935.P17420803376251616548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200947 (A175787 (n + 2)).toNat

end

end A258935.P17420803376251616548

namespace A258935

/-- `A200947(A175787(n+2))` -/
def P17420803376251616548.Spec : Prop :=
  ∀ n, P17420803376251616548.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P14518281612143362941

`A054977(n)*A240951(n+2)`
-/

namespace A258935.P14518281612143362941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A240951 (n + 2)

end

end A258935.P14518281612143362941

namespace A258935

/-- `A054977(n)*A240951(n+2)` -/
def P14518281612143362941.Spec : Prop :=
  ∀ n, P14518281612143362941.a n = A258935 (n + 1)

end A258935

/-! ## A258935.P12504156242914321995

`∩[A051916(n+1), A160967(n)]`
-/

namespace A258935.P12504156242914321995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160967 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258935.P12504156242914321995

namespace A258935

/-- `∩[A051916(n+1), A160967(n)]` -/
def P12504156242914321995.Spec : Prop :=
  ∀ n, (P12504156242914321995.a n : ℤ) = A258935 (n + 1)

end A258935

/-!
# A258937: Define f_i as the i-th iterate of A260187. a(n) is the least prime for which f_i(a(n)) is prime for all i such that 0 <= i < n and f_n(a(n)) is not prime.

The programs for A258937, there is no canonical definition to state claims against.
-/

/-! ## A258937.P10069652361224369458

`A151800(∑[A038710(n+1)]-2)`
-/

namespace A258937.P10069652361224369458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038710 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (∑ j ∈ Finset.range (n + 1), f1 j - 2).toNat

end

end A258937.P10069652361224369458

/-!
# A258938: Index of the Lucas numbers in A258740.

The programs for A258938, the canonical program `A258938.P11786850421693522442` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258938 has offset 1).

The definition of A258938 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 228 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258938.P11786850421693522442

`lt[n², n*A139374(n)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A258938

/-- `lt[n², n*A139374(n)]` -/
def P11786850421693522442.Spec : Prop :=
  ∀ n, (P11786850421693522442.a n : ℤ) = A258938 (n + 1)

theorem P11786850421693522442.correct : P11786850421693522442.Spec := by
  intro n
  simp only [A258938, Nat.add_sub_cancel]

end A258938

/-! ## A258938.P9305973317025708452

`record[(n+2)%A139374(n+2)]`
-/

namespace A258938.P9305973317025708452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 2 : ℤ) (A139374 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258938.P9305973317025708452

namespace A258938

/-- `record[(n+2)%A139374(n+2)]` -/
def P9305973317025708452.Spec : Prop :=
  ∀ n, P9305973317025708452.a n = A258938 (n + 1)

end A258938

/-! ## A258938.P2381230924919757691

`lt[n+1, A139374(n+1)]+1`
-/

namespace A258938.P2381230924919757691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139374 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A258938.P2381230924919757691

namespace A258938

/-- `lt[n+1, A139374(n+1)]+1` -/
def P2381230924919757691.Spec : Prop :=
  ∀ n, (P2381230924919757691.a n : ℤ) = A258938 (n + 1)

end A258938

/-! ## A258938.P12856691009548142512

`eq[n, A028310(n)%A139374(n)]`
-/

namespace A258938.P12856691009548142512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028310 n) (A139374 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A258938.P12856691009548142512

namespace A258938

/-- `eq[n, A028310(n)%A139374(n)]` -/
def P12856691009548142512.Spec : Prop :=
  ∀ n, (P12856691009548142512.a n : ℤ) = A258938 (n + 1)

end A258938

/-! ## A258938.P4510606800489294691

`lt[A028310(n), A139374(A028310(n))]`
-/

namespace A258938.P4510606800489294691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139374 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A258938.P4510606800489294691

namespace A258938

/-- `lt[A028310(n), A139374(A028310(n))]` -/
def P4510606800489294691.Spec : Prop :=
  ∀ n, (P4510606800489294691.a n : ℤ) = A258938 (n + 1)

end A258938

/-! ## A258938.P3734478599309760670

`lt[A233583(n+1), A139374(n)]`
-/

namespace A258938.P3734478599309760670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139374 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A258938.P3734478599309760670

namespace A258938

/-- `lt[A233583(n+1), A139374(n)]` -/
def P3734478599309760670.Spec : Prop :=
  ∀ n, (P3734478599309760670.a n : ℤ) = A258938 (n + 1)

end A258938

/-! ## A258938.P16132045198479177380

`lt[A127218(n), A127218(A139374(n))]`
-/

namespace A258938.P16132045198479177380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127218 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127218 (A139374 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A258938.P16132045198479177380

namespace A258938

/-- `lt[A127218(n), A127218(A139374(n))]` -/
def P16132045198479177380.Spec : Prop :=
  ∀ n, (P16132045198479177380.a n : ℤ) = A258938 (n + 1)

end A258938

/-!
# A258939: Expansion of f(-x^3, -x^5) * f(x^3, x^13) / (f(-x, -x^2) * f(-x^8, -x^16)) in powers of x where f(, ) is Ramanujan's general theta function.

The programs for A258939, there is no canonical definition to state claims against.
-/

/-! ## A258939.P20612313019983029

`-A029838(4*n+2)`
-/

namespace A258939.P20612313019983029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A029838 (4 * n + 2)

end

end A258939.P20612313019983029

/-! ## A258939.P8083705515540162930

`A036016(Δ[n²])`
-/

namespace A258939.P8083705515540162930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036016 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A258939.P8083705515540162930

/-! ## A258939.P16803678490044047288

`abs(A258741(Δ[n²]))`
-/

namespace A258939.P16803678490044047288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A258741 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A258939.P16803678490044047288

/-! ## A258939.P947995531996980940

`abs(record[-A258741(n)])`
-/

namespace A258939.P947995531996980940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A258741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A258939.P947995531996980940

/-! ## A258939.P12446940574690086846

`gcd(A000038(n), A258741(2*n+1))`
-/

namespace A258939.P12446940574690086846
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A258741 (2 * n + 1))

end

end A258939.P12446940574690086846

/-! ## A258939.P12539354642581058072

`lcm(A020985(n), A258741(2*n+1))`
-/

namespace A258939.P12539354642581058072
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A258741 (2 * n + 1))

end

end A258939.P12539354642581058072

/-! ## A258939.P10335468921331157081

`abs(record[-A029838(n)])`
-/

namespace A258939.P10335468921331157081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A029838 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A258939.P10335468921331157081

/-! ## A258939.P18056183713037561693

`abs(record[-A082303(n)])`
-/

namespace A258939.P18056183713037561693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A082303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A258939.P18056183713037561693

/-! ## A258939.P9688858482992404961

`A316384(4*n+2)`
-/

namespace A258939.P9688858482992404961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316384 (4 * n + 2)

end

end A258939.P9688858482992404961

/-! ## A258939.P10413508243972737673

`abs(A029838(2*(2*n+1)))`
-/

namespace A258939.P10413508243972737673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A029838 (2 * (2 * n + 1))|

end

end A258939.P10413508243972737673

/-!
# A258940: Expansion of f(-x^8) * f(-x^12) * f(-x^24) * f(-x^2, -x^6)^2 / (f(-x^2) * f(-x^3, -x^5) * f(-x^3, -x^21)) in powers of x where f() is a Ramanujan theta function and f(, ) is Ramanujan's general theta function.

The programs for A258940, the canonical program `A258940.P11937350195350445338` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258940 has offset 0).

The definition of A258940 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258940.P11937350195350445338

`(A128580(n)+A033762(n))/2`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A258940

/-- `(A128580(n)+A033762(n))/2` -/
def P11937350195350445338.Spec : Prop :=
  ∀ n, P11937350195350445338.a n = (A258940 n : ℚ)

end A258940

/-! ## A258940.P14327452741561704188

`A040001(A000537(n))-n%3`
-/

namespace A258940.P14327452741561704188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A000537 n).toNat - ((n % 3 : ℕ) : ℤ)

end

end A258940.P14327452741561704188

namespace A258940

/-- `A040001(A000537(n))-n%3` -/
def P14327452741561704188.Spec : Prop :=
  ∀ n, P14327452741561704188.a n = A258940 n

end A258940

/-! ## A258940.P12157559083312499740

`A040001(A000537(n))-A010872(n)`
-/

namespace A258940.P12157559083312499740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A000537 n).toNat - A010872 n

end

end A258940.P12157559083312499740

namespace A258940

/-- `A040001(A000537(n))-A010872(n)` -/
def P12157559083312499740.Spec : Prop :=
  ∀ n, P12157559083312499740.a n = A258940 n

end A258940

/-! ## A258940.P13317805225356197638

`A040001(A000217(n)²)-A010872(n)`
-/

namespace A258940.P13317805225356197638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A000217 n ^ 2).toNat - A010872 n

end

end A258940.P13317805225356197638

namespace A258940

/-- `A040001(A000217(n)²)-A010872(n)` -/
def P13317805225356197638.Spec : Prop :=
  ∀ n, P13317805225356197638.a n = A258940 n

end A258940

/-! ## A258940.P10484288877944762545

`Δ[A004525(n)-A005361(A122552(n))]`
-/

namespace A258940.P10484288877944762545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 n - A005361 (A122552 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A258940.P10484288877944762545

namespace A258940

/-- `Δ[A004525(n)-A005361(A122552(n))]` -/
def P10484288877944762545.Spec : Prop :=
  ∀ n, P10484288877944762545.a n = A258940 n

end A258940

/-!
# A258943: Exponential reversion of Fibonacci numbers A000045.

The programs for A258943, there is no canonical definition to state claims against.
-/

/-! ## A258943.P15849474460913637347

`A163280(A216247(n))*A225200(n+1)`
-/

namespace A258943.P15849474460913637347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163280 (A216247 n).toNat * A225200 (n + 1)

end

end A258943.P15849474460913637347

/-!
# A258946: Numbers that can be expressed using only the digits 0 and 1 in no more than three different bases.

The programs for A258946, there is no canonical definition to state claims against.
-/

/-! ## A258946.P8473178637803555031

`lt[1, C(4, A068953(1+n))]+1`
-/

namespace A258946.P8473178637803555031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (A068953 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A258946.P8473178637803555031

/-!
# A258948: a(1)=1, a(2)=2; for n>2, a(n) = (1/2)*a(n-1)*a(n-2) + a(n-1) + a(n-2).

The programs for A258948, the canonical program `A258948.P11763770172159746747` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258948 has offset 1).

The definition of A258948 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A258948.P11763770172159746747

`1/2*a(n-1)*a(n-2)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258948

/-- `1/2*a(n-1)*a(n-2)+a(n-1)+a(n-2)` -/
def P11763770172159746747.Spec : Prop :=
  ∀ n, P11763770172159746747.a n = (A258948 (n + 1) : ℚ)

end A258948

/-! ## A258948.P7739417381673058790

`a(n-1)+(a(n-1)/2+1)*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A258948.P7739417381673058790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (a (n - 1) / 2 + 1) * a (n - 2)

end

end A258948.P7739417381673058790

namespace A258948

/-- `a(n-1)+(a(n-1)/2+1)*a(n-2)` -/
def P7739417381673058790.Spec : Prop :=
  ∀ n, P7739417381673058790.a n = (A258948 (n + 1) : ℚ)

end A258948

/-! ## A258948.P10570387996798032179

`∏{e}[A003945(n), A254132(#)]`
-/

namespace A258948.P10570387996798032179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A254132 (Nat.factorization (f1 n).natAbs p)

end

end A258948.P10570387996798032179

namespace A258948

/-- `∏{e}[A003945(n), A254132(#)]` -/
def P10570387996798032179.Spec : Prop :=
  ∀ n, P10570387996798032179.a n = A258948 (n + 1)

end A258948

/-! ## A258948.P10882542177356512075

`∏{e}[A020699(n), A254132(#)]`
-/

namespace A258948.P10882542177356512075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A254132 (Nat.factorization (f1 n).natAbs p)

end

end A258948.P10882542177356512075

namespace A258948

/-- `∏{e}[A020699(n), A254132(#)]` -/
def P10882542177356512075.Spec : Prop :=
  ∀ n, P10882542177356512075.a n = A258948 (n + 1)

end A258948

/-! ## A258948.P15944914504839767607

`A265399(A001747(n+1))-A040000(n)`
-/

namespace A258948.P15944914504839767607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265399 (A001747 (n + 1)).toNat - A040000 n

end

end A258948.P15944914504839767607

namespace A258948

/-- `A265399(A001747(n+1))-A040000(n)` -/
def P15944914504839767607.Spec : Prop :=
  ∀ n, P15944914504839767607.a n = A258948 (n + 1)

end A258948

/-!
# A258949: Number of (n+3) X (n+3) 0..1 arrays with no 4 X 4 subblock diagonal sum not equal the antidiagonal sum.

The programs for A258949, there is no canonical definition to state claims against.
-/

/-! ## A258949.P2901550883113759645

`A258957(∑[4*n]+1)`
-/

namespace A258949.P2901550883113759645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A258949.P2901550883113759645

/-!
# A258950: Number of (n+3)X(1+3) 0..1 arrays with no 4x4 subblock diagonal sum not equal the antidiagonal sum.

The programs for A258950, there is no canonical definition to state claims against.
-/

/-! ## A258950.P8837562491492891938

`A258957(1+∑[n])`
-/

namespace A258950.P8837562491492891938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A258950.P8837562491492891938

/-! ## A258950.P2196506009748807842

`record[A258957(n+1)]`
-/

namespace A258950.P2196506009748807842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258950.P2196506009748807842

/-!
# A258951: Number of (n+3)X(2+3) 0..1 arrays with no 4x4 subblock diagonal sum not equal the antidiagonal sum.

The programs for A258951, there is no canonical definition to state claims against.
-/

/-! ## A258951.P11072100045441321028

`A258957(∑[n+1]+2)`
-/

namespace A258951.P11072100045441321028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A258951.P11072100045441321028

/-! ## A258951.P3793177799155966899

`record[gcd(A002262(n), A258957(n+2))]`
-/

namespace A258951.P3793177799155966899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A258957 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258951.P3793177799155966899

/-! ## A258951.P17546727569680225239

`record[gcd(A173787(n), A258957(n+3))]`
-/

namespace A258951.P17546727569680225239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A173787 n) (A258957 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258951.P17546727569680225239

/-!
# A258952: Number of (n+3)X(3+3) 0..1 arrays with no 4x4 subblock diagonal sum not equal the antidiagonal sum.

The programs for A258952, there is no canonical definition to state claims against.
-/

/-! ## A258952.P13683835605917564750

`A258957(A167614(n+1))`
-/

namespace A258952.P13683835605917564750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (A167614 (n + 1)).toNat

end

end A258952.P13683835605917564750

/-!
# A258953: Number of (n+3)X(4+3) 0..1 arrays with no 4x4 subblock diagonal sum not equal the antidiagonal sum.

The programs for A258953, there is no canonical definition to state claims against.
-/

/-! ## A258953.P5376028685801606935

`A258957(∑[n+3]+7)`
-/

namespace A258953.P5376028685801606935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A258953.P5376028685801606935

/-!
# A258954: Number of (n+3)X(5+3) 0..1 arrays with no 4x4 subblock diagonal sum not equal the antidiagonal sum.

The programs for A258954, there is no canonical definition to state claims against.
-/

/-! ## A258954.P8350521102181442048

`A258957(A374005(n+1))`
-/

namespace A258954.P8350521102181442048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (A374005 (n + 1)).toNat

end

end A258954.P8350521102181442048

/-!
# A258955: Number of (n+3)X(6+3) 0..1 arrays with no 4x4 subblock diagonal sum not equal the antidiagonal sum.

The programs for A258955, there is no canonical definition to state claims against.
-/

/-! ## A258955.P16045871994083172831

`A258957(A374007(n+1))`
-/

namespace A258955.P16045871994083172831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (A374007 (n + 1)).toNat

end

end A258955.P16045871994083172831

/-!
# A258956: Number of (n+3)X(7+3) 0..1 arrays with no 4x4 subblock diagonal sum not equal the antidiagonal sum.

The programs for A258956, there is no canonical definition to state claims against.
-/

/-! ## A258956.P13052322003852873952

`A258957(A374008(n+1))`
-/

namespace A258956.P13052322003852873952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258957 (A374008 (n + 1)).toNat

end

end A258956.P13052322003852873952

/-!
# A258958: Number of (n+2) X (n+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 0 and no antidiagonal sum 3 and no row sum 0 or 3 and no column sum 0 or 3.

The programs for A258958, the canonical program `A258958.P15911759464543257170` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258958 has offset 1).

The definition of A258958 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 649 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258958.P15911759464543257170

`ogf((66+344x+192x^2+312x^3+120x^4-682x^5-48x^6-38x^7-96x^8-102x^9)/(1-4x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258958

/-- `ogf((66+344x+192x^2+312x^3+120x^4-682x^5-48x^6-38x^7-96x^8-102x^9)/(1-4x^4))` -/
def P15911759464543257170.Spec : Prop :=
  ∀ n, P15911759464543257170.a n = A258958 (n + 1)

theorem P15911759464543257170.correct : P15911759464543257170.Spec := by
  intro n
  simp only [A258958, Nat.add_sub_cancel]

end A258958

/-! ## A258958.P16276033537833659065

`A258966(∑[4*n]+1)`
-/

namespace A258958.P16276033537833659065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A258958.P16276033537833659065

namespace A258958

/-- `A258966(∑[4*n]+1)` -/
def P16276033537833659065.Spec : Prop :=
  ∀ n, P16276033537833659065.a n = A258958 (n + 1)

end A258958

/-!
# A258959: Number of (n+2) X (1+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 0 and no antidiagonal sum 3 and no row sum 0 or 3 and no column sum 0 or 3.

The programs for A258959, the canonical program `A258959.P16336891497563917905` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258959 has offset 1).

The definition of A258959 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 411 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258959.P16336891497563917905

`ogf((66+224x+174x^2+4x^3+22x^4+22x^5-6x^7-2x^8)/(1+x-3x^2-3x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258959

/-- `ogf((66+224x+174x^2+4x^3+22x^4+22x^5-6x^7-2x^8)/(1+x-3x^2-3x^3))` -/
def P16336891497563917905.Spec : Prop :=
  ∀ n, P16336891497563917905.a n = A258959 (n + 1)

theorem P16336891497563917905.correct : P16336891497563917905.Spec := by
  intro n
  simp only [A258959, Nat.add_sub_cancel]

end A258959

/-! ## A258959.P3595390061985499794

`A258966(1+∑[n])`
-/

namespace A258959.P3595390061985499794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A258959.P3595390061985499794

namespace A258959

/-- `A258966(1+∑[n])` -/
def P3595390061985499794.Spec : Prop :=
  ∀ n, P3595390061985499794.a n = A258959 (n + 1)

end A258959

/-! ## A258959.P17113564920744311594

`record[A258966(A010054(n+1)+n)]`
-/

namespace A258959.P17113564920744311594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (A010054 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258959.P17113564920744311594

namespace A258959

/-- `record[A258966(A010054(n+1)+n)]` -/
def P17113564920744311594.Spec : Prop :=
  ∀ n, P17113564920744311594.a n = A258959 (n + 1)

end A258959

/-! ## A258959.P1605210203010113138

`record[A258966(n+1)/A258993(n+1)]`
-/

namespace A258959.P1605210203010113138
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258966 (n + 1) : ℚ) / (A258993 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258959.P1605210203010113138

namespace A258959

/-- `record[A258966(n+1)/A258993(n+1)]` -/
def P1605210203010113138.Spec : Prop :=
  ∀ n, P1605210203010113138.a n = (A258959 (n + 1) : ℚ)

end A258959

/-! ## A258959.P5188899649837198057

`record[(1-A025581(n))*A258966(n+1)]`
-/

namespace A258959.P5188899649837198057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A025581 n) * A258966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258959.P5188899649837198057

namespace A258959

/-- `record[(1-A025581(n))*A258966(n+1)]` -/
def P5188899649837198057.Spec : Prop :=
  ∀ n, P5188899649837198057.a n = A258959 (n + 1)

end A258959

/-! ## A258959.P2880753485401530510

`record[A258966(A000217(A126759(n)))]`
-/

namespace A258959.P2880753485401530510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (A000217 (A126759 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258959.P2880753485401530510

namespace A258959

/-- `record[A258966(A000217(A126759(n)))]` -/
def P2880753485401530510.Spec : Prop :=
  ∀ n, P2880753485401530510.a n = A258959 (n + 1)

end A258959

/-! ## A258959.P11622532762089896427

`record[A016393(A025581(n))*A258966(n+1)]`
-/

namespace A258959.P11622532762089896427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016393 (A025581 n).toNat * A258966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258959.P11622532762089896427

namespace A258959

/-- `record[A016393(A025581(n))*A258966(n+1)]` -/
def P11622532762089896427.Spec : Prop :=
  ∀ n, P11622532762089896427.a n = A258959 (n + 1)

end A258959

/-!
# A258960: Number of (n+2) X (2+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 0 and no antidiagonal sum 3 and no row sum 0 or 3 and no column sum 0 or 3.

The programs for A258960, the canonical program `A258960.P11764945229774909929` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258960 has offset 1).

The definition of A258960 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 571 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258960.P11764945229774909929

`ogf((158+186x-228x^2+7x^3-415x^4-600x^5+884x^6+172x^7-374x^8+117x^9+59x^10-8x^11-8x^12)/(1-x-x^2+x^3-4x^4+4x^5+3x^6-3x^7))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258960

/-- `ogf((158+186x-228x^2+7x^3-415x^4-600x^5+884x^6+172x^7-374x^8+117x^9+59x^10-8x^11-8x^12)/(1-x-x^2+x^3-4x^4+4x^5+3x^6-3x^7))` -/
def P11764945229774909929.Spec : Prop :=
  ∀ n, P11764945229774909929.a n = A258960 (n + 1)

theorem P11764945229774909929.correct : P11764945229774909929.Spec := by
  intro n
  simp only [A258960, Nat.add_sub_cancel]

end A258960

/-! ## A258960.P12564997745113593689

`A258966(∑[n+1]+2)`
-/

namespace A258960.P12564997745113593689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A258960.P12564997745113593689

namespace A258960

/-- `A258966(∑[n+1]+2)` -/
def P12564997745113593689.Spec : Prop :=
  ∀ n, P12564997745113593689.a n = A258960 (n + 1)

end A258960

/-!
# A258961: Number of (n+2) X (3+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 0 and no antidiagonal sum 3 and no row sum 0 or 3 and no column sum 0 or 3.

The programs for A258961, the canonical program `A258961.P13932897731547467811` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258961 has offset 1).

The definition of A258961 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 654 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258961.P13932897731547467811

`ogf((214+274x-450x^2-536x^3+140x^4+102x^5-24x^6+6x^7+24x^8+8x^9)/(1-3x^2+2x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258961

/-- `ogf((214+274x-450x^2-536x^3+140x^4+102x^5-24x^6+6x^7+24x^8+8x^9)/(1-3x^2+2x^4))` -/
def P13932897731547467811.Spec : Prop :=
  ∀ n, P13932897731547467811.a n = A258961 (n + 1)

theorem P13932897731547467811.correct : P13932897731547467811.Spec := by
  intro n
  simp only [A258961, Nat.add_sub_cancel]

end A258961

/-! ## A258961.P10163769746237326621

`A258966(∑[n+2]+4)`
-/

namespace A258961.P10163769746237326621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A258961.P10163769746237326621

namespace A258961

/-- `A258966(∑[n+2]+4)` -/
def P10163769746237326621.Spec : Prop :=
  ∀ n, P10163769746237326621.a n = A258961 (n + 1)

end A258961

/-!
# A258962: Number of (n+2) X (4+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 0 and no antidiagonal sum 3 and no row sum 0 or 3 and no column sum 0 or 3.

The programs for A258962, there is no canonical definition to state claims against.
-/

/-! ## A258962.P10514708066011032153

`A258966(∑[n+3]+7)`
-/

namespace A258962.P10514708066011032153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A258962.P10514708066011032153

/-!
# A258963: Number of (n+2) X (5+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 0 and no antidiagonal sum 3 and no row sum 0 or 3 and no column sum 0 or 3.

The programs for A258963, there is no canonical definition to state claims against.
-/

/-! ## A258963.P15101717081396381059

`A258966(A374005(n+1))`
-/

namespace A258963.P15101717081396381059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (A374005 (n + 1)).toNat

end

end A258963.P15101717081396381059

/-! ## A258963.P17107704809161894223

`A258966(∑[n+5]+6)`
-/

namespace A258963.P17107704809161894223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A258963.P17107704809161894223

/-!
# A258964: Number of (n+2) X (6+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 0 and no antidiagonal sum 3 and no row sum 0 or 3 and no column sum 0 or 3.

The programs for A258964, there is no canonical definition to state claims against.
-/

/-! ## A258964.P10881157654311348804

`A258966(A374007(n+1))`
-/

namespace A258964.P10881157654311348804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (A374007 (n + 1)).toNat

end

end A258964.P10881157654311348804

/-! ## A258964.P4574401286918575105

`A258966((n+4)²-∑[n+1]+1)`
-/

namespace A258964.P4574401286918575105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (((n + 4) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + 1).toNat

end

end A258964.P4574401286918575105

/-!
# A258965: Number of (n+2) X (7+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 0 and no antidiagonal sum 3 and no row sum 0 or 3 and no column sum 0 or 3.

The programs for A258965, there is no canonical definition to state claims against.
-/

/-! ## A258965.P8242754578728290037

`A258966(A374008(n+1))`
-/

namespace A258965.P8242754578728290037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258966 (A374008 (n + 1)).toNat

end

end A258965.P8242754578728290037

/-!
# A258967: a(1)=1, a(2)=2, a(3)=3, a(n) = ceiling(sqrt(a(n-1)*a(n-2)*a(n-3))), n>3.

The programs for A258967, the canonical program `A258967.P18145457645351620610` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258967 has offset 1).

The definition of A258967 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(sqrt(a(n-1)*a(n-2)*a(n-3)))` (program `A258967.P18145457645351620610`, by `A258967.P18145457645351620610.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A258967.P18145457645351620610

`ceil(sqrt(a(n-1)*a(n-2)*a(n-3)))` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258967

/-- `ceil(sqrt(a(n-1)*a(n-2)*a(n-3)))` -/
def P18145457645351620610.Spec : Prop :=
  ∀ n, P18145457645351620610.a n = A258967 (n + 1)

theorem P18145457645351620610.correct : P18145457645351620610.Spec := by
  intro n
  simp only [A258967, Nat.add_sub_cancel]

end A258967

/-! ## A258967.P11538967390549718584

`round(ratio[A402525(n+1)])`
-/

namespace A258967.P11538967390549718584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402525 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A258967.P11538967390549718584

namespace A258967

/-- `round(ratio[A402525(n+1)])` -/
def P11538967390549718584.Spec : Prop :=
  ∀ n, P11538967390549718584.a n = A258967 (n + 1)

end A258967

/-! ## A258967.P17551726732945199361

`A118168(∑[A000628(n)]+1)`
-/

namespace A258967.P17551726732945199361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000628 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118168 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A258967.P17551726732945199361

namespace A258967

/-- `A118168(∑[A000628(n)]+1)` -/
def P17551726732945199361.Spec : Prop :=
  ∀ n, P17551726732945199361.a n = A258967 (n + 1)

end A258967

/-! ## A258967.P1726557983206005244

`A030190(n)+A018293(A038348(n))`
-/

namespace A258967.P1726557983206005244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030190 n + A018293 (A038348 n).toNat

end

end A258967.P1726557983206005244

namespace A258967

/-- `A030190(n)+A018293(A038348(n))` -/
def P1726557983206005244.Spec : Prop :=
  ∀ n, P1726557983206005244.a n = A258967 (n + 1)

end A258967

/-! ## A258967.P10268695068838679801

`A124760(A054718(n))+A063823(n)`
-/

namespace A258967.P10268695068838679801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124760 (A054718 n).toNat + A063823 n

end

end A258967.P10268695068838679801

namespace A258967

/-- `A124760(A054718(n))+A063823(n)` -/
def P10268695068838679801.Spec : Prop :=
  ∀ n, P10268695068838679801.a n = A258967 (n + 1)

end A258967

/-!
# A258969: E.g.f.: A'(x) = 1 + A(x)^3, with A(0)=1.

The programs for A258969, there is no canonical definition to state claims against.
-/

/-! ## A258969.P5243530796281214288

`A227250(n+1)`
-/

namespace A258969.P5243530796281214288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227250 (n + 1)

end

end A258969.P5243530796281214288

/-!
# A258970: E.g.f.: A'(x) = 1 + A(x)^4, with A(0)=1.

The programs for A258970, there is no canonical definition to state claims against.
-/

/-! ## A258970.P12198251062232455818

`A004277(2/A004277(n)*A179540(n)*A011782(n))`
-/

namespace A258970.P12198251062232455818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (SequenceMachineLib.roundAway (2 / (A004277 n : ℚ) * (A179540 n : ℚ) * (A011782 n : ℚ))).toNat

end

end A258970.P12198251062232455818

/-!
# A258971: E.g.f.: A'(x) = 1 + A(x)^5, with A(0)=1.

The programs for A258971, there is no canonical definition to state claims against.
-/

/-! ## A258971.P1452341257957058502

`A376807(A078406(n))`
-/

namespace A258971.P1452341257957058502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376807 (A078406 n).toNat

end

end A258971.P1452341257957058502

/-!
# A258972: Number of other odd numbers between the twin primes, with a(1) = 1.

The programs for A258972, the canonical program `A258972.P6619001247388290016` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258972 has offset 1).

The definition of A258972 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001359, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A258972.P6619001247388290016

`abs((A001359(n+2)-A001359(n+1))/2-2)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A258972

/-- `abs((A001359(n+2)-A001359(n+1))/2-2)` -/
def P6619001247388290016.Spec : Prop :=
  ∀ n, P6619001247388290016.a n = (A258972 (n + 1) : ℚ)

end A258972

/-! ## A258972.P12472953380590500457

`abs((A006512(n+2)-A006512(n+1))/2-2)`
-/

namespace A258972.P12472953380590500457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A006512 (n + 2) - A006512 (n + 1) : ℚ) / 2 - 2|

end

end A258972.P12472953380590500457

namespace A258972

/-- `abs((A006512(n+2)-A006512(n+1))/2-2)` -/
def P12472953380590500457.Spec : Prop :=
  ∀ n, P12472953380590500457.a n = (A258972 (n + 1) : ℚ)

end A258972

/-! ## A258972.P16507283488058076655

`A256262(Δ[n²])`
-/

namespace A258972.P16507283488058076655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256262 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A258972.P16507283488058076655

namespace A258972

/-- `A256262(Δ[n²])` -/
def P16507283488058076655.Spec : Prop :=
  ∀ n, P16507283488058076655.a n = A258972 (n + 1)

end A258972

/-! ## A258972.P10506312734321154815

`abs(2-Δ[A040040(n+1)])`
-/

namespace A258972.P10506312734321154815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (f1 (n + 1) - f1 n)|

end

end A258972.P10506312734321154815

namespace A258972

/-- `abs(2-Δ[A040040(n+1)])` -/
def P10506312734321154815.Spec : Prop :=
  ∀ n, P10506312734321154815.a n = A258972 (n + 1)

end A258972

/-! ## A258972.P14973651530138490212

`abs(1-A167132(n+1)/2)`
-/

namespace A258972.P14973651530138490212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |1 - (A167132 (n + 1) : ℚ) / 2|

end

end A258972.P14973651530138490212

namespace A258972

/-- `abs(1-A167132(n+1)/2)` -/
def P14973651530138490212.Spec : Prop :=
  ∀ n, P14973651530138490212.a n = (A258972 (n + 1) : ℚ)

end A258972

/-! ## A258972.P12047205800268079310

`abs(2-A053319(n+1)/2)`
-/

namespace A258972.P12047205800268079310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |2 - (A053319 (n + 1) : ℚ) / 2|

end

end A258972.P12047205800268079310

namespace A258972

/-- `abs(2-A053319(n+1)/2)` -/
def P12047205800268079310.Spec : Prop :=
  ∀ n, P12047205800268079310.a n = (A258972 (n + 1) : ℚ)

end A258972

/-! ## A258972.P11536343260704222597

`abs(2-Δ[A001359(n+1)/2])`
-/

namespace A258972.P11536343260704222597
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001359 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |2 - (f1 (n + 1) - f1 n)|

end

end A258972.P11536343260704222597

namespace A258972

/-- `abs(2-Δ[A001359(n+1)/2])` -/
def P11536343260704222597.Spec : Prop :=
  ∀ n, P11536343260704222597.a n = (A258972 (n + 1) : ℚ)

end A258972

/-! ## A258972.P9739968042975474727

`A028242(A204099(n+1))`
-/

namespace A258972.P9739968042975474727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A204099 (n + 1)).toNat

end

end A258972.P9739968042975474727

namespace A258972

/-- `A028242(A204099(n+1))` -/
def P9739968042975474727.Spec : Prop :=
  ∀ n, P9739968042975474727.a n = A258972 (n + 1)

end A258972

/-! ## A258972.P5555647226104590245

`A267182(A167132(n+1))`
-/

namespace A258972.P5555647226104590245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267182 (A167132 (n + 1)).toNat

end

end A258972.P5555647226104590245

namespace A258972

/-- `A267182(A167132(n+1))` -/
def P5555647226104590245.Spec : Prop :=
  ∀ n, P5555647226104590245.a n = A258972 (n + 1)

end A258972

/-! ## A258972.P17615826490238364345

`A266285(A204100(n+1))`
-/

namespace A258972.P17615826490238364345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266285 (A204100 (n + 1)).toNat

end

end A258972.P17615826490238364345

namespace A258972

/-- `A266285(A204100(n+1))` -/
def P17615826490238364345.Spec : Prop :=
  ∀ n, P17615826490238364345.a n = A258972 (n + 1)

end A258972

/-! ## A258972.P6474007180628618012

`filter[A256262(n+1), A267683(#)]`
-/

namespace A258972.P6474007180628618012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256262 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267683 (f1 j).toNat = 1) n)

end

end A258972.P6474007180628618012

namespace A258972

/-- `filter[A256262(n+1), A267683(#)]` -/
def P6474007180628618012.Spec : Prop :=
  ∀ n, P6474007180628618012.a n = A258972 (n + 1)

end A258972

/-! ## A258972.P15100355397309707894

`abs(2-Δ[A168497(n+2)])`
-/

namespace A258972.P15100355397309707894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168497 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (f1 (n + 1) - f1 n)|

end

end A258972.P15100355397309707894

namespace A258972

/-- `abs(2-Δ[A168497(n+2)])` -/
def P15100355397309707894.Spec : Prop :=
  ∀ n, P15100355397309707894.a n = A258972 (n + 1)

end A258972

/-!
# A258973: The number of plain lambda terms presented by de Bruijn indices, see Bendkowski et al., where zeros have no weight.

The programs for A258973, the canonical program `A258973.P2874622987254898491` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258973 has offset 0).

The definition of A258973 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A258973.P2874622987254898491

`∑{#}[n, 1/(#+1)*C(2*#, #)*C(n+2*#+1, 3*#+1)]`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258973

/-- `∑{#}[n, 1/(#+1)*C(2*#, #)*C(n+2*#+1, 3*#+1)]` -/
def P2874622987254898491.Spec : Prop :=
  ∀ n, P2874622987254898491.a n = (A258973 n : ℚ)

end A258973

/-! ## A258973.P5610459445673628621

`∑[A360102(n)]`
-/

namespace A258973.P5610459445673628621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360102 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A258973.P5610459445673628621

namespace A258973

/-- `∑[A360102(n)]` -/
def P5610459445673628621.Spec : Prop :=
  ∀ n, P5610459445673628621.a n = A258973 n

end A258973

/-! ## A258973.P17243183791029522929

`∑[∑[A360100(n)]]`
-/

namespace A258973.P17243183791029522929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360100 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A258973.P17243183791029522929

namespace A258973

/-- `∑[∑[A360100(n)]]` -/
def P17243183791029522929.Spec : Prop :=
  ∀ n, P17243183791029522929.a n = A258973 n

end A258973

/-! ## A258973.P6949897208172072025

`∑{#}[n, C(n, #)*A073157(#)]`
-/

namespace A258973.P6949897208172072025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A073157 k

end

end A258973.P6949897208172072025

namespace A258973

/-- `∑{#}[n, C(n, #)*A073157(#)]` -/
def P6949897208172072025.Spec : Prop :=
  ∀ n, P6949897208172072025.a n = A258973 n

end A258973

/-! ## A258973.P971089434228141147

`∑[∑{#}[n, C(n, #)*A073155(#)]]`
-/

namespace A258973.P971089434228141147
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (Nat.choose n k : ℤ) * A073155 k

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A258973.P971089434228141147

namespace A258973

/-- `∑[∑{#}[n, C(n, #)*A073155(#)]]` -/
def P971089434228141147.Spec : Prop :=
  ∀ n, P971089434228141147.a n = A258973 n

end A258973

/-!
# A258974: a(n) = 1 + sigma(n)^2.

The programs for A258974, the canonical program `A258974.P4466533170833626338` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258974 has offset 1).

The definition of A258974 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+A000203(n+1)²` (program `A258974.P4466533170833626338`, by `A258974.P4466533170833626338.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A258974.P9822892926536719651

`1+A072861(n+1)`
-/

namespace A258974.P9822892926536719651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A072861 (n + 1)

end

end A258974.P9822892926536719651

namespace A258974

/-- `1+A072861(n+1)` -/
def P9822892926536719651.Spec : Prop :=
  ∀ n, P9822892926536719651.a n = A258974 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9822892926536719651.correct : P9822892926536719651.Spec := by
  sequence_tactic Tactics.offset_window_closers [A258974] [A258974.P9822892926536719651.a, A258974.P4466533170833626338.a] []

end A258974

/-! ## A258974.P4466533170833626338

`1+A000203(n+1)²`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A258974

/-- `1+A000203(n+1)²` -/
def P4466533170833626338.Spec : Prop :=
  ∀ n, P4466533170833626338.a n = A258974 (n + 1)

theorem P4466533170833626338.correct : P4466533170833626338.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel]

end A258974

/-! ## A258974.P11956789521712780819

`A002522(A000203(n+1))`
-/

namespace A258974.P11956789521712780819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (A000203 (n + 1)).toNat

end

end A258974.P11956789521712780819

namespace A258974

/-- `A002522(A000203(n+1))` -/
def P11956789521712780819.Spec : Prop :=
  ∀ n, P11956789521712780819.a n = A258974 (n + 1)

end A258974

/-! ## A258974.P14105250994767881718

`1+∑{d}[1+n, #]²`
-/

namespace A258974.P14105250994767881718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (∑ d ∈ Nat.divisors (f1 n), d) ^ 2

end

end A258974.P14105250994767881718

namespace A258974

/-- `1+∑{d}[1+n, #]²` -/
def P14105250994767881718.Spec : Prop :=
  ∀ n, (P14105250994767881718.a n : ℤ) = A258974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14105250994767881718.correct : P14105250994767881718.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel, A258974.P14105250994767881718.f1, A258974.P14105250994767881718.a, A258974.P4466533170833626338.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258974

/-! ## A258974.P8857929355201023968

`1+∑{d}[1+n, #]^2`
-/

namespace A258974.P8857929355201023968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (∑ d ∈ Nat.divisors (f1 n), d) ^ 2

end

end A258974.P8857929355201023968

namespace A258974

/-- `1+∑{d}[1+n, #]^2` -/
def P8857929355201023968.Spec : Prop :=
  ∀ n, (P8857929355201023968.a n : ℤ) = A258974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8857929355201023968.correct : P8857929355201023968.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel, A258974.P8857929355201023968.f1, A258974.P8857929355201023968.a, A258974.P4466533170833626338.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258974

/-! ## A258974.P17365569414916829633

`∑{d}[n+1, #]*∑{d}[n+1, #]+1`
-/

namespace A258974.P17365569414916829633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d) * (∑ d ∈ Nat.divisors (f2 n), d) + 1

end

end A258974.P17365569414916829633

namespace A258974

/-- `∑{d}[n+1, #]*∑{d}[n+1, #]+1` -/
def P17365569414916829633.Spec : Prop :=
  ∀ n, (P17365569414916829633.a n : ℤ) = A258974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17365569414916829633.correct : P17365569414916829633.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel, A258974.P17365569414916829633.f1, A258974.P17365569414916829633.f2, A258974.P17365569414916829633.a, A258974.P4466533170833626338.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258974

/-! ## A258974.P629675046692405719

`ceil(sqrt(A259308(n+1)))`
-/

namespace A258974.P629675046692405719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A259308 (n + 1) : ℝ)⌉

end

end A258974.P629675046692405719

namespace A258974

/-- `ceil(sqrt(A259308(n+1)))` -/
def P629675046692405719.Spec : Prop :=
  ∀ n, P629675046692405719.a n = A258974 (n + 1)

end A258974

/-! ## A258974.P8185630611769461193

`Δ[A160664(n)]²+1`
-/

namespace A258974.P8185630611769461193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 1

end

end A258974.P8185630611769461193

namespace A258974

/-- `Δ[A160664(n)]²+1` -/
def P8185630611769461193.Spec : Prop :=
  ∀ n, P8185630611769461193.a n = A258974 (n + 1)

end A258974

/-! ## A258974.P13122126879541599026

`Δ[A330725(n)]²+1`
-/

namespace A258974.P13122126879541599026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 1

end

end A258974.P13122126879541599026

namespace A258974

/-- `Δ[A330725(n)]²+1` -/
def P13122126879541599026.Spec : Prop :=
  ∀ n, P13122126879541599026.a n = A258974 (n + 1)

end A258974

/-! ## A258974.P1872227365183681022

`A143348(n+1)²+1`
-/

namespace A258974.P1872227365183681022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143348 (n + 1) ^ 2 + 1

end

end A258974.P1872227365183681022

namespace A258974

/-- `A143348(n+1)²+1` -/
def P1872227365183681022.Spec : Prop :=
  ∀ n, P1872227365183681022.a n = A258974 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1872227365183681022.correct : P1872227365183681022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A258974] [A258974.P1872227365183681022.a, A258974.P4466533170833626338.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A143348, A143348.P13008974749894640332.a]

end A258974

/-! ## A258974.P7850049557724673837

`sqrt(A361179(n+1))+1`
-/

namespace A258974.P7850049557724673837
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A361179 (n + 1) : ℝ) + 1

end

end A258974.P7850049557724673837

namespace A258974

/-- `sqrt(A361179(n+1))+1` -/
def P7850049557724673837.Spec : Prop :=
  ∀ n, P7850049557724673837.a n = (A258974 (n + 1) : ℝ)

end A258974

/-! ## A258974.P11866466246495409049

`∑[A340793(n+1)]²+1`
-/

namespace A258974.P11866466246495409049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 1

end

end A258974.P11866466246495409049

namespace A258974

/-- `∑[A340793(n+1)]²+1` -/
def P11866466246495409049.Spec : Prop :=
  ∀ n, P11866466246495409049.a n = A258974 (n + 1)

end A258974

/-! ## A258974.P8427002851678391554

`(1-A088580(n+1))²+1`
-/

namespace A258974.P8427002851678391554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A088580 (n + 1)) ^ 2 + 1

end

end A258974.P8427002851678391554

namespace A258974

/-- `(1-A088580(n+1))²+1` -/
def P8427002851678391554.Spec : Prop :=
  ∀ n, P8427002851678391554.a n = A258974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8427002851678391554.correct : P8427002851678391554.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel, A258974.P8427002851678391554.a, A258974.P4466533170833626338.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A088580, A088580.P3089093194242277422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258974

/-! ## A258974.P7969514321349553810

`A245092(2*n+1)²+1`
-/

namespace A258974.P7969514321349553810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (2 * n + 1) ^ 2 + 1

end

end A258974.P7969514321349553810

namespace A258974

/-- `A245092(2*n+1)²+1` -/
def P7969514321349553810.Spec : Prop :=
  ∀ n, P7969514321349553810.a n = A258974 (n + 1)

end A258974

/-! ## A258974.P13443918696862118949

`(A074400(n+1)/2)²+1`
-/

namespace A258974.P13443918696862118949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A074400 (n + 1) : ℚ) / 2) ^ 2 + 1

end

end A258974.P13443918696862118949

namespace A258974

/-- `(A074400(n+1)/2)²+1` -/
def P13443918696862118949.Spec : Prop :=
  ∀ n, P13443918696862118949.a n = (A258974 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13443918696862118949.correct : P13443918696862118949.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel, A258974.P13443918696862118949.a, A258974.P4466533170833626338.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A074400, A074400.P16312391460013478761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258974

/-! ## A258974.P12275898037198195165

`1-Δ[a(n-1)-A000203(n)²]` with `a(0)=0`
-/

namespace A258974.P12275898037198195165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - A000203 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A258974.P12275898037198195165

namespace A258974

/-- `1-Δ[a(n-1)-A000203(n)²]` -/
def P12275898037198195165.Spec : Prop :=
  ∀ n, P12275898037198195165.a n = A258974 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12275898037198195165.correct : P12275898037198195165.Spec := by
  sequence_tactic Tactics.keepers_merged [A258974] [A258974.P12275898037198195165.f1, A258974.P12275898037198195165.a, A258974.P4466533170833626338.a] []

end A258974

/-! ## A258974.P4804382445274630423

`A259184(n+1)+A000203(n+1)`
-/

namespace A258974.P4804382445274630423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259184 (n + 1) + A000203 (n + 1)

end

end A258974.P4804382445274630423

namespace A258974

/-- `A259184(n+1)+A000203(n+1)` -/
def P4804382445274630423.Spec : Prop :=
  ∀ n, P4804382445274630423.a n = A258974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4804382445274630423.correct : P4804382445274630423.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel, A258974.P4804382445274630423.a, A258974.P4466533170833626338.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A259184, A259184.P15193479453645985553.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258974

/-! ## A258974.P4319729885188066330

`A258774(n+1)-A000203(n+1)`
-/

namespace A258974.P4319729885188066330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258774 (n + 1) - A000203 (n + 1)

end

end A258974.P4319729885188066330

namespace A258974

/-- `A258774(n+1)-A000203(n+1)` -/
def P4319729885188066330.Spec : Prop :=
  ∀ n, P4319729885188066330.a n = A258974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4319729885188066330.correct : P4319729885188066330.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel, A258974.P4319729885188066330.a, A258974.P4466533170833626338.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A258774, A258774.P14428090743901155209.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258974

/-! ## A258974.P10412522951459155857

`(A000005(n+1)-A007503(n+1))²+1`
-/

namespace A258974.P10412522951459155857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) - A007503 (n + 1)) ^ 2 + 1

end

end A258974.P10412522951459155857

namespace A258974

/-- `(A000005(n+1)-A007503(n+1))²+1` -/
def P10412522951459155857.Spec : Prop :=
  ∀ n, P10412522951459155857.a n = A258974 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10412522951459155857.correct : P10412522951459155857.Spec := by
  intro n
  simp only [A258974, Nat.add_sub_cancel, A258974.P10412522951459155857.a, A258974.P4466533170833626338.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007503, A007503.P13484425310514315912.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A258974

/-! ## A258974.P3636832135614208461

`(A361147(n+1)+A000203(n+1))/A000203(n+1)`
-/

namespace A258974.P3636832135614208461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A361147 (n + 1) + A000203 (n + 1) : ℚ) / (A000203 (n + 1) : ℚ)

end

end A258974.P3636832135614208461

namespace A258974

/-- `(A361147(n+1)+A000203(n+1))/A000203(n+1)` -/
def P3636832135614208461.Spec : Prop :=
  ∀ n, P3636832135614208461.a n = (A258974 (n + 1) : ℚ)

end A258974

/-!
# A258975: a(n) = n-th pi-based antiderivative of 1.

The programs for A258975, there is no canonical definition to state claims against.
-/

/-! ## A258975.P7274638452594202929

`A259016(∑[1+n]+1)`
-/

namespace A258975.P7274638452594202929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259016 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A258975.P7274638452594202929

/-!
# A258976: Numbers n such that 1 + sigma(n)^2 is prime.

The programs for A258976, the canonical program `A258976.P7085923723235829357` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258976 has offset 1).

The definition of A258976 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 571 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258976.P18267957546929555788

`eq[2, A278162(∑{d}[n, #])]`
-/

namespace A258976.P18267957546929555788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278162 (∑ d ∈ Nat.divisors (f3 n), d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A258976.P18267957546929555788

namespace A258976

/-- `eq[2, A278162(∑{d}[n, #])]` -/
def P18267957546929555788.Spec : Prop :=
  ∀ n, (P18267957546929555788.a n : ℤ) = A258976 (n + 1)

end A258976

/-! ## A258976.P7085923723235829357

`eq[1, A053000(A000203(1+n))]+1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A258976

/-- `eq[1, A053000(A000203(1+n))]+1` -/
def P7085923723235829357.Spec : Prop :=
  ∀ n, (P7085923723235829357.a n : ℤ) = A258976 (n + 1)

theorem P7085923723235829357.correct : P7085923723235829357.Spec := by
  intro n
  simp only [A258976, Nat.add_sub_cancel]

end A258976

/-! ## A258976.P116527109757877370

`eq[1, A069003(A000203(n+1))]+1`
-/

namespace A258976.P116527109757877370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069003 (A000203 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A258976.P116527109757877370

namespace A258976

/-- `eq[1, A069003(A000203(n+1))]+1` -/
def P116527109757877370.Spec : Prop :=
  ∀ n, (P116527109757877370.a n : ℤ) = A258976 (n + 1)

end A258976

/-! ## A258976.P15003322410103841244

`eq[1, A053000(abs(A143348(n+1)))]+1`
-/

namespace A258976.P15003322410103841244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053000 |A143348 (n + 1)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A258976.P15003322410103841244

namespace A258976

/-- `eq[1, A053000(abs(A143348(n+1)))]+1` -/
def P15003322410103841244.Spec : Prop :=
  ∀ n, (P15003322410103841244.a n : ℤ) = A258976 (n + 1)

end A258976

/-! ## A258976.P13164528866085560559

`record[(n+2)/A053000(A000203(n+2))]`
-/

namespace A258976.P13164528866085560559
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A053000 (A000203 (n + 2)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A258976.P13164528866085560559

namespace A258976

/-- `record[(n+2)/A053000(A000203(n+2))]` -/
def P13164528866085560559.Spec : Prop :=
  ∀ n, P13164528866085560559.a n = (A258976 (n + 1) : ℚ)

end A258976

/-! ## A258976.P18293929594236096149

`eq[2, A278162(A039653(n+1)+1)]+1`
-/

namespace A258976.P18293929594236096149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278162 (A039653 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A258976.P18293929594236096149

namespace A258976

/-- `eq[2, A278162(A039653(n+1)+1)]+1` -/
def P18293929594236096149.Spec : Prop :=
  ∀ n, (P18293929594236096149.a n : ℤ) = A258976 (n + 1)

end A258976

/-! ## A258976.P16961063553465257497

`lt[A278162(A039653(abs(1-n)+1)+1), 6]`
-/

namespace A258976.P16961063553465257497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278162 (A039653 (|1 - (n : ℤ)| + 1).toNat + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A258976.P16961063553465257497

namespace A258976

/-- `lt[A278162(A039653(abs(1-n)+1)+1), 6]` -/
def P16961063553465257497.Spec : Prop :=
  ∀ n, (P16961063553465257497.a n : ℤ) = A258976 (n + 1)

end A258976

/-!
# A258977: Primes in A258974.

The programs for A258977, the canonical program `A258977.P6713999893642362193` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258977 has offset 1).

The definition of A258977 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A258976, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A258977.P6713999893642362193

`A258974(A258976(n+1))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A258977

/-- `A258974(A258976(n+1))` -/
def P6713999893642362193.Spec : Prop :=
  ∀ n, P6713999893642362193.a n = A258977 (n + 1)

theorem P6713999893642362193.correct : P6713999893642362193.Spec := by
  intro n
  simp only [A258977, Nat.add_sub_cancel]

end A258977

/-! ## A258977.P11749697996704289447

`∑{d}[A258976(n+1), #]²+1`
-/

namespace A258977.P11749697996704289447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258976 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n).natAbs, d) ^ 2 + 1

end

end A258977.P11749697996704289447

namespace A258977

/-- `∑{d}[A258976(n+1), #]²+1` -/
def P11749697996704289447.Spec : Prop :=
  ∀ n, (P11749697996704289447.a n : ℤ) = A258977 (n + 1)

end A258977

/-! ## A258977.P5506163776206330095

`1+A000203(A258976(1+n))^2`
-/

namespace A258977.P5506163776206330095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000203 (A258976 (1 + n)).toNat ^ 2

end

end A258977.P5506163776206330095

namespace A258977

/-- `1+A000203(A258976(1+n))^2` -/
def P5506163776206330095.Spec : Prop :=
  ∀ n, P5506163776206330095.a n = A258977 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5506163776206330095.correct : P5506163776206330095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A258977] [A258977.P5506163776206330095.a, A258977.P6713999893642362193.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A258974, A258974.P4466533170833626338.a, A258976, A258976.P7085923723235829357.f1, A258976.P7085923723235829357.f2, A258976.P7085923723235829357.a, A053000, A053000.P7278427673394138104.a, A013632, A013632.P6559946879985956067.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A230980, A230980.P7768329975809437652.f2, A230980.P7768329975809437652.f1, A230980.P7768329975809437652.a]

end A258977

/-! ## A258977.P9128912587132374721

`A002522(∑{d}[A258976(n+1), #])`
-/

namespace A258977.P9128912587132374721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A258977.P9128912587132374721

namespace A258977

/-- `A002522(∑{d}[A258976(n+1), #])` -/
def P9128912587132374721.Spec : Prop :=
  ∀ n, P9128912587132374721.a n = A258977 (n + 1)

end A258977

/-! ## A258977.P13492759301366672247

`A089120(∑{d}[A258976(n+1), #])`
-/

namespace A258977.P13492759301366672247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089120 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A258977.P13492759301366672247

namespace A258977

/-- `A089120(∑{d}[A258976(n+1), #])` -/
def P13492759301366672247.Spec : Prop :=
  ∀ n, P13492759301366672247.a n = A258977 (n + 1)

end A258977

/-! ## A258977.P4493731994021402853

`A259036(∑{d}[A258976(n+1), #])`
-/

namespace A258977.P4493731994021402853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A258977.P4493731994021402853

namespace A258977

/-- `A259036(∑{d}[A258976(n+1), #])` -/
def P4493731994021402853.Spec : Prop :=
  ∀ n, P4493731994021402853.a n = A258977 (n + 1)

end A258977

/-! ## A258977.P4926619899612713281

`A000290(filter[A000203(n+1), A295405(#)])+1`
-/

namespace A258977.P4926619899612713281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (f1 (SequenceMachineLib.nth (fun j => A295405 (f1 j).toNat = 1) n)).toNat + 1

end

end A258977.P4926619899612713281

namespace A258977

/-- `A000290(filter[A000203(n+1), A295405(#)])+1` -/
def P4926619899612713281.Spec : Prop :=
  ∀ n, P4926619899612713281.a n = A258977 (n + 1)

end A258977

/-! ## A258977.P10599847023532724790

`p?[A033638(A074400(n+1))%A067382(n+1)]`
-/

namespace A258977.P10599847023532724790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033638 (A074400 (n + 1)).toNat) (A067382 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A258977.P10599847023532724790

namespace A258977

/-- `p?[A033638(A074400(n+1))%A067382(n+1)]` -/
def P10599847023532724790.Spec : Prop :=
  ∀ n, P10599847023532724790.a n = A258977 (n + 1)

end A258977

/-! ## A258977.P18015477504143817149

`p?[∑{d}[n, #]²+1]`
-/

namespace A258977.P18015477504143817149
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f2 n), d) ^ 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A258977.P18015477504143817149

namespace A258977

/-- `p?[∑{d}[n, #]²+1]` -/
def P18015477504143817149.Spec : Prop :=
  ∀ n, (P18015477504143817149.a n : ℤ) = A258977 (n + 1)

end A258977

/-! ## A258977.P9441469940110104149

`p?[A258974(n+1)]`
-/

namespace A258977.P9441469940110104149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258974 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A258977.P9441469940110104149

namespace A258977

/-- `p?[A258974(n+1)]` -/
def P9441469940110104149.Spec : Prop :=
  ∀ n, P9441469940110104149.a n = A258977 (n + 1)

end A258977

/-!
# A258978: a(n) = 1 + sigma(n) + sigma(n)^2 + sigma(n)^3 + sigma(n)^4.

The programs for A258978, the canonical program `A258978.P6810193940928802397` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258978 has offset 1).

The definition of A258978 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+A000203(n+1)+A000203(n+1)²+A000203(n+1)^3+A000203(n+1)^4` (program `A258978.P6810193940928802397`, by `A258978.P6810193940928802397.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A258978.P6810193940928802397

`1+A000203(n+1)+A000203(n+1)²+A000203(n+1)^3+A000203(n+1)^4`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A258978

/-- `1+A000203(n+1)+A000203(n+1)²+A000203(n+1)^3+A000203(n+1)^4` -/
def P6810193940928802397.Spec : Prop :=
  ∀ n, P6810193940928802397.a n = A258978 (n + 1)

theorem P6810193940928802397.correct : P6810193940928802397.Spec := by
  intro n
  simp only [A258978, Nat.add_sub_cancel]

end A258978

/-! ## A258978.P2625331780401583892

`A053699(A000203(n+1))`
-/

namespace A258978.P2625331780401583892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053699 (A000203 (n + 1)).toNat

end

end A258978.P2625331780401583892

namespace A258978

/-- `A053699(A000203(n+1))` -/
def P2625331780401583892.Spec : Prop :=
  ∀ n, P2625331780401583892.a n = A258978 (n + 1)

end A258978

/-! ## A258978.P2628718557960981804

`A053699(∑{d}[1+n, #])`
-/

namespace A258978.P2628718557960981804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053699 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A258978.P2628718557960981804

namespace A258978

/-- `A053699(∑{d}[1+n, #])` -/
def P2628718557960981804.Spec : Prop :=
  ∀ n, P2628718557960981804.a n = A258978 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2628718557960981804.correct : P2628718557960981804.Spec := by
  intro n
  simp only [A258978, Nat.add_sub_cancel, A258978.P2628718557960981804.f1, A258978.P2628718557960981804.a, A258978.P6810193940928802397.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A053699, A053699.P12401549741545410249.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258978

/-! ## A258978.P9800573532505246719

`A027445(∑{d}[n+1, #])+1`
-/

namespace A258978.P9800573532505246719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027445 (∑ d ∈ Nat.divisors (f1 n), d) + 1

end

end A258978.P9800573532505246719

namespace A258978

/-- `A027445(∑{d}[n+1, #])+1` -/
def P9800573532505246719.Spec : Prop :=
  ∀ n, P9800573532505246719.a n = A258978 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9800573532505246719.correct : P9800573532505246719.Spec := by
  intro n
  simp only [A258978, Nat.add_sub_cancel, A258978.P9800573532505246719.f1, A258978.P9800573532505246719.a, A258978.P6810193940928802397.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A027445, A027445.P2062535294747488403.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A258978

/-! ## A258978.P973289811048420726

`2*A071237(∑{d}[n+1, #])+1`
-/

namespace A258978.P973289811048420726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A071237 (∑ d ∈ Nat.divisors (f1 n), d) + 1

end

end A258978.P973289811048420726

namespace A258978

/-- `2*A071237(∑{d}[n+1, #])+1` -/
def P973289811048420726.Spec : Prop :=
  ∀ n, P973289811048420726.a n = A258978 (n + 1)

end A258978

/-! ## A258978.P16095104996864624060

`A152031(∑{d}[n+1, #])/∑{d}[n+1, #]`
-/

namespace A258978.P16095104996864624060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152031 (∑ d ∈ Nat.divisors (f1 n), d) : ℚ) / ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℚ)

end

end A258978.P16095104996864624060

namespace A258978

/-- `A152031(∑{d}[n+1, #])/∑{d}[n+1, #]` -/
def P16095104996864624060.Spec : Prop :=
  ∀ n, P16095104996864624060.a n = (A258978 (n + 1) : ℚ)

end A258978

/-!
# A258980: Primes in A258978.

The programs for A258980, there is no canonical definition to state claims against.
-/

/-! ## A258980.P1028665473017159075

`A258978(A258979(n+1))`
-/

namespace A258980.P1028665473017159075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258978 (A258979 (n + 1)).toNat

end

end A258980.P1028665473017159075

/-! ## A258980.P9221472456922042840

`A053699(∑{d}[A258979(1+n), #])`
-/

namespace A258980.P9221472456922042840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258979 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053699 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A258980.P9221472456922042840

/-! ## A258980.P818079823624300904

`p?[A258978(∑[A307430(n+1)])]`
-/

namespace A258980.P818079823624300904
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307430 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258978 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A258980.P818079823624300904

/-! ## A258980.P4060829808362333467

`p?[A258978(A307430(n+1)+n)]`
-/

namespace A258980.P4060829808362333467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258978 (A307430 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A258980.P4060829808362333467

/-!
# A258981: Numbers containing only 1's and 0's in their base-2, base-3, and base-4 representations.

The programs for A258981, there is no canonical definition to state claims against.
-/

/-! ## A258981.P9137967118354969941

`∩[A005836(n+1), A000695(n)]`
-/

namespace A258981.P9137967118354969941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258981.P9137967118354969941

/-! ## A258981.P5290828701716253805

`∩[A005836(n+1), A098871(n)-1]`
-/

namespace A258981.P5290828701716253805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098871 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258981.P5290828701716253805

/-! ## A258981.P8462693262171942105

`∩[A212591(2*n)-a(n-1), A005836(n+1)]` with `a(0)=0`
-/

namespace A258981.P8462693262171942105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A212591 (2 * n) - f1 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258981.P8462693262171942105

/-!
# A258992: Primes p such that p^2 - 8 is also prime.

The programs for A258992, there is no canonical definition to state claims against.
-/

/-! ## A258992.P1469657924359711350

`p?[A028885(n+1)]`
-/

namespace A258992.P1469657924359711350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A258992.P1469657924359711350

/-! ## A258992.P3988079114252811262

`p?[ceil(sqrt(A028886(n+1)))]`
-/

namespace A258992.P3988079114252811262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A028886 (n + 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A258992.P3988079114252811262

/-! ## A258992.P10247443378321132003

`∩[A028885(1+n), A042988(n)]`
-/

namespace A258992.P10247443378321132003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042988 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P10247443378321132003

/-! ## A258992.P2538185426091953742

`∩[A028885(n+1), A042966(n+1)]`
-/

namespace A258992.P2538185426091953742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P2538185426091953742

/-! ## A258992.P5517693814192750695

`∩[A028885(n+1), A042989(n+1)]`
-/

namespace A258992.P5517693814192750695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P5517693814192750695

/-! ## A258992.P14761318262406292039

`∩[A028885(n+1), A216882(n+1)]`
-/

namespace A258992.P14761318262406292039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216882 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P14761318262406292039

/-! ## A258992.P9068158225872980667

`∩[A000040(n+1), A028885(n+1)]`
-/

namespace A258992.P9068158225872980667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P9068158225872980667

/-! ## A258992.P2071493299857620397

`∩[A006005(n+1), A028885(n+1)]`
-/

namespace A258992.P2071493299857620397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P2071493299857620397

/-! ## A258992.P8994953657718036830

`∩[A008578(n+1), A028885(n+1)]`
-/

namespace A258992.P8994953657718036830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P8994953657718036830

/-! ## A258992.P16392578906774186691

`∩[A028885(n+1), A045344(n+1)]`
-/

namespace A258992.P16392578906774186691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P16392578906774186691

/-! ## A258992.P12553241170490082627

`∩[A028885(n+1), A046022(n+1)]`
-/

namespace A258992.P12553241170490082627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P12553241170490082627

/-! ## A258992.P6875418350979793367

`∩[A028885(n+1), A051948(n+1)]`
-/

namespace A258992.P6875418350979793367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P6875418350979793367

/-! ## A258992.P11050150030236576834

`∩[A028885(n+1), A065091(n+1)]`
-/

namespace A258992.P11050150030236576834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P11050150030236576834

/-! ## A258992.P99887515367283890

`∩[A028885(n+1), A093515(n+1)]`
-/

namespace A258992.P99887515367283890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P99887515367283890

/-! ## A258992.P15358887074051352033

`∩[A140475(n+1), A028885(n+1)]`
-/

namespace A258992.P15358887074051352033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P15358887074051352033

/-! ## A258992.P13576212504952302550

`∩[A028885(n+1), A182986(n+1)]`
-/

namespace A258992.P13576212504952302550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P13576212504952302550

/-! ## A258992.P7141319256238380539

`∩[A028885(n+1), A053813(n+1)]`
-/

namespace A258992.P7141319256238380539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P7141319256238380539

/-! ## A258992.P16951872509529370039

`∩[A140826(n+1), A028885(n+1)]`
-/

namespace A258992.P16951872509529370039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P16951872509529370039

/-! ## A258992.P9555941695074041604

`∩[A028885(n+1), A201879(n+1)]`
-/

namespace A258992.P9555941695074041604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201879 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P9555941695074041604

/-! ## A258992.P12936493536013723174

`∩[A028885(n+1), A053577(n+1)]`
-/

namespace A258992.P12936493536013723174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A258992.P12936493536013723174

/-!
# A258993: Triangle read by rows: T(n,k) = binomial(n+k,n-k), k = 0..n-1.

The programs for A258993, the canonical program `A258993.P8890602103032291010` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258993 has offset 1).

The definition of A258993 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n)+1+col(n), row(n)+1-col(n))` (program `A258993.P8890602103032291010`, by `A258993.P8890602103032291010.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A258993.P8890602103032291010

`C(row(n)+1+col(n), row(n)+1-col(n))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A258993

/-- `C(row(n)+1+col(n), row(n)+1-col(n))` -/
def P8890602103032291010.Spec : Prop :=
  ∀ n, (P8890602103032291010.a n : ℤ) = A258993 (n + 1)

theorem P8890602103032291010.correct : P8890602103032291010.Spec := by
  intro n
  simp only [A258993, Nat.add_sub_cancel]

end A258993

/-! ## A258993.P2987559495332761224

`A085478(C(row(n)+2, 2)+col(n))`
-/

namespace A258993.P2987559495332761224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085478 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + SequenceMachineLib.triCol n)

end

end A258993.P2987559495332761224

namespace A258993

/-- `A085478(C(row(n)+2, 2)+col(n))` -/
def P2987559495332761224.Spec : Prop :=
  ∀ n, P2987559495332761224.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P112482391945860199

`C(1+row(n)+col(n), 2*col(n))`
-/

namespace A258993.P112482391945860199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n)) (2 * SequenceMachineLib.triCol n)

end

end A258993.P112482391945860199

namespace A258993

/-- `C(1+row(n)+col(n), 2*col(n))` -/
def P112482391945860199.Spec : Prop :=
  ∀ n, (P112482391945860199.a n : ℤ) = A258993 (n + 1)

end A258993

/-! ## A258993.P17992515454412694166

`C(col(n)+row(n)+1, A004736(n+1))`
-/

namespace A258993.P17992515454412694166
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n + 1) (A004736 (n + 1)).toNat

end

end A258993.P17992515454412694166

namespace A258993

/-- `C(col(n)+row(n)+1, A004736(n+1))` -/
def P17992515454412694166.Spec : Prop :=
  ∀ n, (P17992515454412694166.a n : ℤ) = A258993 (n + 1)

end A258993

/-! ## A258993.P5933175710610269850

`C(A094727(n+1), A004736(n+1))`
-/

namespace A258993.P5933175710610269850
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A094727 (n + 1)).toNat (A004736 (n + 1)).toNat

end

end A258993.P5933175710610269850

namespace A258993

/-- `C(A094727(n+1), A004736(n+1))` -/
def P5933175710610269850.Spec : Prop :=
  ∀ n, (P5933175710610269850.a n : ℤ) = A258993 (n + 1)

end A258993

/-! ## A258993.P1843935022170754661

`C(A094727(n+1), A025581(n)+1)`
-/

namespace A258993.P1843935022170754661
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A094727 (n + 1)).toNat (A025581 n + 1).toNat

end

end A258993.P1843935022170754661

namespace A258993

/-- `C(A094727(n+1), A025581(n)+1)` -/
def P1843935022170754661.Spec : Prop :=
  ∀ n, (P1843935022170754661.a n : ℤ) = A258993 (n + 1)

end A258993

/-! ## A258993.P5504200939368247416

`C(A003056(n)+A002260(n+1), A004736(n+1))`
-/

namespace A258993.P5504200939368247416
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003056 n + A002260 (n + 1)).toNat (A004736 (n + 1)).toNat

end

end A258993.P5504200939368247416

namespace A258993

/-- `C(A003056(n)+A002260(n+1), A004736(n+1))` -/
def P5504200939368247416.Spec : Prop :=
  ∀ n, (P5504200939368247416.a n : ℤ) = A258993 (n + 1)

end A258993

/-! ## A258993.P6692581425750737670

`A210551(A038722(n+1))`
-/

namespace A258993.P6692581425750737670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210551 (A038722 (n + 1)).toNat

end

end A258993.P6692581425750737670

namespace A258993

/-- `A210551(A038722(n+1))` -/
def P6692581425750737670.Spec : Prop :=
  ∀ n, P6692581425750737670.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P6018245901502137986

`A085478(comp[∑[1+n]])`
-/

namespace A258993.P6018245901502137986
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085478 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A258993.P6018245901502137986

namespace A258993

/-- `A085478(comp[∑[1+n]])` -/
def P6018245901502137986.Spec : Prop :=
  ∀ n, P6018245901502137986.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P12977134879966719919

`abs(A129818(∑[A035214(n)]-1))`
-/

namespace A258993.P12977134879966719919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A129818 (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat|

end

end A258993.P12977134879966719919

namespace A258993

/-- `abs(A129818(∑[A035214(n)]-1))` -/
def P12977134879966719919.Spec : Prop :=
  ∀ n, P12977134879966719919.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P11006664969396020298

`A078812(lt[1, A029653(n)])-A078812(n)`
-/

namespace A258993.P11006664969396020298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078812 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - A078812 n

end

end A258993.P11006664969396020298

namespace A258993

/-- `A078812(lt[1, A029653(n)])-A078812(n)` -/
def P11006664969396020298.Spec : Prop :=
  ∀ n, P11006664969396020298.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P15699048939828818681

`A078812(lt[1, A078812(n)])-A078812(n)`
-/

namespace A258993.P15699048939828818681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078812 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078812 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - A078812 n

end

end A258993.P15699048939828818681

namespace A258993

/-- `A078812(lt[1, A078812(n)])-A078812(n)` -/
def P15699048939828818681.Spec : Prop :=
  ∀ n, P15699048939828818681.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P11461704542958188017

`A143858((n-1)%(n+1)+1)`
-/

namespace A258993.P11461704542958188017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143858 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ) + 1).toNat

end

end A258993.P11461704542958188017

namespace A258993

/-- `A143858((n-1)%(n+1)+1)` -/
def P11461704542958188017.Spec : Prop :=
  ∀ n, P11461704542958188017.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P15387711886134765565

`A370233(n)/A085478(n)`
-/

namespace A258993.P15387711886134765565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370233 n : ℚ) / (A085478 n : ℚ)

end

end A258993.P15387711886134765565

namespace A258993

/-- `A370233(n)/A085478(n)` -/
def P15387711886134765565.Spec : Prop :=
  ∀ n, P15387711886134765565.a n = (A258993 (n + 1) : ℚ)

end A258993

/-! ## A258993.P279255688735339047

`A102426(A063657(n+1))`
-/

namespace A258993.P279255688735339047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102426 (A063657 (n + 1)).toNat

end

end A258993.P279255688735339047

namespace A258993

/-- `A102426(A063657(n+1))` -/
def P279255688735339047.Spec : Prop :=
  ∀ n, P279255688735339047.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P6461369780964485382

`A098925(A217575(n+1))`
-/

namespace A258993.P6461369780964485382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098925 (A217575 (n + 1)).toNat

end

end A258993.P6461369780964485382

namespace A258993

/-- `A098925(A217575(n+1))` -/
def P6461369780964485382.Spec : Prop :=
  ∀ n, P6461369780964485382.a n = A258993 (n + 1)

end A258993

/-! ## A258993.P13105279928628314189

`(row(n)+1+col(n))!/((row(n)+1-col(n))!*(2*col(n))!)`
-/

namespace A258993.P13105279928628314189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triRow n + 1 + SequenceMachineLib.triCol n) : ℚ) / (Nat.factorial ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat * Nat.factorial (2 * SequenceMachineLib.triCol n) : ℚ)

end

end A258993.P13105279928628314189

namespace A258993

/-- `(row(n)+1+col(n))!/((row(n)+1-col(n))!*(2*col(n))!)` -/
def P13105279928628314189.Spec : Prop :=
  ∀ n, P13105279928628314189.a n = (A258993 (n + 1) : ℚ)

end A258993

/-!
# A258994: E.g.f.: A'(x) = 1 + A(x)^6, with A(0)=1.

The programs for A258994, there is no canonical definition to state claims against.
-/

/-! ## A258994.P14906692875656089107

`A250246(A265265(∑[n]))`
-/

namespace A258994.P14906692875656089107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A265265 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A258994.P14906692875656089107

/-!
# A258995: Third pi-based antiderivative of n: the least m such that A258851^3(m) equals n.

The programs for A258995, there is no canonical definition to state claims against.
-/

/-! ## A258995.P8689152363128600835

`fo[A258853(n)]`
-/

namespace A258995.P8689152363128600835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258853 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A258995.P8689152363128600835

/-! ## A258995.P11875888721031204843

`A259016(∑[n+4]+2)`
-/

namespace A258995.P11875888721031204843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259016 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A258995.P11875888721031204843

/-!
# A258996: Permutation of the positive integers: this permutation transforms the enumeration system of positive irreducible fractions A002487/A002487' (Calkin-Wilf) into the enumeration system A162911/A162912 (Drib), and vice versa.

The programs for A258996, the canonical program `A258996.P1766384816688748904` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258996 has offset 1).

The definition of A258996 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258996.P3095841607554359740

`A284447(2*(1+n))/2`
-/

namespace A258996.P3095841607554359740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284447 (2 * (1 + n)) : ℚ) / 2

end

end A258996.P3095841607554359740

namespace A258996

/-- `A284447(2*(1+n))/2` -/
def P3095841607554359740.Spec : Prop :=
  ∀ n, P3095841607554359740.a n = (A258996 (n + 1) : ℚ)

end A258996

/-! ## A258996.P14174505279868838390

`A284447(A092569(n+1))`
-/

namespace A258996.P14174505279868838390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284447 (A092569 (n + 1)).toNat

end

end A258996.P14174505279868838390

namespace A258996

/-- `A284447(A092569(n+1))` -/
def P14174505279868838390.Spec : Prop :=
  ∀ n, P14174505279868838390.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P17583132003231927992

`A284459(A231550(n+1))`
-/

namespace A258996.P17583132003231927992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284459 (A231550 (n + 1)).toNat

end

end A258996.P17583132003231927992

namespace A258996

/-- `A284459(A231550(n+1))` -/
def P17583132003231927992.Spec : Prop :=
  ∀ n, P17583132003231927992.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P6472771074855236002

`A372358(2*(n+1))+A372358(n+1)`
-/

namespace A258996.P6472771074855236002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372358 (2 * (n + 1)) + A372358 (n + 1)

end

end A258996.P6472771074855236002

namespace A258996

/-- `A372358(2*(n+1))+A372358(n+1)` -/
def P6472771074855236002.Spec : Prop :=
  ∀ n, P6472771074855236002.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P4625654104438393029

`A054429(2*a(floor((n+1)/2)-1)+1-(n+1)%2)` with `a(0)=1`
-/

namespace A258996.P4625654104438393029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054429 (2 * a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat + 1 - (((n + 1) % 2 : ℕ) : ℤ)).toNat

end

end A258996.P4625654104438393029

namespace A258996

/-- `A054429(2*a(floor((n+1)/2)-1)+1-(n+1)%2)` -/
def P4625654104438393029.Spec : Prop :=
  ∀ n, P4625654104438393029.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P17136060416836337079

`A332769(A054429(n+1))`
-/

namespace A258996.P17136060416836337079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332769 (A054429 (n + 1)).toNat

end

end A258996.P17136060416836337079

namespace A258996

/-- `A332769(A054429(n+1))` -/
def P17136060416836337079.Spec : Prop :=
  ∀ n, P17136060416836337079.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P8368190679387798381

`A231551(A284460(n+1))`
-/

namespace A258996.P8368190679387798381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231551 (A284460 (n + 1)).toNat

end

end A258996.P8368190679387798381

namespace A258996

/-- `A231551(A284460(n+1))` -/
def P8368190679387798381.Spec : Prop :=
  ∀ n, P8368190679387798381.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P8473493253681615348

`A341916(A340250(n+1))`
-/

namespace A258996.P8473493253681615348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341916 (A340250 (n + 1)).toNat

end

end A258996.P8473493253681615348

namespace A258996

/-- `A341916(A340250(n+1))` -/
def P8473493253681615348.Spec : Prop :=
  ∀ n, P8473493253681615348.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P1565256082221857391

`xor(A092323(n+1), A332769(n+1))`
-/

namespace A258996.P1565256082221857391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A092323 (n + 1)) (A332769 (n + 1))

end

end A258996.P1565256082221857391

namespace A258996

/-- `xor(A092323(n+1), A332769(n+1))` -/
def P1565256082221857391.Spec : Prop :=
  ∀ n, P1565256082221857391.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P1766384816688748904

`A059893(A258746(A059893(n+1)))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A258996

/-- `A059893(A258746(A059893(n+1)))` -/
def P1766384816688748904.Spec : Prop :=
  ∀ n, P1766384816688748904.a n = A258996 (n + 1)

theorem P1766384816688748904.correct : P1766384816688748904.Spec := by
  intro n
  simp only [A258996, Nat.add_sub_cancel]

end A258996

/-! ## A258996.P8783434805580141002

`A092569(A065190(A332769(n+1)))`
-/

namespace A258996.P8783434805580141002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092569 (A065190 (A332769 (n + 1)).toNat).toNat

end

end A258996.P8783434805580141002

namespace A258996

/-- `A092569(A065190(A332769(n+1)))` -/
def P8783434805580141002.Spec : Prop :=
  ∀ n, P8783434805580141002.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P778691056087632929

`A154437(A231550(A231550(A154437(n+1))))`
-/

namespace A258996.P778691056087632929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154437 (A231550 (A231550 (A154437 (n + 1)).toNat).toNat).toNat

end

end A258996.P778691056087632929

namespace A258996

/-- `A154437(A231550(A231550(A154437(n+1))))` -/
def P778691056087632929.Spec : Prop :=
  ∀ n, P778691056087632929.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P5262545957749526157

`A284460(n+1)+A284460(A332769(n+1))-A332769(n+1)`
-/

namespace A258996.P5262545957749526157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284460 (n + 1) + (A284460 (A332769 (n + 1)).toNat - A332769 (n + 1))

end

end A258996.P5262545957749526157

namespace A258996

/-- `A284460(n+1)+A284460(A332769(n+1))-A332769(n+1)` -/
def P5262545957749526157.Spec : Prop :=
  ∀ n, P5262545957749526157.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P7243057835639606068

`A332769(2*n+3)/2`
-/

namespace A258996.P7243057835639606068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332769 (2 * n + 3) : ℚ) / 2

end

end A258996.P7243057835639606068

namespace A258996

/-- `A332769(2*n+3)/2` -/
def P7243057835639606068.Spec : Prop :=
  ∀ n, P7243057835639606068.a n = (A258996 (n + 1) : ℚ)

end A258996

/-! ## A258996.P2391272283820453647

`A154437(A153153(n+1))`
-/

namespace A258996.P2391272283820453647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154437 (A153153 (n + 1)).toNat

end

end A258996.P2391272283820453647

namespace A258996

/-- `A154437(A153153(n+1))` -/
def P2391272283820453647.Spec : Prop :=
  ∀ n, P2391272283820453647.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P15669506139554139015

`A153154(A154438(n+1))`
-/

namespace A258996.P15669506139554139015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153154 (A154438 (n + 1)).toNat

end

end A258996.P15669506139554139015

namespace A258996

/-- `A153154(A154438(n+1))` -/
def P15669506139554139015.Spec : Prop :=
  ∀ n, P15669506139554139015.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P2585137415127056810

`A231551(n+1)+A153154(n+1)-A332769(n+1)`
-/

namespace A258996.P2585137415127056810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231551 (n + 1) + A153154 (n + 1) - A332769 (n + 1)

end

end A258996.P2585137415127056810

namespace A258996

/-- `A231551(n+1)+A153154(n+1)-A332769(n+1)` -/
def P2585137415127056810.Spec : Prop :=
  ∀ n, P2585137415127056810.a n = A258996 (n + 1)

end A258996

/-! ## A258996.P13662071453577069365

`A258746(A284447(A165199(A065190(n+1))))`
-/

namespace A258996.P13662071453577069365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258746 (A284447 (A165199 (A065190 (n + 1)).toNat).toNat).toNat

end

end A258996.P13662071453577069365

namespace A258996

/-- `A258746(A284447(A165199(A065190(n+1))))` -/
def P13662071453577069365.Spec : Prop :=
  ∀ n, P13662071453577069365.a n = A258996 (n + 1)

end A258996

/-!
# A258997: A(n,k) = pi-based antiderivative of n^k; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A258997, there is no canonical definition to state claims against.
-/

/-! ## A258997.P6891278223311297375

`A258851(col(n)^(row(n)-col(n)))`
-/

namespace A258997.P6891278223311297375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258851 (SequenceMachineLib.roundAway ((SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ))).toNat

end

end A258997.P6891278223311297375

/-!
# A258998: a(n) = -(-1)^n if n = k^2 for positive integer k, otherwise 0.

The programs for A258998, the canonical program `A258998.P12736834426368686172` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A258998 has offset 0).

The definition of A258998 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A258998.P10605785274665964686

`∑{d}[n, -(-1)^#]%2`
-/

namespace A258998.P10605785274665964686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ d ∈ Nat.divisors (f1 n), (-((-1) ^ d))) 2

end

end A258998.P10605785274665964686

namespace A258998

/-- `∑{d}[n, -(-1)^#]%2` -/
def P10605785274665964686.Spec : Prop :=
  ∀ n, P10605785274665964686.a n = A258998 n

end A258998

/-! ## A258998.P12337566524949987592

`n-xor(char[(n+1)²], n)`
-/

namespace A258998.P12337566524949987592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.xor (if ∃ j, f1 j = n then 1 else 0) n : ℤ)

end

end A258998.P12337566524949987592

namespace A258998

/-- `n-xor(char[(n+1)²], n)` -/
def P12337566524949987592.Spec : Prop :=
  ∀ n, P12337566524949987592.a n = A258998 n

end A258998

/-! ## A258998.P18400964571087470758

`(-char[(1+n)²])^(n+1)`
-/

namespace A258998.P18400964571087470758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) ^ (n + 1)

end

end A258998.P18400964571087470758

namespace A258998

/-- `(-char[(1+n)²])^(n+1)` -/
def P18400964571087470758.Spec : Prop :=
  ∀ n, P18400964571087470758.a n = A258998 n

end A258998

/-! ## A258998.P12530787279218083892

`Δ[floor(n/sqrt(n+1))%2]`
-/

namespace A258998.P12530787279218083892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℝ) / Real.sqrt (n + 1 : ℝ)⌋ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A258998.P12530787279218083892

namespace A258998

/-- `Δ[floor(n/sqrt(n+1))%2]` -/
def P12530787279218083892.Spec : Prop :=
  ∀ n, P12530787279218083892.a n = A258998 n

end A258998

/-! ## A258998.P11039675423082191518

`Δ[gcd(2, ceil(sqrt(n)))]%(n+1)`
-/

namespace A258998.P11039675423082191518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 ⌈Real.sqrt (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (n + 1 : ℤ)

end

end A258998.P11039675423082191518

namespace A258998

/-- `Δ[gcd(2, ceil(sqrt(n)))]%(n+1)` -/
def P11039675423082191518.Spec : Prop :=
  ∀ n, P11039675423082191518.a n = A258998 n

end A258998

/-! ## A258998.P16040755546260000601

`(-1)^n*char[comp[xor(n, -4)²]]-(-1)^n`
-/

namespace A258998.P16040755546260000601
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-4) ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - (-1) ^ n

end

end A258998.P16040755546260000601

namespace A258998

/-- `(-1)^n*char[comp[xor(n, -4)²]]-(-1)^n` -/
def P16040755546260000601.Spec : Prop :=
  ∀ n, P16040755546260000601.a n = A258998 n

end A258998

/-! ## A258998.P13635938536724006538

`Δ[A040001(ceil(sqrt(n)))]`
-/

namespace A258998.P13635938536724006538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 ⌈Real.sqrt (n : ℝ)⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A258998.P13635938536724006538

namespace A258998

/-- `Δ[A040001(ceil(sqrt(n)))]` -/
def P13635938536724006538.Spec : Prop :=
  ∀ n, P13635938536724006538.a n = A258998 n

end A258998

/-! ## A258998.P12736834426368686172

`Δ[A266253(abs(3-n))]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A258998

/-- `Δ[A266253(abs(3-n))]` -/
def P12736834426368686172.Spec : Prop :=
  ∀ n, P12736834426368686172.a n = A258998 n

theorem P12736834426368686172.correct : P12736834426368686172.Spec := by
  intro n
  simp only [A258998]

end A258998

/-! ## A258998.P15325590551891998220

`A062157(n*char[n²])`
-/

namespace A258998.P15325590551891998220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A258998.P15325590551891998220

namespace A258998

/-- `A062157(n*char[n²])` -/
def P15325590551891998220.Spec : Prop :=
  ∀ n, P15325590551891998220.a n = A258998 n

end A258998

/-! ## A258998.P10602511675718805627

`Δ[A000035(∑[char[(n+1)²+1]])]`
-/

namespace A258998.P10602511675718805627
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + 1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A258998.P10602511675718805627

namespace A258998

/-- `Δ[A000035(∑[char[(n+1)²+1]])]` -/
def P10602511675718805627.Spec : Prop :=
  ∀ n, P10602511675718805627.a n = A258998 n

end A258998

/-! ## A258998.P8305100521669618050

`A132380(A246631(n))`
-/

namespace A258998.P8305100521669618050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132380 (A246631 n).toNat

end

end A258998.P8305100521669618050

namespace A258998

/-- `A132380(A246631(n))` -/
def P8305100521669618050.Spec : Prop :=
  ∀ n, P8305100521669618050.a n = A258998 n

end A258998

/-! ## A258998.P16363358898392890733

`A266434(n)-A267034(n)`
-/

namespace A258998.P16363358898392890733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 n - A267034 n

end

end A258998.P16363358898392890733

namespace A258998

/-- `A266434(n)-A267034(n)` -/
def P16363358898392890733.Spec : Prop :=
  ∀ n, P16363358898392890733.a n = A258998 n

end A258998

/-! ## A258998.P3807082175711712050

`A010052(n)*A062157(n)`
-/

namespace A258998.P3807082175711712050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 n * A062157 n

end

end A258998.P3807082175711712050

namespace A258998

/-- `A010052(n)*A062157(n)` -/
def P3807082175711712050.Spec : Prop :=
  ∀ n, P3807082175711712050.a n = A258998 n

end A258998

/-! ## A258998.P14239304491675681330

`A214304(A037213(n)²)-1`
-/

namespace A258998.P14239304491675681330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214304 (A037213 n ^ 2).toNat - 1

end

end A258998.P14239304491675681330

namespace A258998

/-- `A214304(A037213(n)²)-1` -/
def P14239304491675681330.Spec : Prop :=
  ∀ n, P14239304491675681330.a n = A258998 n

end A258998

/-! ## A258998.P16573034521794766595

`(A000007(n)-A002448(n))/2`
-/

namespace A258998.P16573034521794766595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000007 n - A002448 n : ℚ) / 2

end

end A258998.P16573034521794766595

namespace A258998

/-- `(A000007(n)-A002448(n))/2` -/
def P16573034521794766595.Spec : Prop :=
  ∀ n, P16573034521794766595.a n = (A258998 n : ℚ)

end A258998

/-! ## A258998.P7659714098050818951

`A267034(n+1)-A266982(n+1)`
-/

namespace A258998.P7659714098050818951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267034 (n + 1) - A266982 (n + 1)

end

end A258998.P7659714098050818951

namespace A258998

/-- `A267034(n+1)-A266982(n+1)` -/
def P7659714098050818951.Spec : Prop :=
  ∀ n, P7659714098050818951.a n = A258998 n

end A258998

/-! ## A258998.P13555476481381892182

`A266434(n)-A266434(A020703(n+1))`
-/

namespace A258998.P13555476481381892182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 n - A266434 (A020703 (n + 1)).toNat

end

end A258998.P13555476481381892182

namespace A258998

/-- `A266434(n)-A266434(A020703(n+1))` -/
def P13555476481381892182.Spec : Prop :=
  ∀ n, P13555476481381892182.a n = A258998 n

end A258998

/-! ## A258998.P2866145193113611815

`(A000035(n)-A322996(n))*A010052(n)`
-/

namespace A258998.P2866145193113611815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n - A322996 n) * A010052 n

end

end A258998.P2866145193113611815

namespace A258998

/-- `(A000035(n)-A322996(n))*A010052(n)` -/
def P2866145193113611815.Spec : Prop :=
  ∀ n, P2866145193113611815.a n = A258998 n

end A258998

/-! ## A258998.P11583242428065794350

`(A010052(n+1)-A033999(n))*A010052(n)`
-/

namespace A258998.P11583242428065794350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A010052 (n + 1) - A033999 n) * A010052 n

end

end A258998.P11583242428065794350

namespace A258998

/-- `(A010052(n+1)-A033999(n))*A010052(n)` -/
def P11583242428065794350.Spec : Prop :=
  ∀ n, P11583242428065794350.a n = A258998 n

end A258998

/-! ## A258998.P5652847159271707137

`(A000035(n)-A323158(n+1))*A010052(n)`
-/

namespace A258998.P5652847159271707137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n - A323158 (n + 1)) * A010052 n

end

end A258998.P5652847159271707137

namespace A258998

/-- `(A000035(n)-A323158(n+1))*A010052(n)` -/
def P5652847159271707137.Spec : Prop :=
  ∀ n, P5652847159271707137.a n = A258998 n

end A258998

/-!
# A258999: Number of (n+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A258999, there is no canonical definition to state claims against.
-/

/-! ## A258999.P13301903039732299678

`A259006((n+1)²+n²)`
-/

namespace A258999.P13301903039732299678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 ((n + 1) ^ 2 + n ^ 2)

end

end A258999.P13301903039732299678

