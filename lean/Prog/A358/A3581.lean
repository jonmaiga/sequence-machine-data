import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C006
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_ring
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A358100: a(n) is the smallest integer that has exactly n divisors whose decimal digits are in strictly decreasing order.

The programs for A358100, there is no canonical definition to state claims against.
-/

/-! ## A358100.P7254248222148172188

`fo[A358099(n+1)-1]+1`
-/

namespace A358100.P7254248222148172188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358099 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358100.P7254248222148172188

/-! ## A358100.P3585291934239372030

`record[A238745(A008804(n))]`
-/

namespace A358100.P3585291934239372030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238745 (A008804 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358100.P3585291934239372030

/-! ## A358100.P6889552684364948002

`A000005(∏[A290585(n+1)])`
-/

namespace A358100.P6889552684364948002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A358100.P6889552684364948002

/-!
# A358101: Positions of records in A358099, i.e., integers whose number of divisors whose decimal digits are in strictly decreasing order sets a new record.

The programs for A358101, there is no canonical definition to state claims against.
-/

/-! ## A358101.P6963564989022459937

`A358100(record[A358099(n+1)])`
-/

namespace A358101.P6963564989022459937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358100 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A358101.P6963564989022459937

/-! ## A358101.P17743841553810742727

`record[gcd(A028976(2*n+1), A062857(n+1))]`
-/

namespace A358101.P17743841553810742727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028976 (2 * n + 1)) (A062857 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358101.P17743841553810742727

/-! ## A358101.P11158716484259383701

`record[gcd((A074803(n+1)+1)!, A295012(n+1))]`
-/

namespace A358101.P11158716484259383701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.factorial (A074803 (n + 1) + 1).toNat : ℤ) (A295012 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358101.P11158716484259383701

/-! ## A358101.P6566417065512826988

`∑[A322483(∏[∑{d}[n+1, #*#%2]])]`
-/

namespace A358101.P6566417065512826988
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d * (d % 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322483 (∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358101.P6566417065512826988

/-! ## A358101.P8322003717613657127

`A271647(A259393(n))`
-/

namespace A358101.P8322003717613657127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271647 (A259393 n).toNat

end

end A358101.P8322003717613657127

/-!
# A358103: Quotient of the n-th divisible pair, where pairs are ordered by Heinz number. Quotient of prime indices of A318990(n).

The programs for A358103, there is no canonical definition to state claims against.
-/

/-! ## A358103.P10948901139618803750

`A358104(n+1)/A358105(n+1)`
-/

namespace A358103.P10948901139618803750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358104 (n + 1) : ℚ) / (A358105 (n + 1) : ℚ)

end

end A358103.P10948901139618803750

/-! ## A358103.P1530609087905734111

`A316431(A318990(n+1))`
-/

namespace A358103.P1530609087905734111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316431 (A318990 (n + 1)).toNat

end

end A358103.P1530609087905734111

/-! ## A358103.P5487082223431530716

`A358104(n+1)/A289508(A318990(n+1))`
-/

namespace A358103.P5487082223431530716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358104 (n + 1) : ℚ) / (A289508 (A318990 (n + 1)).toNat : ℚ)

end

end A358103.P5487082223431530716

/-! ## A358103.P9137604166700645820

`A112382(A043318(n+1))`
-/

namespace A358103.P9137604166700645820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112382 (A043318 (n + 1)).toNat

end

end A358103.P9137604166700645820

/-! ## A358103.P5984492592274493343

`A112382(A043317(n+1))`
-/

namespace A358103.P5984492592274493343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112382 (A043317 (n + 1)).toNat

end

end A358103.P5984492592274493343

/-!
# A358104: Unreduced numerator of the n-th divisible pair, where pairs are ordered by Heinz number. Greater prime index of A318990(n).

The programs for A358104, there is no canonical definition to state claims against.
-/

/-! ## A358104.P6213677782733271836

`A358103(n+1)*A358105(n+1)`
-/

namespace A358104.P6213677782733271836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358103 (n + 1) * A358105 (n + 1)

end

end A358104.P6213677782733271836

/-! ## A358104.P17981968945586996834

`A061395(A318990(n+1))`
-/

namespace A358104.P17981968945586996834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A318990 (n + 1)).toNat

end

end A358104.P17981968945586996834

/-! ## A358104.P6083794475781469047

`A316431(2*A318990(1+n))`
-/

namespace A358104.P6083794475781469047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316431 (2 * A318990 (1 + n)).toNat

end

end A358104.P6083794475781469047

/-! ## A358104.P12817051766681357458

`A289508(A318990(n+1))*A358103(n+1)`
-/

namespace A358104.P12817051766681357458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A318990 (n + 1)).toNat * A358103 (n + 1)

end

end A358104.P12817051766681357458

/-! ## A358104.P7693948296054758526

`A065770(∏{p}[A318990(n+1), #])`
-/

namespace A358104.P7693948296054758526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065770 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A358104.P7693948296054758526

/-! ## A358104.P17480899829738120253

`A056239(A318990(n+1))-A358105(n+1)`
-/

namespace A358104.P17480899829738120253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A318990 (n + 1)).toNat - A358105 (n + 1)

end

end A358104.P17480899829738120253

/-! ## A358104.P4007251514128767336

`A290103(2*A318990(n+1))`
-/

namespace A358104.P4007251514128767336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (2 * A318990 (n + 1)).toNat

end

end A358104.P4007251514128767336

/-!
# A358105: Unreduced denominator of the n-th divisible pair, where pairs are ordered by Heinz number. Lesser prime index of A318990(n).

The programs for A358105, there is no canonical definition to state claims against.
-/

/-! ## A358105.P11274058062630288839

`A358104(n+1)/A358103(n+1)`
-/

namespace A358105.P11274058062630288839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358104 (n + 1) : ℚ) / (A358103 (n + 1) : ℚ)

end

end A358105.P11274058062630288839

/-! ## A358105.P4644671914058691767

`A334201(A318990(abs(xor(n, -1))))`
-/

namespace A358105.P4644671914058691767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (A318990 |Int.xor (n : ℤ) (-1)|.toNat).toNat

end

end A358105.P4644671914058691767

/-! ## A358105.P13540608044219194214

`∑{d}[A318990(n+1), A334201(#)]`
-/

namespace A358105.P13540608044219194214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A334201 d

end

end A358105.P13540608044219194214

/-! ## A358105.P1511845882637798350

`A289508(A318990(n+1))`
-/

namespace A358105.P1511845882637798350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A318990 (n + 1)).toNat

end

end A358105.P1511845882637798350

/-! ## A358105.P11974064487938434182

`A055396(A318990(1+n))`
-/

namespace A358105.P11974064487938434182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A318990 (1 + n)).toNat

end

end A358105.P11974064487938434182

/-!
# A358106: Quotient of the n-th divisible pair, where pairs are ordered first by sum and then by denominator.

The programs for A358106, there is no canonical definition to state claims against.
-/

/-! ## A358106.P16987585187024519225

`A208460(n+2)/A027751(n+2)`
-/

namespace A358106.P16987585187024519225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208460 (n + 2) : ℚ) / (A027751 (n + 2) : ℚ)

end

end A358106.P16987585187024519225

/-! ## A358106.P1344130577806404669

`A025581(eq[0, A307079(n)])`
-/

namespace A358106.P1344130577806404669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A358106.P1344130577806404669

/-! ## A358106.P18320811506782483907

`A004736(lt[1, A127094(n+1)]+1)-1`
-/

namespace A358106.P18320811506782483907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) - 1

end

end A358106.P18320811506782483907

/-! ## A358106.P6616379135946216906

`A113881(eq[n+1, A286101(n+1)]+1)`
-/

namespace A358106.P6616379135946216906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A358106.P6616379135946216906

/-! ## A358106.P1438774534309676422

`A208460(n+2)/gcd(A136181(n+2), A208460(n+2))`
-/

namespace A358106.P1438774534309676422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208460 (n + 2) : ℚ) / (Int.gcd (A136181 (n + 2)) (A208460 (n + 2)) : ℚ)

end

end A358106.P1438774534309676422

/-!
# A358107: Number of unlabeled trees covering 2n nodes, n+1 of which are leaves.

The programs for A358107, there is no canonical definition to state claims against.
-/

/-! ## A358107.P8035833016654281629

`A055290(∑[4*n]+2)`
-/

namespace A358107.P8035833016654281629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055290 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A358107.P8035833016654281629

/-! ## A358107.P5200494396705383560

`A165489(n+1)+A052123(A261919(n))`
-/

namespace A358107.P5200494396705383560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165489 (n + 1) + A052123 (A261919 n).toNat

end

end A358107.P5200494396705383560

/-!
# A358110: Indices of the harmonic numbers in the Stern-Brocot sequence (A002487).

The programs for A358110, there is no canonical definition to state claims against.
-/

/-! ## A358110.P2103076213679281198

`A002050(n)*A018426(A001349(n))`
-/

namespace A358110.P2103076213679281198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002050 n * A018426 (A001349 n).toNat

end

end A358110.P2103076213679281198

/-!
# A358113: a(n) = 16^n * Sum_{k=0..n} (-1)^k * binomial(1/2, k)^2 * binomial(n, k).

The programs for A358113, there is no canonical definition to state claims against.
-/

/-! ## A358113.P12611417196614609537

`A102376(n)*A358695(n)`
-/

namespace A358113.P12611417196614609537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102376 n * A358695 n

end

end A358113.P12611417196614609537

/-! ## A358113.P13987923023304957974

`A001316(n)²*A358695(n)`
-/

namespace A358113.P13987923023304957974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n ^ 2 * A358695 n

end

end A358113.P13987923023304957974

/-! ## A358113.P16406221459251928291

`A000302(A000120(n))*A358695(n)`
-/

namespace A358113.P16406221459251928291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (A000120 n).toNat * A358695 n

end

end A358113.P16406221459251928291

/-!
# A358114: a(n) = [x^n] (16*x*(32*x - 3) + 1)^(-1/2).

The programs for A358114, the canonical program `A358114.P6297955220661992723` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358114 has offset 0).

The definition of A358114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358114.P14289098302012034097

`4^n*A098410(n)`
-/

namespace A358114.P14289098302012034097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A098410 n

end

end A358114.P14289098302012034097

namespace A358114

/-- `4^n*A098410(n)` -/
def P14289098302012034097.Spec : Prop :=
  ∀ n, P14289098302012034097.a n = A358114 n

end A358114

/-! ## A358114.P6297955220661992723

`(24*(2*n-1)*a(n-1)-512*(n-1)*a(n-2))/n` with `a(0)=1, a(1)=24`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A358114

/-- `(24*(2*n-1)*a(n-1)-512*(n-1)*a(n-2))/n` -/
def P6297955220661992723.Spec : Prop :=
  ∀ n, P6297955220661992723.a n = (A358114 n : ℚ)

end A358114

/-! ## A358114.P8740170909320543128

`A098410(n)*A213173(2*n)`
-/

namespace A358114.P8740170909320543128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098410 n * A213173 (2 * n)

end

end A358114.P8740170909320543128

namespace A358114

/-- `A098410(n)*A213173(2*n)` -/
def P8740170909320543128.Spec : Prop :=
  ∀ n, P8740170909320543128.a n = A358114 n

end A358114

/-! ## A358114.P13419447938103331981

`A098410(n)*A141531(n+2)²`
-/

namespace A358114.P13419447938103331981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098410 n * A141531 (n + 2) ^ 2

end

end A358114.P13419447938103331981

namespace A358114

/-- `A098410(n)*A141531(n+2)²` -/
def P13419447938103331981.Spec : Prop :=
  ∀ n, P13419447938103331981.a n = A358114 n

end A358114

/-! ## A358114.P10029638395370087538

`A098410(n)/2*A000079(2*n+1)`
-/

namespace A358114.P10029638395370087538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098410 n : ℚ) / 2 * (A000079 (2 * n + 1) : ℚ)

end

end A358114.P10029638395370087538

namespace A358114

/-- `A098410(n)/2*A000079(2*n+1)` -/
def P10029638395370087538.Spec : Prop :=
  ∀ n, P10029638395370087538.a n = (A358114 n : ℚ)

end A358114

/-! ## A358114.P6384120357299024462

`A000079(n)²*A292627(A161680(n+8)-7)`
-/

namespace A358114.P6384120357299024462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n ^ 2 * A292627 (A161680 (n + 8) - 7).toNat

end

end A358114.P6384120357299024462

namespace A358114

/-- `A000079(n)²*A292627(A161680(n+8)-7)` -/
def P6384120357299024462.Spec : Prop :=
  ∀ n, P6384120357299024462.a n = A358114 n

end A358114

/-! ## A358114.P2483111874443508101

`A000079(2*n)*A292627(A161680(n+8)-7)`
-/

namespace A358114.P2483111874443508101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n) * A292627 (A161680 (n + 8) - 7).toNat

end

end A358114.P2483111874443508101

namespace A358114

/-- `A000079(2*n)*A292627(A161680(n+8)-7)` -/
def P2483111874443508101.Spec : Prop :=
  ∀ n, P2483111874443508101.a n = A358114 n

end A358114

/-!
# A358118: a(n) = Sum_{j=0..n} (-1)^j*binomial(2*n - j, j)*c(n - j + 1)^2, where c(n) is the n-th Catalan number.

The programs for A358118, there is no canonical definition to state claims against.
-/

/-! ## A358118.P4348222773002276179

`A358119(n)-A187254(n)`
-/

namespace A358118.P4348222773002276179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358119 n - A187254 n

end

end A358118.P4348222773002276179

/-! ## A358118.P11656798281046489277

`A358119(n)-A187253(n*Δ[n²])`
-/

namespace A358118.P11656798281046489277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358119 n - A187253 ((n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A358118.P11656798281046489277

/-!
# A358119: a(n) = Sum_{j=0..n} (-1)^j*binomial(2*n - j, j)*c(n - j)*c(n - j + 2), where c(n) is the n-th Catalan number.

The programs for A358119, there is no canonical definition to state claims against.
-/

/-! ## A358119.P6537245837213834641

`A358118(n)+A187254(n)`
-/

namespace A358119.P6537245837213834641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358118 n + A187254 n

end

end A358119.P6537245837213834641

/-! ## A358119.P951262026464747620

`A358118(n)+A187253(C(Δ[n²], 2))`
-/

namespace A358119.P951262026464747620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358118 n + A187253 (Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2)

end

end A358119.P951262026464747620

/-! ## A358119.P1973557565160001836

`A358118(n)+A187253(n*Δ[n²])`
-/

namespace A358119.P1973557565160001836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358118 n + A187253 ((n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A358119.P1973557565160001836

/-!
# A358120: Partial inventory of positions as an irregular table; rows 1 and 2 contain 1, for n > 2, row n contains the 1-based positions of 1's, followed by the positions of 2's, 3's, etc. in rows n-1 and n-2 flattened.

The programs for A358120, there is no canonical definition to state claims against.
-/

/-! ## A358120.P1094257508922651534

`A358143(n+2)-A087172(n+1)`
-/

namespace A358120.P1094257508922651534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358143 (n + 2) - A087172 (n + 1)

end

end A358120.P1094257508922651534

/-! ## A358120.P6251332846516305080

`A358143(n+2)-A000045(∑[A010056(n+1)]+1)`
-/

namespace A358120.P6251332846516305080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010056 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358143 (n + 2) - A000045 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A358120.P6251332846516305080

/-! ## A358120.P13908122713086833762

`A358143(n+2)-A000045(A131234(n+2))`
-/

namespace A358120.P13908122713086833762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358143 (n + 2) - A000045 (A131234 (n + 2)).toNat

end

end A358120.P13908122713086833762

/-! ## A358120.P17060904335888922442

`A250007(A048704(n+3)²)`
-/

namespace A358120.P17060904335888922442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250007 (A048704 (n + 3) ^ 2).toNat

end

end A358120.P17060904335888922442

/-!
# A358121: Distinct values of A358085, in order of appearance.

The programs for A358121, there is no canonical definition to state claims against.
-/

/-! ## A358121.P13912677473660849266

`fo[A358140(n+1)-1]+1`
-/

namespace A358121.P13912677473660849266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358140 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358121.P13912677473660849266

/-!
# A358122: Distinct values of A358086, in order of appearance.

The programs for A358122, there is no canonical definition to state claims against.
-/

/-! ## A358122.P15734857557751583357

`fo[A358141(n+1)-1]+1`
-/

namespace A358122.P15734857557751583357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358141 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358122.P15734857557751583357

/-! ## A358122.P11653816651829144255

`A215366(n)-A086078(A296776(n))`
-/

namespace A358122.P11653816651829144255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215366 n - A086078 (A296776 n).toNat

end

end A358122.P11653816651829144255

/-! ## A358122.P2639773016857376447

`A334433(n)-A102683(A367462(n))`
-/

namespace A358122.P2639773016857376447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334433 n - A102683 (A367462 n).toNat

end

end A358122.P2639773016857376447

/-! ## A358122.P30776812188444887

`A215366(n)-A025442(A362297(2*(n+1)))`
-/

namespace A358122.P30776812188444887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215366 n - A025442 (A362297 (2 * (n + 1))).toNat

end

end A358122.P30776812188444887

/-! ## A358122.P13173157813868210569

`A215366(n)-floor((A066032(A002531(n))+1)/4)`
-/

namespace A358122.P13173157813868210569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215366 n - ⌊(A066032 (A002531 n).toNat + 1 : ℚ) / 4⌋

end

end A358122.P13173157813868210569

/-!
# A358123: Distinct values of A358090, in order of appearance.

The programs for A358123, there is no canonical definition to state claims against.
-/

/-! ## A358123.P15248637964656428789

`fo[A358142(n+1)-1]+1`
-/

namespace A358123.P15248637964656428789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358142 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358123.P15248637964656428789

/-!
# A358124: Distinct values of A358120, in order of appearance.

The programs for A358124, there is no canonical definition to state claims against.
-/

/-! ## A358124.P5453680103649491359

`fo[A358143(n+1)-1]+1`
-/

namespace A358124.P5453680103649491359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358143 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358124.P5453680103649491359

/-!
# A358125: Triangle read by rows: T(n, k) = 2^n - 2^(n-k-1) - 2^k, 0 <= k <= n-1.

The programs for A358125, the canonical program `A358125.P18283296431136332645` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358125 has offset 1).

The definition of A358125 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A358125.anchor (n : ℕ) : (A358125 (n + 1) : ℚ) = (2 ^ (SequenceMachineLib.triRow n + 1) : ℚ) - (2 : ℚ) ^ ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ) - 1 : ℤ) - (2 ^ SequenceMachineLib.triCol n : ℚ)` in `Proof.A358.A358125`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A358125.P18283296431136332645

`2^(row(n)+1)-2^(row(n)+1-col(n)-1)-2^col(n)`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A358125

/-- `2^(row(n)+1)-2^(row(n)+1-col(n)-1)-2^col(n)` -/
def P18283296431136332645.Spec : Prop :=
  ∀ n, P18283296431136332645.a n = (A358125 (n + 1) : ℚ)

end A358125

/-! ## A358125.P15787947993100371350

`or(2*T(n-1,k)+2*T(n-1,k-1)-4*T(n-2,k-1), abs(Δ[T(n-1,k)²]))` with `a(0)=0, a(1)=1`
-/

namespace A358125.P15787947993100371350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.lor (2 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n - 4 * SequenceMachineLib.triUp2Left a n) |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A358125.P15787947993100371350

namespace A358125

/-- `or(2*T(n-1,k)+2*T(n-1,k-1)-4*T(n-2,k-1), abs(Δ[T(n-1,k)²]))` -/
def P15787947993100371350.Spec : Prop :=
  ∀ n, P15787947993100371350.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P17255130020649777952

`2^(row(n)+1)-(2^col(n)+2^(row(n)-col(n)))`
-/

namespace A358125.P17255130020649777952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.triRow n + 1) : ℚ) - ((2 ^ SequenceMachineLib.triCol n : ℚ) + (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ))

end

end A358125.P17255130020649777952

namespace A358125

/-- `2^(row(n)+1)-(2^col(n)+2^(row(n)-col(n)))` -/
def P17255130020649777952.Spec : Prop :=
  ∀ n, P17255130020649777952.a n = (A358125 (n + 1) : ℚ)

end A358125

/-! ## A358125.P873135518278599766

`floor(A143088(n)/2)`
-/

namespace A358125.P873135518278599766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A143088 n : ℚ) / 2⌋

end

end A358125.P873135518278599766

namespace A358125

/-- `floor(A143088(n)/2)` -/
def P873135518278599766.Spec : Prop :=
  ∀ n, P873135518278599766.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P10228376537908801010

`A089633(n)+1-2^col(n)`
-/

namespace A358125.P10228376537908801010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 n + 1 - (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A358125.P10228376537908801010

namespace A358125

/-- `A089633(n)+1-2^col(n)` -/
def P10228376537908801010.Spec : Prop :=
  ∀ n, P10228376537908801010.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P8711841212618983494

`∏[char[∑[n]]+1]-(A131816(n)+1)`
-/

namespace A358125.P8711841212618983494
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (A131816 n + 1)

end

end A358125.P8711841212618983494

namespace A358125

/-- `∏[char[∑[n]]+1]-(A131816(n)+1)` -/
def P8711841212618983494.Spec : Prop :=
  ∀ n, P8711841212618983494.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P9104003776989090443

`∏[char[∑[n+1]]+1]-A176224(n)`
-/

namespace A358125.P9104003776989090443
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A176224 n

end

end A358125.P9104003776989090443

namespace A358125

/-- `∏[char[∑[n+1]]+1]-A176224(n)` -/
def P9104003776989090443.Spec : Prop :=
  ∀ n, P9104003776989090443.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P15670332057334499982

`2^(comp[C(n, 2)]-(n+1))-A271709(n)`
-/

namespace A358125.P15670332057334499982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n + 1 : ℤ) : ℤ) - (A271709 n : ℚ)

end

end A358125.P15670332057334499982

namespace A358125

/-- `2^(comp[C(n, 2)]-(n+1))-A271709(n)` -/
def P15670332057334499982.Spec : Prop :=
  ∀ n, P15670332057334499982.a n = (A358125 (n + 1) : ℚ)

end A358125

/-! ## A358125.P13794673929579127159

`A130328(n)-2^(C(comp[∑[n]]-n, 2)-(n+1))`
-/

namespace A358125.P13794673929579127159
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130328 n : ℚ) - (2 : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ) : ℤ)

end

end A358125.P13794673929579127159

namespace A358125

/-- `A130328(n)-2^(C(comp[∑[n]]-n, 2)-(n+1))` -/
def P13794673929579127159.Spec : Prop :=
  ∀ n, P13794673929579127159.a n = (A358125 (n + 1) : ℚ)

end A358125

/-! ## A358125.P18245719568514644029

`A130328(n)-A130321(n)`
-/

namespace A358125.P18245719568514644029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130328 n - A130321 n

end

end A358125.P18245719568514644029

namespace A358125

/-- `A130328(n)-A130321(n)` -/
def P18245719568514644029.Spec : Prop :=
  ∀ n, P18245719568514644029.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P11347862724879786283

`A140513(n)-A271709(n)`
-/

namespace A358125.P11347862724879786283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140513 n - A271709 n

end

end A358125.P11347862724879786283

namespace A358125

/-- `A140513(n)-A271709(n)` -/
def P11347862724879786283.Spec : Prop :=
  ∀ n, P11347862724879786283.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P16970327636014986161

`A359200(n+1)/A007318(n)`
-/

namespace A358125.P16970327636014986161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A359200 (n + 1) : ℚ) / (A007318 n : ℚ)

end

end A358125.P16970327636014986161

namespace A358125

/-- `A359200(n+1)/A007318(n)` -/
def P16970327636014986161.Spec : Prop :=
  ∀ n, P16970327636014986161.a n = (A358125 (n + 1) : ℚ)

end A358125

/-! ## A358125.P15562029865219079704

`A175332(n+1)-A018900(n+1)`
-/

namespace A358125.P15562029865219079704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175332 (n + 1) - A018900 (n + 1)

end

end A358125.P15562029865219079704

namespace A358125

/-- `A175332(n+1)-A018900(n+1)` -/
def P15562029865219079704.Spec : Prop :=
  ∀ n, P15562029865219079704.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P15547509913241822589

`A164874(n+1)-A099628(n+1)`
-/

namespace A358125.P15547509913241822589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164874 (n + 1) - A099628 (n + 1)

end

end A358125.P15547509913241822589

namespace A358125

/-- `A164874(n+1)-A099628(n+1)` -/
def P15547509913241822589.Spec : Prop :=
  ∀ n, P15547509913241822589.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P9124327860138534912

`A000079(A002024(n+1))-A271709(n)`
-/

namespace A358125.P9124327860138534912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002024 (n + 1)).toNat - A271709 n

end

end A358125.P9124327860138534912

namespace A358125

/-- `A000079(A002024(n+1))-A271709(n)` -/
def P9124327860138534912.Spec : Prop :=
  ∀ n, P9124327860138534912.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P14754299675680174775

`A130324(n)/A059268(n)-A130321(n)`
-/

namespace A358125.P14754299675680174775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130324 n : ℚ) / (A059268 n : ℚ) - (A130321 n : ℚ)

end

end A358125.P14754299675680174775

namespace A358125

/-- `A130324(n)/A059268(n)-A130321(n)` -/
def P14754299675680174775.Spec : Prop :=
  ∀ n, P14754299675680174775.a n = (A358125 (n + 1) : ℚ)

end A358125

/-! ## A358125.P11668542108656806179

`A136318(n+1)-(A271709(n)+A018900(n+1))`
-/

namespace A358125.P11668542108656806179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136318 (n + 1) - (A271709 n + A018900 (n + 1))

end

end A358125.P11668542108656806179

namespace A358125

/-- `A136318(n+1)-(A271709(n)+A018900(n+1))` -/
def P11668542108656806179.Spec : Prop :=
  ∀ n, P11668542108656806179.a n = A358125 (n + 1)

end A358125

/-! ## A358125.P15645607603445594877

`A264596(A089633(n))`
-/

namespace A358125.P15645607603445594877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264596 (A089633 n).toNat

end

end A358125.P15645607603445594877

namespace A358125

/-- `A264596(A089633(n))` -/
def P15645607603445594877.Spec : Prop :=
  ∀ n, P15645607603445594877.a n = A358125 (n + 1)

end A358125

/-!
# A358126: Replace 2^k in binary expansion of n with 2^(2^k).

The programs for A358126, the canonical program `A358126.P18184850716581158338` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358126 has offset 0).

The definition of A358126 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358126.P18184850716581158338

`2*A253317(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A358126

/-- `2*A253317(n+1)` -/
def P18184850716581158338.Spec : Prop :=
  ∀ n, P18184850716581158338.a n = A358126 n

theorem P18184850716581158338.correct : P18184850716581158338.Spec := by
  intro n
  simp only [A358126]

end A358126

/-! ## A358126.P9860987866512609881

`A253317(1+n)+A253317(n+1)`
-/

namespace A358126.P9860987866512609881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253317 (1 + n) + A253317 (n + 1)

end

end A358126.P9860987866512609881

namespace A358126

/-- `A253317(1+n)+A253317(n+1)` -/
def P9860987866512609881.Spec : Prop :=
  ∀ n, P9860987866512609881.a n = A358126 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9860987866512609881.correct : P9860987866512609881.Spec := by
  sequence_tactic Tactics.unfold_ring [A358126] [A358126.P9860987866512609881.a, A358126.P18184850716581158338.a] []

end A358126

/-! ## A358126.P17964151258977989381

`a(n-A053644(n))+2^A053644(n)` with `a(0)=0`
-/

namespace A358126.P17964151258977989381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a ((n : ℤ) - A053644 n).toNat + (2 : ℚ) ^ (A053644 n : ℤ)

end

end A358126.P17964151258977989381

namespace A358126

/-- `a(n-A053644(n))+2^A053644(n)` -/
def P17964151258977989381.Spec : Prop :=
  ∀ n, P17964151258977989381.a n = (A358126 n : ℚ)

end A358126

/-! ## A358126.P9207159645950545602

`∑{p}[A019565(n), A225546(#)]`
-/

namespace A358126.P9207159645950545602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A225546 p

end

end A358126.P9207159645950545602

namespace A358126

/-- `∑{p}[A019565(n), A225546(#)]` -/
def P9207159645950545602.Spec : Prop :=
  ∀ n, P9207159645950545602.a n = A358126 n

end A358126

/-! ## A358126.P7512933536705072272

`2*∑{p}[A019565(n), A059884(#)]`
-/

namespace A358126.P7512933536705072272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A059884 p)

end

end A358126.P7512933536705072272

namespace A358126

/-- `2*∑{p}[A019565(n), A059884(#)]` -/
def P7512933536705072272.Spec : Prop :=
  ∀ n, P7512933536705072272.a n = A358126 n

end A358126

/-! ## A358126.P413917657635329345

`2*∑{p}[A019565(n), A331312(#)]`
-/

namespace A358126.P413917657635329345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A331312 p)

end

end A358126.P413917657635329345

namespace A358126

/-- `2*∑{p}[A019565(n), A331312(#)]` -/
def P413917657635329345.Spec : Prop :=
  ∀ n, P413917657635329345.a n = A358126 n

end A358126

/-! ## A358126.P6842086823666894551

`2*∑{p}[A325094(n), A048675(#)]`
-/

namespace A358126.P6842086823666894551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325094 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A048675 p)

end

end A358126.P6842086823666894551

namespace A358126

/-- `2*∑{p}[A325094(n), A048675(#)]` -/
def P6842086823666894551.Spec : Prop :=
  ∀ n, P6842086823666894551.a n = A358126 n

end A358126

/-! ## A358126.P12309684080114874525

`2*∑{p}[A325094(n), A285330(#)]`
-/

namespace A358126.P12309684080114874525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325094 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A285330 p)

end

end A358126.P12309684080114874525

namespace A358126

/-- `2*∑{p}[A325094(n), A285330(#)]` -/
def P12309684080114874525.Spec : Prop :=
  ∀ n, P12309684080114874525.a n = A358126 n

end A358126

/-!
# A358130: Indices k such that A358128(k) is a square.

The programs for A358130, there is no canonical definition to state claims against.
-/

/-! ## A358130.P3659545867642071821

`eq[A219311(n), A259776(A003961(n+4))]`
-/

namespace A358130.P3659545867642071821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219311 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259776 (A003961 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358130.P3659545867642071821

/-!
# A358131: Triangle T(n,k) read by rows, where each row lists the value of n coins, in cents, using k dimes (10 cents) and n-k quarters (25 cents).

The programs for A358131, the canonical program `A358131.P9887065571358924823` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358131 has offset 0).

The definition of A358131 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358131.P9887065571358924823

`10*col(n)+25*(row(n)-col(n))`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A358131

/-- `10*col(n)+25*(row(n)-col(n))` -/
def P9887065571358924823.Spec : Prop :=
  ∀ n, P9887065571358924823.a n = A358131 n

theorem P9887065571358924823.correct : P9887065571358924823.Spec := by
  intro n
  simp only [A358131]

end A358131

/-!
# A358134: Triangle read by rows whose n-th row lists the partial sums of the n-th composition in standard order (row n of A066099).

The programs for A358134, there is no canonical definition to state claims against.
-/

/-! ## A358134.P3072925771646597452

`A097848(A272919(n+1)+A062383(n))`
-/

namespace A358134.P3072925771646597452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097848 (A272919 (n + 1) + A062383 n).toNat

end

end A358134.P3072925771646597452

/-! ## A358134.P17473897404972866980

`A064547(A212143(n+1)+A000837(2*n+3))`
-/

namespace A358134.P17473897404972866980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (A212143 (n + 1) + A000837 (2 * n + 3)).toNat

end

end A358134.P17473897404972866980

/-! ## A358134.P13886081833696855724

`A001221(A243539(n+2)+A000079(n+3))`
-/

namespace A358134.P13886081833696855724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A243539 (n + 2) + A000079 (n + 3)).toNat

end

end A358134.P13886081833696855724

/-! ## A358134.P10666071241551199683

`A361477(A375024(3*(n+1))+A258712(n))`
-/

namespace A358134.P10666071241551199683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361477 (A375024 (3 * (n + 1)) + A258712 n).toNat

end

end A358134.P10666071241551199683

/-! ## A358134.P13511835354995238256

`A105551(A105551(3*(n+1))+A068443(n+1))`
-/

namespace A358134.P13511835354995238256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105551 (A105551 (3 * (n + 1)) + A068443 (n + 1)).toNat

end

end A358134.P13511835354995238256

/-!
# A358135: Difference of first and last parts of the n-th composition in standard order.

The programs for A358135, the canonical program `A358135.P163929003100023159` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358135 has offset 1).

The definition of A358135 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A065120, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358135.P163929003100023159

`A001511(n+1)-A065120(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A358135

/-- `A001511(n+1)-A065120(n+1)` -/
def P163929003100023159.Spec : Prop :=
  ∀ n, P163929003100023159.a n = A358135 (n + 1)

theorem P163929003100023159.correct : P163929003100023159.Spec := by
  intro n
  simp only [A358135, Nat.add_sub_cancel]

end A358135

/-! ## A358135.P9043149321469388113

`val(1+n, 2)-A290255(n+1)`
-/

namespace A358135.P9043149321469388113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (1 + n) 2 : ℤ) - A290255 (n + 1)

end

end A358135.P9043149321469388113

namespace A358135

/-- `val(1+n, 2)-A290255(n+1)` -/
def P9043149321469388113.Spec : Prop :=
  ∀ n, P9043149321469388113.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P3321318319563872816

`A007814(n+1)-A290255(n+1)`
-/

namespace A358135.P3321318319563872816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1) - A290255 (n + 1)

end

end A358135.P3321318319563872816

namespace A358135

/-- `A007814(n+1)-A290255(n+1)` -/
def P3321318319563872816.Spec : Prop :=
  ∀ n, P3321318319563872816.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P7593708155700845480

`A135523(n+1)-A290256(n+1)`
-/

namespace A358135.P7593708155700845480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135523 (n + 1) - A290256 (n + 1)

end

end A358135.P7593708155700845480

namespace A358135

/-- `A135523(n+1)-A290256(n+1)` -/
def P7593708155700845480.Spec : Prop :=
  ∀ n, P7593708155700845480.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P10048748177059654801

`A001222(or(n, n+1)-n)-A290255(n+1)`
-/

namespace A358135.P10048748177059654801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Nat.lor n (n + 1) - n) - A290255 (n + 1)

end

end A358135.P10048748177059654801

namespace A358135

/-- `A001222(or(n, n+1)-n)-A290255(n+1)` -/
def P10048748177059654801.Spec : Prop :=
  ∀ n, P10048748177059654801.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P6723357134964955303

`A070940(A006257(n+1))-A070940(n+1)`
-/

namespace A358135.P6723357134964955303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070940 (A006257 (n + 1)).toNat - A070940 (n + 1)

end

end A358135.P6723357134964955303

namespace A358135

/-- `A070940(A006257(n+1))-A070940(n+1)` -/
def P6723357134964955303.Spec : Prop :=
  ∀ n, P6723357134964955303.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P15250418091933522191

`A007814(n+1)-A007814(A304624(n+1))`
-/

namespace A358135.P15250418091933522191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1) - A007814 (A304624 (n + 1)).toNat

end

end A358135.P15250418091933522191

namespace A358135

/-- `A007814(n+1)-A007814(A304624(n+1))` -/
def P15250418091933522191.Spec : Prop :=
  ∀ n, P15250418091933522191.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P13463440270171590683

`A135523(n+1)-A135523(A059893(n+1))`
-/

namespace A358135.P13463440270171590683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135523 (n + 1) - A135523 (A059893 (n + 1)).toNat

end

end A358135.P13463440270171590683

namespace A358135

/-- `A135523(n+1)-A135523(A059893(n+1))` -/
def P13463440270171590683.Spec : Prop :=
  ∀ n, P13463440270171590683.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P3658767513107114198

`A135523(n+1)-A135523(A139708(n+1))`
-/

namespace A358135.P3658767513107114198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135523 (n + 1) - A135523 (A139708 (n + 1)).toNat

end

end A358135.P3658767513107114198

namespace A358135

/-- `A135523(n+1)-A135523(A139708(n+1))` -/
def P3658767513107114198.Spec : Prop :=
  ∀ n, P3658767513107114198.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P9638732883970281105

`val(n+1, 2)+1-A065120(n+1)`
-/

namespace A358135.P9638732883970281105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℤ) - A065120 (n + 1)

end

end A358135.P9638732883970281105

namespace A358135

/-- `val(n+1, 2)+1-A065120(n+1)` -/
def P9638732883970281105.Spec : Prop :=
  ∀ n, P9638732883970281105.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P7962988828916638856

`A007814(n+1)+1-A065120(n+1)`
-/

namespace A358135.P7962988828916638856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1) + 1 - A065120 (n + 1)

end

end A358135.P7962988828916638856

namespace A358135

/-- `A007814(n+1)+1-A065120(n+1)` -/
def P7962988828916638856.Spec : Prop :=
  ∀ n, P7962988828916638856.a n = A358135 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7962988828916638856.correct : P7962988828916638856.Spec := by
  sequence_tactic Tactics.unfold_references [A358135] [A358135.P7962988828916638856.a, A358135.P163929003100023159.a] [A001511, A001511.P17146462531039486101.a, A007814, A007814.P13537437864234730737.a, A065120, A065120.P11949846161913114325.f1, A065120.P11949846161913114325.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a] {features := ["choose"]}

end A358135

/-! ## A358135.P18332682698007796941

`A005187(n+1)-(A065120(n+1)+A005187(n))`
-/

namespace A358135.P18332682698007796941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (n + 1) - (A065120 (n + 1) + A005187 n)

end

end A358135.P18332682698007796941

namespace A358135

/-- `A005187(n+1)-(A065120(n+1)+A005187(n))` -/
def P18332682698007796941.Spec : Prop :=
  ∀ n, P18332682698007796941.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P1476698976487821256

`A228367(n+1)-(A065120(n+1)+A006519(n+1))`
-/

namespace A358135.P1476698976487821256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228367 (n + 1) - (A065120 (n + 1) + A006519 (n + 1))

end

end A358135.P1476698976487821256

namespace A358135

/-- `A228367(n+1)-(A065120(n+1)+A006519(n+1))` -/
def P1476698976487821256.Spec : Prop :=
  ∀ n, P1476698976487821256.a n = A358135 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1476698976487821256.correct : P1476698976487821256.Spec := by
  sequence_tactic Tactics.unfold_references [A358135] [A358135.P1476698976487821256.a, A358135.P163929003100023159.a] [A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, A065120, A065120.P11949846161913114325.f1, A065120.P11949846161913114325.a, A228367, A228367.P1353796914564076815.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a] {features := ["choose"]}

end A358135

/-! ## A358135.P17227411268767580830

`A001511(n+1)-A001511(A059893(n+1))`
-/

namespace A358135.P17227411268767580830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1) - A001511 (A059893 (n + 1)).toNat

end

end A358135.P17227411268767580830

namespace A358135

/-- `A001511(n+1)-A001511(A059893(n+1))` -/
def P17227411268767580830.Spec : Prop :=
  ∀ n, P17227411268767580830.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P5659526368741838397

`A007814(n+1)-A007814(A059893(n+1))`
-/

namespace A358135.P5659526368741838397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1) - A007814 (A059893 (n + 1)).toNat

end

end A358135.P5659526368741838397

namespace A358135

/-- `A007814(n+1)-A007814(A059893(n+1))` -/
def P5659526368741838397.Spec : Prop :=
  ∀ n, P5659526368741838397.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P14620130099626067191

`A290255(A059893(n+1))-A290255(n+1)`
-/

namespace A358135.P14620130099626067191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290255 (A059893 (n + 1)).toNat - A290255 (n + 1)

end

end A358135.P14620130099626067191

namespace A358135

/-- `A290255(A059893(n+1))-A290255(n+1)` -/
def P14620130099626067191.Spec : Prop :=
  ∀ n, P14620130099626067191.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P2495265095831814901

`A050604(2*n)-A065120(n+1)`
-/

namespace A358135.P2495265095831814901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050604 (2 * n) - A065120 (n + 1)

end

end A358135.P2495265095831814901

namespace A358135

/-- `A050604(2*n)-A065120(n+1)` -/
def P2495265095831814901.Spec : Prop :=
  ∀ n, P2495265095831814901.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P5613513190868169172

`A357181(2*n+1)-A065120(n+1)`
-/

namespace A358135.P5613513190868169172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357181 (2 * n + 1) - A065120 (n + 1)

end

end A358135.P5613513190868169172

namespace A358135

/-- `A357181(2*n+1)-A065120(n+1)` -/
def P5613513190868169172.Spec : Prop :=
  ∀ n, P5613513190868169172.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P15688636421387865665

`A136480(2*n+1)-A136480(A341916(n+1))`
-/

namespace A358135.P15688636421387865665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136480 (2 * n + 1) - A136480 (A341916 (n + 1)).toNat

end

end A358135.P15688636421387865665

namespace A358135

/-- `A136480(2*n+1)-A136480(A341916(n+1))` -/
def P15688636421387865665.Spec : Prop :=
  ∀ n, P15688636421387865665.a n = A358135 (n + 1)

end A358135

/-! ## A358135.P16390166050996448554

`A065120(A341915(2*n+1))-A065120(n+1)`
-/

namespace A358135.P16390166050996448554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065120 (A341915 (2 * n + 1)).toNat - A065120 (n + 1)

end

end A358135.P16390166050996448554

namespace A358135

/-- `A065120(A341915(2*n+1))-A065120(n+1)` -/
def P16390166050996448554.Spec : Prop :=
  ∀ n, P16390166050996448554.a n = A358135 (n + 1)

end A358135

/-!
# A358136: Irregular triangle read by rows whose n-th row lists the partial sums of the prime indices of n (row n of A112798).

The programs for A358136, there is no canonical definition to state claims against.
-/

/-! ## A358136.P7920418919756468895

`A056239(A265110(2+n))`
-/

namespace A358136.P7920418919756468895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A265110 (2 + n)).toNat

end

end A358136.P7920418919756468895

/-! ## A358136.P9896728600739369343

`A334201(A265110(n+2))+A112798(n+2)`
-/

namespace A358136.P9896728600739369343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (A265110 (n + 2)).toNat + A112798 (n + 2)

end

end A358136.P9896728600739369343

/-! ## A358136.P15475493074679025979

`A334201(A027746(n+2)*A265110(n+2))`
-/

namespace A358136.P15475493074679025979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (A027746 (n + 2) * A265110 (n + 2)).toNat

end

end A358136.P15475493074679025979

/-! ## A358136.P614879613591415754

`A334201(A027746(n+2)²)+A334201(A265110(n+2))`
-/

namespace A358136.P614879613591415754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (A027746 (n + 2) ^ 2).toNat + A334201 (A265110 (n + 2)).toNat

end

end A358136.P614879613591415754

/-! ## A358136.P16056663271122092442

`A346698(A265110(n+2)²)`
-/

namespace A358136.P16056663271122092442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (A265110 (n + 2) ^ 2).toNat

end

end A358136.P16056663271122092442

/-! ## A358136.P8877518481861016164

`A346697(A265110(n+2)²)`
-/

namespace A358136.P8877518481861016164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346697 (A265110 (n + 2) ^ 2).toNat

end

end A358136.P8877518481861016164

/-!
# A358137: Heinz number of the partial sums of the prime indices of n.

The programs for A358137, there is no canonical definition to state claims against.
-/

/-! ## A358137.P17240997612816858655

`fo[A383535(n+1)-1]+1`
-/

namespace A358137.P17240997612816858655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383535 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358137.P17240997612816858655

/-! ## A358137.P5033557081560788168

`A329607(A181821(1+n))`
-/

namespace A358137.P5033557081560788168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329607 (A181821 (1 + n)).toNat

end

end A358137.P5033557081560788168

/-! ## A358137.P11283250101271049371

`A019565(A233249(n+1))`
-/

namespace A358137.P11283250101271049371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A233249 (n + 1)).toNat

end

end A358137.P11283250101271049371

/-! ## A358137.P6582007892095271707

`A358170(A333220(n+1))`
-/

namespace A358137.P6582007892095271707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358170 (A333220 (n + 1)).toNat

end

end A358137.P6582007892095271707

/-! ## A358137.P3134116330486927986

`A243073(A181821(n+1))`
-/

namespace A358137.P3134116330486927986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243073 (A181821 (n + 1)).toNat

end

end A358137.P3134116330486927986

/-!
# A358138: Difference between maximum and minimum part in the n-th composition in standard order.

The programs for A358138, the canonical program `A358138.P10884977046135151837` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358138 has offset 1).

The definition of A358138 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A333766, A333768, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358138.P10884977046135151837

`A333766(n+1)-A333768(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A358138

/-- `A333766(n+1)-A333768(n+1)` -/
def P10884977046135151837.Spec : Prop :=
  ∀ n, P10884977046135151837.a n = A358138 (n + 1)

theorem P10884977046135151837.correct : P10884977046135151837.Spec := by
  intro n
  simp only [A358138, Nat.add_sub_cancel]

end A358138

/-! ## A358138.P6296584568155670771

`A243055(A333219(n+2))`
-/

namespace A358138.P6296584568155670771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243055 (A333219 (n + 2)).toNat

end

end A358138.P6296584568155670771

namespace A358138

/-- `A243055(A333219(n+2))` -/
def P6296584568155670771.Spec : Prop :=
  ∀ n, P6296584568155670771.a n = A358138 (n + 1)

end A358138

/-! ## A358138.P12655254787379480034

`A087117(n+1)-A333767(n+1)`
-/

namespace A358138.P12655254787379480034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 (n + 1) - A333767 (n + 1)

end

end A358138.P12655254787379480034

namespace A358138

/-- `A087117(n+1)-A333767(n+1)` -/
def P12655254787379480034.Spec : Prop :=
  ∀ n, P12655254787379480034.a n = A358138 (n + 1)

end A358138

/-! ## A358138.P11526031419495391261

`A175599(A006068(n+1))`
-/

namespace A358138.P11526031419495391261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175599 (A006068 (n + 1)).toNat

end

end A358138.P11526031419495391261

namespace A358138

/-- `A175599(A006068(n+1))` -/
def P11526031419495391261.Spec : Prop :=
  ∀ n, P11526031419495391261.a n = A358138 (n + 1)

end A358138

/-! ## A358138.P6507244278046848460

`A358135(A233569(n+1))`
-/

namespace A358138.P6507244278046848460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358135 (A233569 (n + 1)).toNat

end

end A358138.P6507244278046848460

namespace A358138

/-- `A358135(A233569(n+1))` -/
def P6507244278046848460.Spec : Prop :=
  ∀ n, P6507244278046848460.a n = A358138 (n + 1)

end A358138

/-! ## A358138.P14879569868477414141

`A243056(A333219(n+2)^2)`
-/

namespace A358138.P14879569868477414141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243056 (A333219 (n + 2) ^ 2).toNat

end

end A358138.P14879569868477414141

namespace A358138

/-- `A243056(A333219(n+2)^2)` -/
def P14879569868477414141.Spec : Prop :=
  ∀ n, P14879569868477414141.a n = A358138 (n + 1)

end A358138

/-! ## A358138.P4112883765504479401

`A062977(A057335(1+n))`
-/

namespace A358138.P4112883765504479401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062977 (A057335 (1 + n)).toNat

end

end A358138.P4112883765504479401

namespace A358138

/-- `A062977(A057335(1+n))` -/
def P4112883765504479401.Spec : Prop :=
  ∀ n, P4112883765504479401.a n = A358138 (n + 1)

end A358138

/-!
# A358140: Inverse permutation to A358121.

The programs for A358140, there is no canonical definition to state claims against.
-/

/-! ## A358140.P17944307405627350632

`fo[A358121(n+1)-1]+1`
-/

namespace A358140.P17944307405627350632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358121 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358140.P17944307405627350632

/-!
# A358141: Inverse permutation to A358122.

The programs for A358141, there is no canonical definition to state claims against.
-/

/-! ## A358141.P10566268771586221050

`fo[A358122(n+1)-1]+1`
-/

namespace A358141.P10566268771586221050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358122 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358141.P10566268771586221050

/-!
# A358142: Inverse permutation to A358123.

The programs for A358142, there is no canonical definition to state claims against.
-/

/-! ## A358142.P5181150850424026165

`fo[A358123(n+1)-1]+1`
-/

namespace A358142.P5181150850424026165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358123 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358142.P5181150850424026165

/-!
# A358143: Inverse permutation to A358124.

The programs for A358143, there is no canonical definition to state claims against.
-/

/-! ## A358143.P14362848101866001951

`fo[A358124(n+1)-1]+1`
-/

namespace A358143.P14362848101866001951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358124 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A358143.P14362848101866001951

/-!
# A358145: a(n) = Sum_{k=0..n} binomial(n*k,k) * binomial(n*(n-k),n-k).

The programs for A358145, the canonical program `A358145.P2306845047045932022` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358145 has offset 0).

The definition of A358145 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n*#, #)*C(n*(n-#), n-#)]` (program `A358145.P2306845047045932022`, by `A358145.P2306845047045932022.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A358145.P13118284811819865678

`∑{#}[n, (n-1)^(n-#)*C(n²+1, #)]`
-/

namespace A358145.P13118284811819865678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n : ℤ) - 1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n ^ 2 + 1) k : ℚ)

end

end A358145.P13118284811819865678

namespace A358145

/-- `∑{#}[n, (n-1)^(n-#)*C(n²+1, #)]` -/
def P13118284811819865678.Spec : Prop :=
  ∀ n, P13118284811819865678.a n = (A358145 n : ℚ)

end A358145

/-! ## A358145.P2306845047045932022

`∑{#}[n, C(n*#, #)*C(n*(n-#), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A358145

/-- `∑{#}[n, C(n*#, #)*C(n*(n-#), n-#)]` -/
def P2306845047045932022.Spec : Prop :=
  ∀ n, (P2306845047045932022.a n : ℤ) = A358145 n

theorem P2306845047045932022.correct : P2306845047045932022.Spec := by
  intro n
  simp only [A358145]

end A358145

/-! ## A358145.P15182982111833059483

`A358050(∑[4*n])`
-/

namespace A358145.P15182982111833059483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358050 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A358145.P15182982111833059483

namespace A358145

/-- `A358050(∑[4*n])` -/
def P15182982111833059483.Spec : Prop :=
  ∀ n, P15182982111833059483.a n = A358145 n

end A358145

/-! ## A358145.P3544043225355464680

`record[A003982(n)*A358050(n)]`
-/

namespace A358145.P3544043225355464680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A358050 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358145.P3544043225355464680

namespace A358145

/-- `record[A003982(n)*A358050(n)]` -/
def P3544043225355464680.Spec : Prop :=
  ∀ n, P3544043225355464680.a n = A358145 n

end A358145

/-!
# A358146: Square array T(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where T(n,k) = Sum_{j=0..n} binomial(k*j,j).

The programs for A358146, there is no canonical definition to state claims against.
-/

/-! ## A358146.P9875322558797065446

`A099597(n)+A056847(A185284(2*n))`
-/

namespace A358146.P9875322558797065446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099597 n + A056847 (A185284 (2 * n)).toNat

end

end A358146.P9875322558797065446

/-!
# A358150: Squares visited by a knight moving on a square-spiral numbered board where the knight moves to the smallest numbered unvisited square and where the square number is more than the number of currently visited squares.

The programs for A358150, there is no canonical definition to state claims against.
-/

/-! ## A358150.P16388779701269993716

`lcm(A054390(A149323(n)), A362027(n+1))`
-/

namespace A358150.P16388779701269993716
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A054390 (A149323 n).toNat) (A362027 (n + 1))

end

end A358150.P16388779701269993716

/-! ## A358150.P9841901959638842591

`C(A362027(n+1), A247306(A324407(n+1)))`
-/

namespace A358150.P9841901959638842591
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A362027 (n + 1)).toNat (A247306 (A324407 (n + 1)).toNat).toNat

end

end A358150.P9841901959638842591

/-!
# A358152: Number of strict closure operators on a set of n elements such that every point and every closed set not containing that point can be separated by clopen sets.

The programs for A358152, there is no canonical definition to state claims against.
-/

/-! ## A358152.P16453804504359978712

`A332577(n!+n)`
-/

namespace A358152.P16453804504359978712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332577 (Nat.factorial n + n)

end

end A358152.P16453804504359978712

/-!
# A358157: a(n) is the permanent of the n X n matrix M(n) that is defined by M[i,j] = floor(i*j/3).

The programs for A358157, there is no canonical definition to state claims against.
-/

/-! ## A358157.P17766342240797667493

`A303783(A305844(n))-Δ[A000041(n)]`
-/

namespace A358157.P17766342240797667493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303783 (A305844 n).toNat - (f1 (n + 1) - f1 n)

end

end A358157.P17766342240797667493

/-!
# A358159: a(n) is the permanent of the n X n matrix M(n) that is defined by M[i,j] = i*j - floor(i*j/3).

The programs for A358159, there is no canonical definition to state claims against.
-/

/-! ## A358159.P17460338859447217630

`A233276(A000108(n)*A156907(n))`
-/

namespace A358159.P17460338859447217630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233276 (A000108 n * A156907 n).toNat

end

end A358159.P17460338859447217630

/-!
# A358161: a(n) is the permanent of the n X n matrix M(n) that is defined by M[i,j] = ceiling(i*j/3).

The programs for A358161, there is no canonical definition to state claims against.
-/

/-! ## A358161.P10898752401726519252

`A282443(n!²)`
-/

namespace A358161.P10898752401726519252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282443 (Nat.factorial n ^ 2)

end

end A358161.P10898752401726519252

/-!
# A358163: a(n) is the permanent of the n X n matrix M(n) that is defined by M[i,j] = i*j - ceiling(i*j/3).

The programs for A358163, there is no canonical definition to state claims against.
-/

/-! ## A358163.P8071370518444810887

`A246970(A325851(n))-n%2`
-/

namespace A358163.P8071370518444810887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246970 (A325851 n).toNat - ((n % 2 : ℕ) : ℤ)

end

end A358163.P8071370518444810887

/-!
# A358165: Irregular triangular array read by rows. T(n,k) is the number of direct sum decompositions V_1 + V_2 + ... + V_m = GF(2)^n with the dimensions of the V_i corresponding to the k-th partition of n in canonical ordering, n >= 0, 1 <= k <= A000041(n).

The programs for A358165, there is no canonical definition to state claims against.
-/

/-! ## A358165.P567433740494758477

`gcd(A002805(n+2), A218616(A020100(n)))`
-/

namespace A358165.P567433740494758477
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002805 (n + 2)) (A218616 (A020100 n).toNat)

end

end A358165.P567433740494758477

/-! ## A358165.P2747334873902032464

`A081978(A027907(2*n+1)^A000700(n))`
-/

namespace A358165.P2747334873902032464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081978 (SequenceMachineLib.roundAway ((A027907 (2 * n + 1) : ℚ) ^ (A000700 n : ℤ))).toNat

end

end A358165.P2747334873902032464

/-!
# A358168: First n-digit number to occur in Van Eck's Sequence (A181391).

The programs for A358168, there is no canonical definition to state claims against.
-/

/-! ## A358168.P110532151564852667

`A181391(A358180(1+n))`
-/

namespace A358168.P110532151564852667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181391 (A358180 (1 + n)).toNat

end

end A358168.P110532151564852667

/-!
# A358169: Row n lists the first differences plus one of the prime indices of n with 1 prepended.

The programs for A358169, there is no canonical definition to state claims against.
-/

/-! ## A358169.P16654236204704290943

`A112798(n+2)+A112798(n+2)-A390308(n+2)`
-/

namespace A358169.P16654236204704290943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (n + 2) + (A112798 (n + 2) - A390308 (n + 2))

end

end A358169.P16654236204704290943

/-! ## A358169.P3465963258722061647

`A112798(n+2)-A010054(A345808(2*(n+2)))`
-/

namespace A358169.P3465963258722061647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (n + 2) - A010054 (A345808 (2 * (n + 2))).toNat

end

end A358169.P3465963258722061647

/-! ## A358169.P4715326213006277682

`A112798(n+2)+A010815(A267510(2*n+1))`
-/

namespace A358169.P4715326213006277682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (n + 2) + A010815 (A267510 (2 * n + 1)).toNat

end

end A358169.P4715326213006277682

/-! ## A358169.P11647667251888152677

`A112798(n+2)+A030201(A122203(3*(n+1)))`
-/

namespace A358169.P11647667251888152677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (n + 2) + A030201 (A122203 (3 * (n + 1))).toNat

end

end A358169.P11647667251888152677

/-!
# A358170: Heinz number of the partial sums of the n-th composition in standard order (A066099).

The programs for A358170, there is no canonical definition to state claims against.
-/

/-! ## A358170.P667626899905312859

`A302033(A341916(n))`
-/

namespace A358170.P667626899905312859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302033 (A341916 n).toNat

end

end A358170.P667626899905312859

/-! ## A358170.P4977339006411042156

`A019565(A030109(Δ[n²]))`
-/

namespace A358170.P4977339006411042156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A030109 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A358170.P4977339006411042156

/-! ## A358170.P10227861100213753639

`A332462(A253565(n))`
-/

namespace A358170.P10227861100213753639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332462 (A253565 n).toNat

end

end A358170.P10227861100213753639

/-! ## A358170.P12743662637600555925

`A329607(A334031(n))`
-/

namespace A358170.P12743662637600555925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329607 (A334031 n).toNat

end

end A358170.P12743662637600555925

/-! ## A358170.P2967818930590113005

`A242415(A019565(n))`
-/

namespace A358170.P2967818930590113005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242415 (A019565 n).toNat

end

end A358170.P2967818930590113005

/-! ## A358170.P13201661877294234878

`A243057(A339809(n)+1)`
-/

namespace A358170.P13201661877294234878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243057 (A339809 n + 1).toNat

end

end A358170.P13201661877294234878

/-!
# A358171: The a(n)-th composition in standard order (A066099) is the first differences plus one of the prime indices of n (A112798).

The programs for A358171, the canonical program `A358171.P13794590695306723761` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358171 has offset 1).

The definition of A358171 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2447 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358171.P13794590695306723761

`A253566(A305897(n+1)+A057428(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A358171

/-- `A253566(A305897(n+1)+A057428(n))` -/
def P13794590695306723761.Spec : Prop :=
  ∀ n, P13794590695306723761.a n = A358171 (n + 1)

theorem P13794590695306723761.correct : P13794590695306723761.Spec := by
  intro n
  simp only [A358171, Nat.add_sub_cancel]

end A358171

/-! ## A358171.P2450357700040471922

`and(A253566(A252463(n+1)), A253566(n+1))`
-/

namespace A358171.P2450357700040471922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A253566 (A252463 (n + 1)).toNat) (A253566 (n + 1))

end

end A358171.P2450357700040471922

namespace A358171

/-- `and(A253566(A252463(n+1)), A253566(n+1))` -/
def P2450357700040471922.Spec : Prop :=
  ∀ n, P2450357700040471922.a n = A358171 (n + 1)

end A358171

/-! ## A358171.P5825916278194853503

`and(A253566(A285727(((n+1)%2+2)*(n+1))), A253566(n+1))`
-/

namespace A358171.P5825916278194853503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A253566 (A285727 (((n + 1) % 2 + 2) * (n + 1))).toNat) (A253566 (n + 1))

end

end A358171.P5825916278194853503

namespace A358171

/-- `and(A253566(A285727(((n+1)%2+2)*(n+1))), A253566(n+1))` -/
def P5825916278194853503.Spec : Prop :=
  ∀ n, P5825916278194853503.a n = A358171 (n + 1)

end A358171

/-! ## A358171.P6473755213065300075

`and(A253566(A003961(n+1)), A253566(n+1))`
-/

namespace A358171.P6473755213065300075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A253566 (A003961 (n + 1)).toNat) (A253566 (n + 1))

end

end A358171.P6473755213065300075

namespace A358171

/-- `and(A253566(A003961(n+1)), A253566(n+1))` -/
def P6473755213065300075.Spec : Prop :=
  ∀ n, P6473755213065300075.a n = A358171 (n + 1)

end A358171

/-! ## A358171.P3603291872794869719

`A156552(A358195(n+1))`
-/

namespace A358171.P3603291872794869719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (A358195 (n + 1)).toNat

end

end A358171.P3603291872794869719

namespace A358171

/-- `A156552(A358195(n+1))` -/
def P3603291872794869719.Spec : Prop :=
  ∀ n, P3603291872794869719.a n = A358171 (n + 1)

end A358171

/-! ## A358171.P10169701300760304541

`A030109(A322993(1+n)+A000007(n))`
-/

namespace A358171.P10169701300760304541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030109 (A322993 (1 + n) + A000007 n).toNat

end

end A358171.P10169701300760304541

namespace A358171

/-- `A030109(A322993(1+n)+A000007(n))` -/
def P10169701300760304541.Spec : Prop :=
  ∀ n, P10169701300760304541.a n = A358171 (n + 1)

end A358171

/-! ## A358171.P18041539211064538438

`A253564(n+1)-A006257(A253564(n+1))`
-/

namespace A358171.P18041539211064538438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253564 (n + 1) - A006257 (A253564 (n + 1)).toNat

end

end A358171.P18041539211064538438

namespace A358171

/-- `A253564(n+1)-A006257(A253564(n+1))` -/
def P18041539211064538438.Spec : Prop :=
  ∀ n, P18041539211064538438.a n = A358171 (n + 1)

end A358171

/-!
# A358172: Triangle read by rows: if n has weakly increasing prime indices (a,b,...,y,z) then row n is (z-a+1, z-b+1, ..., z-y+1).

The programs for A358172, there is no canonical definition to state claims against.
-/

/-! ## A358172.P9153365962540113744

`gcd(A209203(n+4), A258036(A003366(n+1)))`
-/

namespace A358172.P9153365962540113744
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A209203 (n + 4)) (A258036 (A003366 (n + 1)).toNat)

end

end A358172.P9153365962540113744

/-! ## A358172.P8851024089674224736

`A066099(A007658(n+1)-A097032(n+1))`
-/

namespace A358172.P8851024089674224736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A007658 (n + 1) - A097032 (n + 1)).toNat

end

end A358172.P8851024089674224736

/-! ## A358172.P9887809174496859215

`A355536(n+2)+A333254(A005133(n+1))`
-/

namespace A358172.P9887809174496859215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355536 (n + 2) + A333254 (A005133 (n + 1)).toNat

end

end A358172.P9887809174496859215

/-! ## A358172.P15119519589498118860

`A159631(3*n+1)*A399382(A388272(n+5))`
-/

namespace A358172.P15119519589498118860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159631 (3 * n + 1) * A399382 (A388272 (n + 5)).toNat

end

end A358172.P15119519589498118860

/-!
# A358173: First differences of A286708.

The programs for A358173, there is no canonical definition to state claims against.
-/

/-! ## A358173.P4396022365542264034

`Δ[∪[A363216(n+1), A363217(n+1)]]`
-/

namespace A358173.P4396022365542264034
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363216 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363217 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358173.P4396022365542264034

/-! ## A358173.P752471978336120823

`Δ[∪[A052486(n+1), A131605(n+2)]]`
-/

namespace A358173.P752471978336120823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131605 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358173.P752471978336120823

/-! ## A358173.P14789844396047125993

`Δ[A286708(1+n)]`
-/

namespace A358173.P14789844396047125993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358173.P14789844396047125993

/-! ## A358173.P10356235672896512926

`Δ[sqrt(A378768(1+n))]`
-/

namespace A358173.P10356235672896512926
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A378768 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358173.P10356235672896512926

/-! ## A358173.P3085896923058664516

`A286708(2+n)-A286708(n+1)`
-/

namespace A358173.P3085896923058664516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (2 + n) - A286708 (n + 1)

end

end A358173.P3085896923058664516

/-! ## A358173.P6929654719519550254

`Δ[record[A286708(A158416(n))]]`
-/

namespace A358173.P6929654719519550254
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358173.P6929654719519550254

/-! ## A358173.P384660730691067410

`Δ[∩[A001694(n+1), A370266(n+1)]]`
-/

namespace A358173.P384660730691067410
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370266 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358173.P384660730691067410

/-! ## A358173.P5118050207598381150

`Δ[∩[A001694(n+1), A036785(n+1)]]`
-/

namespace A358173.P5118050207598381150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358173.P5118050207598381150

/-! ## A358173.P17974759320364871881

`Δ[filter[A001694(n+1), A355447(#)]]`
-/

namespace A358173.P17974759320364871881
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A355447 (f2 j).toNat = 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358173.P17974759320364871881

/-! ## A358173.P10234785849976066099

`Δ[∩[A001694(n+1), A126706(n+1)]]`
-/

namespace A358173.P10234785849976066099
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358173.P10234785849976066099

/-! ## A358173.P9671103843973586508

`Δ[record[A057521(A320632(n+1))]]`
-/

namespace A358173.P9671103843973586508
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A320632 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A358173.P9671103843973586508

/-!
# A358174: Smaller of a pair of numbers (m, m+1) such that both are products P of composite prime powers with omega(P) > 1.

The programs for A358174, there is no canonical definition to state claims against.
-/

/-! ## A358174.P2743839639924283193

`A060355(A397405(n+1))`
-/

namespace A358174.P2743839639924283193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060355 (A397405 (n + 1)).toNat

end

end A358174.P2743839639924283193

/-!
# A358176: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number not occurring earlier that shares a factor with sigma(a(n-1)).

The programs for A358176, there is no canonical definition to state claims against.
-/

/-! ## A358176.P289306748750195110

`A358201(n+1)+A331282(A127820(3*(n+1)))`
-/

namespace A358176.P289306748750195110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358201 (n + 1) + A331282 (A127820 (3 * (n + 1))).toNat

end

end A358176.P289306748750195110

/-!
# A358179: Prime numbers with prime indices in A333244.

The programs for A358179, the canonical program `A358179.P5604913156474970621` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358179 has offset 1).

The definition of A358179 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A262275, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358179.P14511128235582246665

`A049090(A333242(n+1))`
-/

namespace A358179.P14511128235582246665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049090 (A333242 (n + 1)).toNat

end

end A358179.P14511128235582246665

namespace A358179

/-- `A049090(A333242(n+1))` -/
def P14511128235582246665.Spec : Prop :=
  ∀ n, P14511128235582246665.a n = A358179 (n + 1)

end A358179

/-! ## A358179.P5604913156474970621

`A038580(A262275(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A358179

/-- `A038580(A262275(n+1))` -/
def P5604913156474970621.Spec : Prop :=
  ∀ n, P5604913156474970621.a n = A358179 (n + 1)

theorem P5604913156474970621.correct : P5604913156474970621.Spec := by
  intro n
  simp only [A358179, Nat.add_sub_cancel]

end A358179

/-! ## A358179.P6202580784052151664

`A006450(A333243(n+1))`
-/

namespace A358179.P6202580784052151664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A333243 (n + 1)).toNat

end

end A358179.P6202580784052151664

namespace A358179

/-- `A006450(A333243(n+1))` -/
def P6202580784052151664.Spec : Prop :=
  ∀ n, P6202580784052151664.a n = A358179 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6202580784052151664.correct : P6202580784052151664.Spec := by
  sequence_tactic Tactics.offset_window_closers [A358179] [A358179.P6202580784052151664.a, A358179.P5604913156474970621.a] []

end A358179

/-! ## A358179.P15500301107413612750

`A000040(A333244(n+1))`
-/

namespace A358179.P15500301107413612750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A333244 (n + 1)).toNat

end

end A358179.P15500301107413612750

namespace A358179

/-- `A000040(A333244(n+1))` -/
def P15500301107413612750.Spec : Prop :=
  ∀ n, P15500301107413612750.a n = A358179 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15500301107413612750.correct : P15500301107413612750.Spec := by
  sequence_tactic Tactics.offset_window_closers [A358179] [A358179.P15500301107413612750.a, A358179.P5604913156474970621.a] []

end A358179

/-! ## A358179.P1269880375134325768

`A049203(A121543(n+1))`
-/

namespace A358179.P1269880375134325768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049203 (A121543 (n + 1)).toNat

end

end A358179.P1269880375134325768

namespace A358179

/-- `A049203(A121543(n+1))` -/
def P1269880375134325768.Spec : Prop :=
  ∀ n, P1269880375134325768.a n = A358179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1269880375134325768.correct : P1269880375134325768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358179] [A358179.P1269880375134325768.a, A358179.P5604913156474970621.a] [A038580, A038580.P18310898613718582429.a, A049203, A049203.P5712237589666905805.a, A121543, A121543.P10944832784654695596.f1, A121543.P10944832784654695596.f2, A121543.P10944832784654695596.a, A262275, A262275.P16352779062524655968.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006450, A006450.P16445646407241112379.a, A049084, A049084.P10934933317972537770.a, A049090, A049090.P1203215937391654981.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A358179

/-! ## A358179.P14657205333582045386

`∩[A049090(n+1), A333243(n+1)]`
-/

namespace A358179.P14657205333582045386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358179.P14657205333582045386

namespace A358179

/-- `∩[A049090(n+1), A333243(n+1)]` -/
def P14657205333582045386.Spec : Prop :=
  ∀ n, (P14657205333582045386.a n : ℤ) = A358179 (n + 1)

end A358179

/-! ## A358179.P115765565272090714

`∩[A049203(n+1), A333243(n+1)]`
-/

namespace A358179.P115765565272090714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358179.P115765565272090714

namespace A358179

/-- `∩[A049203(n+1), A333243(n+1)]` -/
def P115765565272090714.Spec : Prop :=
  ∀ n, (P115765565272090714.a n : ℤ) = A358179 (n + 1)

end A358179

/-!
# A358185: Coefficients of x^n/n! in the expansion of (1 - x)*log(1 - x).

The programs for A358185, there is no canonical definition to state claims against.
-/

/-! ## A358185.P5432322023024925034

`floor(n-atan(n))!-C(2, n²)`
-/

namespace A358185.P5432322023024925034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat : ℤ) - (Nat.choose 2 (n ^ 2) : ℤ)

end

end A358185.P5432322023024925034

/-! ## A358185.P12748350436781434343

`a(n-1)*(n-2)` with `a(0)=0, a(1)=-1, a(2)=1`
-/

namespace A358185.P12748350436781434343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 1] fun n a =>
  a (n - 1) * ((n : ℤ) - 2)

end

end A358185.P12748350436781434343

/-! ## A358185.P2026600455073316962

`(n-2)!-a(n²%n)` with `a(0)=0, a(1)=-1`
-/

namespace A358185.P2026600455073316962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n a =>
  (Nat.factorial ((n : ℤ) - 2).toNat : ℤ) - a (n ^ 2 % n)

end

end A358185.P2026600455073316962

/-! ## A358185.P12934033507633710904

`A289207(n)*a(n-1)` with `a(0)=0, a(1)=-1, a(2)=1`
-/

namespace A358185.P12934033507633710904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 1] fun n a =>
  A289207 n * a (n - 1)

end

end A358185.P12934033507633710904

/-! ## A358185.P14737815431075571869

`∏[a(n-1)+1]-A130706(n)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A358185.P14737815431075571869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A130706 n

end

end A358185.P14737815431075571869

/-! ## A358185.P5909111018729421533

`A289207(n)!-A130706(n)`
-/

namespace A358185.P5909111018729421533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A289207 n).toNat : ℤ) - A130706 n

end

end A358185.P5909111018729421533

/-! ## A358185.P17541380495831909765

`A104150(n)/(A184985(n+1)-2)`
-/

namespace A358185.P17541380495831909765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104150 n : ℚ) / (A184985 (n + 1) - 2 : ℚ)

end

end A358185.P17541380495831909765

/-! ## A358185.P12643816291905525137

`-∏[a(n-1)+1]%A000142(n+1)` with `a(0)=1, a(1)=1, a(2)=-1, a(3)=1`
-/

namespace A358185.P12643816291905525137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, -1, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (-(∏ j ∈ Finset.range (n + 1), f1 j)) (A000142 (n + 1))

end

end A358185.P12643816291905525137

/-!
# A358192: Numerator of the quotient of the prime indices of the n-th semiprime.

The programs for A358192, the canonical program `A358192.P4631392864038563723` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358192 has offset 1).

The definition of A358192 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358192.P4631392864038563723

`A338912(n+1)/gcd(A176506(n+1), A338912(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A358192

/-- `A338912(n+1)/gcd(A176506(n+1), A338912(n+1))` -/
def P4631392864038563723.Spec : Prop :=
  ∀ n, P4631392864038563723.a n = (A358192 (n + 1) : ℚ)

end A358192

/-! ## A358192.P16086457299425692721

`A338912(n+1)/A289508(A001358(n+1))`
-/

namespace A358192.P16086457299425692721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338912 (n + 1) : ℚ) / (A289508 (A001358 (n + 1)).toNat : ℚ)

end

end A358192.P16086457299425692721

namespace A358192

/-- `A338912(n+1)/A289508(A001358(n+1))` -/
def P16086457299425692721.Spec : Prop :=
  ∀ n, P16086457299425692721.a n = (A358192 (n + 1) : ℚ)

end A358192

/-! ## A358192.P8479353699474425355

`gcd(A027427(A215245(n)), A228351(n+3))`
-/

namespace A358192.P8479353699474425355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027427 (A215245 n).toNat) (A228351 (n + 3))

end

end A358192.P8479353699474425355

namespace A358192

/-- `gcd(A027427(A215245(n)), A228351(n+3))` -/
def P8479353699474425355.Spec : Prop :=
  ∀ n, (P8479353699474425355.a n : ℤ) = A358192 (n + 1)

end A358192

/-! ## A358192.P8698853690200164595

`A272729(or(n, A060187(n+1)))`
-/

namespace A358192.P8698853690200164595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272729 (Int.lor (n : ℤ) (A060187 (n + 1))).toNat

end

end A358192.P8698853690200164595

namespace A358192

/-- `A272729(or(n, A060187(n+1)))` -/
def P8698853690200164595.Spec : Prop :=
  ∀ n, P8698853690200164595.a n = A358192 (n + 1)

end A358192

/-! ## A358192.P3710296384778130292

`A300410(A067130(n+1)-A330725(n))`
-/

namespace A358192.P3710296384778130292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300410 (A067130 (n + 1) - A330725 n).toNat

end

end A358192.P3710296384778130292

namespace A358192

/-- `A300410(A067130(n+1)-A330725(n))` -/
def P3710296384778130292.Spec : Prop :=
  ∀ n, P3710296384778130292.a n = A358192 (n + 1)

end A358192

/-!
# A358193: Denominator of the quotient of the prime indices of the n-th semiprime.

The programs for A358193, the canonical program `A358193.P15385581708287453442` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358193 has offset 1).

The definition of A358193 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2625 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358193.P6005444109696587531

`A338913(n+1)/A289508(A001358(n+1))`
-/

namespace A358193.P6005444109696587531
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338913 (n + 1) : ℚ) / (A289508 (A001358 (n + 1)).toNat : ℚ)

end

end A358193.P6005444109696587531

namespace A358193

/-- `A338913(n+1)/A289508(A001358(n+1))` -/
def P6005444109696587531.Spec : Prop :=
  ∀ n, P6005444109696587531.a n = (A358193 (n + 1) : ℚ)

end A358193

/-! ## A358193.P15385581708287453442

`A326840(A001358(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A358193

/-- `A326840(A001358(n+1))` -/
def P15385581708287453442.Spec : Prop :=
  ∀ n, P15385581708287453442.a n = A358193 (n + 1)

theorem P15385581708287453442.correct : P15385581708287453442.Spec := by
  intro n
  simp only [A358193, Nat.add_sub_cancel]

end A358193

/-!
# A358194: Irregular triangle read by rows where T(n,k) is the number of integer partitions of n with partial sums summing to k, where k ranges from n to n*(n+1)/2.

The programs for A358194, there is no canonical definition to state claims against.
-/

/-! ## A358194.P17098565540933548481

`A318963(gcd(A001383(n), A109441(2*(n+1))))`
-/

namespace A358194.P17098565540933548481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318963 (Int.gcd (A001383 n) (A109441 (2 * (n + 1))))

end

end A358194.P17098565540933548481

/-! ## A358194.P5075229905516470361

`A337264(and(A000040(n+1), A116459(3*n+2)))`
-/

namespace A358194.P5075229905516470361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337264 (Int.land (A000040 (n + 1)) (A116459 (3 * n + 2))).toNat

end

end A358194.P5075229905516470361

/-! ## A358194.P1790992906497843420

`A262448(lcm(8, A256303(n)))`
-/

namespace A358194.P1790992906497843420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262448 (Int.lcm 8 (A256303 n))

end

end A358194.P1790992906497843420

/-! ## A358194.P10122344849685484242

`A285142(A227543(n)^A025674(n+1))`
-/

namespace A358194.P10122344849685484242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285142 (SequenceMachineLib.roundAway ((A227543 n : ℚ) ^ (A025674 (n + 1) : ℤ))).toNat

end

end A358194.P10122344849685484242

/-! ## A358194.P17202396118596102950

`A051105(A059957(n+1)+A003415(3*n+2)²)`
-/

namespace A358194.P17202396118596102950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051105 (A059957 (n + 1) + A003415 (3 * n + 2) ^ 2).toNat

end

end A358194.P17202396118596102950

/-!
# A358195: Heinz number of the partial sums plus one of the reversed first differences of the prime indices of n.

The programs for A358195, there is no canonical definition to state claims against.
-/

/-! ## A358195.P15212754248858342720

`ceil(A137502(1+n)/2)`
-/

namespace A358195.P15212754248858342720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A137502 (1 + n) : ℚ) / 2⌉

end

end A358195.P15212754248858342720

/-! ## A358195.P593659350159064865

`A137502(abs(1-n)+2)/2`
-/

namespace A358195.P593659350159064865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137502 (|1 - (n : ℤ)| + 2).toNat : ℚ) / 2

end

end A358195.P593659350159064865

/-! ## A358195.P16885316346039094610

`floor((1+A137502(n+1))/2)`
-/

namespace A358195.P16885316346039094610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + A137502 (n + 1) : ℚ) / 2⌋

end

end A358195.P16885316346039094610

/-! ## A358195.P18420398542203631034

`A241916(n+1)/A006530(n+1)`
-/

namespace A358195.P18420398542203631034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241916 (n + 1) : ℚ) / (A006530 (n + 1) : ℚ)

end

end A358195.P18420398542203631034

/-! ## A358195.P12826257786612749067

`A004525(A137502(1+n))`
-/

namespace A358195.P12826257786612749067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A137502 (1 + n)).toNat

end

end A358195.P12826257786612749067

/-! ## A358195.P12008520710071172729

`A004526(A137502(n+1)+1)`
-/

namespace A358195.P12008520710071172729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A137502 (n + 1) + 1).toNat

end

end A358195.P12008520710071172729

/-! ## A358195.P501279838892243128

`A008619(A137502(n+1)-1)`
-/

namespace A358195.P501279838892243128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A137502 (n + 1) - 1).toNat

end

end A358195.P501279838892243128

/-! ## A358195.P15980420557618543253

`A005940(A358171(n+1)+1)`
-/

namespace A358195.P15980420557618543253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (A358171 (n + 1) + 1).toNat

end

end A358195.P15980420557618543253

/-! ## A358195.P7068529098816942953

`A052126(A241916(n+1))`
-/

namespace A358195.P7068529098816942953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A241916 (n + 1)).toNat

end

end A358195.P7068529098816942953

/-! ## A358195.P9465589356817820485

`A390532(A137502(n+1))`
-/

namespace A358195.P9465589356817820485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390532 (A137502 (n + 1)).toNat

end

end A358195.P9465589356817820485

/-!
# A358196: Numbers k such that 5^k and 8^k have the same leading digit.

The programs for A358196, there is no canonical definition to state claims against.
-/

/-! ## A358196.P13625104103055755558

`eq[A008952(3*n), A111395(n)]`
-/

namespace A358196.P13625104103055755558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008952 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111395 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358196.P13625104103055755558

/-!
# A358197: Numbers k such that 2^k, 5^k and 8^k have the same first digit.

The programs for A358197, there is no canonical definition to state claims against.
-/

/-! ## A358197.P12206640923420028248

`∩[A088935(n+1), A358196(n+1)]`
-/

namespace A358197.P12206640923420028248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088935 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358196 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358197.P12206640923420028248

/-! ## A358197.P10966283467361311199

`∩[A088935(n+1), A381462(n+1)]`
-/

namespace A358197.P10966283467361311199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088935 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358197.P10966283467361311199

