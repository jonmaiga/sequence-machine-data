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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A351900: a(n) is the smallest positive integer not the sum of one or more nonzero powers of p_0, p_1, ..., p_n, where p_0 = 1 and p_n = prime(n) for n >= 1.

The programs for A351900, there is no canonical definition to state claims against.
-/

/-! ## A351900.P14666983684865846434

`A331535(p?[A077442(n)])`
-/

namespace A351900.P14666983684865846434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331535 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A351900.P14666983684865846434

/-!
# A351901: Number of permutations of [n] having at least one repeated cycle length.

The programs for A351901, there is no canonical definition to state claims against.
-/

/-! ## A351901.P4503951633942707831

`A000142(n)-A007838(n)`
-/

namespace A351901.P4503951633942707831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A007838 n

end

end A351901.P4503951633942707831

/-! ## A351901.P17916700070624162707

`n!-A007838(n)`
-/

namespace A351901.P17916700070624162707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A007838 n

end

end A351901.P17916700070624162707

/-! ## A351901.P3344495251121002678

`Δ[A003422(n)]-A007838(n)`
-/

namespace A351901.P3344495251121002678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A007838 n

end

end A351901.P3344495251121002678

/-! ## A351901.P9362058668252299031

`n!-A129177(A180415(n+1))`
-/

namespace A351901.P9362058668252299031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A129177 (A180415 (n + 1)).toNat

end

end A351901.P9362058668252299031

/-! ## A351901.P11483737974101584150

`n!-A129177(∑[A133263(n)-n])`
-/

namespace A351901.P11483737974101584150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A129177 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A351901.P11483737974101584150

/-! ## A351901.P11911494684277273853

`A129177(A000125(n))-A007838(n)`
-/

namespace A351901.P11911494684277273853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129177 (A000125 n).toNat - A007838 n

end

end A351901.P11911494684277273853

/-! ## A351901.P11543210160670060750

`A000142(n)-A129177(A180415(n+1))`
-/

namespace A351901.P11543210160670060750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A129177 (A180415 (n + 1)).toNat

end

end A351901.P11543210160670060750

/-! ## A351901.P16214664165430389850

`A000142(n)-A129177(A000125(n)+n)`
-/

namespace A351901.P16214664165430389850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A129177 (A000125 n + (n : ℤ)).toNat

end

end A351901.P16214664165430389850

/-! ## A351901.P17217606017723110875

`A129177(A000125(n))-A129177(A180415(n+1))`
-/

namespace A351901.P17217606017723110875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129177 (A000125 n).toNat - A129177 (A180415 (n + 1)).toNat

end

end A351901.P17217606017723110875

/-!
# A351902: Number of ways to write n as w^2 + x^2 + y^2 + z^2 + 3*x*y*z, where w is a positive integer, and x,y,z are nonnegative integers with x <= y <= z.

The programs for A351902, there is no canonical definition to state claims against.
-/

/-! ## A351902.P7766742905220485474

`∑{e}[A285542(n+1)+A105812(n+3)+1, #]`
-/

namespace A351902.P7766742905220485474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285542 (n + 1) + A105812 (n + 3) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A351902.P7766742905220485474

/-! ## A351902.P992454160491258027

`A043562(A284610(3*n+1)+A178403(n+1))`
-/

namespace A351902.P992454160491258027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A284610 (3 * n + 1) + A178403 (n + 1)).toNat

end

end A351902.P992454160491258027

/-!
# A351903: a(n) is the smallest number k such that the symmetric representation of sigma(k) has at least one part of size n.

The programs for A351903, there is no canonical definition to state claims against.
-/

/-! ## A351903.P11591295360695028737

`fo[A241559(n+1)-1]+1`
-/

namespace A351903.P11591295360695028737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241559 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A351903.P11591295360695028737

/-!
# A351905: Expansion of e.g.f. exp(x * (1 - x^3)).

The programs for A351905, the canonical program `A351905.P7682327925430803317` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351905 has offset 0).

The definition of A351905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351905.P7682327925430803317

`n!*∑{#}[floor(n/4), (-1)^#*C(n-3*#, #)/(n-3*#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A351905

/-- `n!*∑{#}[floor(n/4), (-1)^#*C(n-3*#, #)/(n-3*#)!]` -/
def P7682327925430803317.Spec : Prop :=
  ∀ n, P7682327925430803317.a n = (A351905 n : ℚ)

end A351905

/-! ## A351905.P6809176714294164245

`A190875(n)-A005843(A052762(n))`
-/

namespace A351905.P6809176714294164245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190875 n - A005843 (A052762 n).toNat

end

end A351905.P6809176714294164245

namespace A351905

/-- `A190875(n)-A005843(A052762(n))` -/
def P6809176714294164245.Spec : Prop :=
  ∀ n, P6809176714294164245.a n = A351905 n

end A351905

/-! ## A351905.P10102051095495134070

`or(1, A293018(A073790(n)))`
-/

namespace A351905.P10102051095495134070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A293018 (A073790 n).toNat)

end

end A351905.P10102051095495134070

namespace A351905

/-- `or(1, A293018(A073790(n)))` -/
def P10102051095495134070.Spec : Prop :=
  ∀ n, P10102051095495134070.a n = A351905 n

end A351905

/-! ## A351905.P17269412978585130961

`or(1, A293018(A098755(n)))`
-/

namespace A351905.P17269412978585130961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A293018 (A098755 n).toNat)

end

end A351905.P17269412978585130961

namespace A351905

/-- `or(1, A293018(A098755(n)))` -/
def P17269412978585130961.Spec : Prop :=
  ∀ n, P17269412978585130961.a n = A351905 n

end A351905

/-! ## A351905.P1199445691700639368

`or(A287378(n)!, A293018(n))`
-/

namespace A351905.P1199445691700639368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.factorial (A287378 n).toNat : ℤ) (A293018 n)

end

end A351905.P1199445691700639368

namespace A351905

/-- `or(A287378(n)!, A293018(n))` -/
def P1199445691700639368.Spec : Prop :=
  ∀ n, P1199445691700639368.a n = A351905 n

end A351905

/-!
# A351906: Expansion of e.g.f. exp(x * (1 - x^4)).

The programs for A351906, the canonical program `A351906.P4540900046002162632` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351906 has offset 0).

The definition of A351906 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351906.P4540900046002162632

`n!*∑{#}[floor(n/5), (-1)^#*C(n-4*#, #)/(n-4*#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A351906

/-- `n!*∑{#}[floor(n/5), (-1)^#*C(n-4*#, #)/(n-4*#)!]` -/
def P4540900046002162632.Spec : Prop :=
  ∀ n, P4540900046002162632.a n = (A351906 n : ℚ)

end A351906

/-! ## A351906.P4258579081487934838

`2-A005408(5*12*C(n, 5))`
-/

namespace A351906.P4258579081487934838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A005408 (5 * (12 * Nat.choose n 5))

end

end A351906.P4258579081487934838

namespace A351906

/-- `2-A005408(5*12*C(n, 5))` -/
def P4258579081487934838.Spec : Prop :=
  ∀ n, P4258579081487934838.a n = A351906 n

end A351906

/-! ## A351906.P16510284986670514821

`2-A267881(5*12*C(n, 5))`
-/

namespace A351906.P16510284986670514821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A267881 (5 * (12 * Nat.choose n 5))

end

end A351906.P16510284986670514821

namespace A351906

/-- `2-A267881(5*12*C(n, 5))` -/
def P16510284986670514821.Spec : Prop :=
  ∀ n, P16510284986670514821.a n = A351906 n

end A351906

/-! ## A351906.P12757578623218076177

`A009531(2*6*10*C(n, 5))+1`
-/

namespace A351906.P12757578623218076177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (2 * (6 * (10 * Nat.choose n 5))) + 1

end

end A351906.P12757578623218076177

namespace A351906

/-- `A009531(2*6*10*C(n, 5))+1` -/
def P12757578623218076177.Spec : Prop :=
  ∀ n, P12757578623218076177.a n = A351906 n

end A351906

/-! ## A351906.P14690954015365102926

`1-A245092(2*6*10*C(n, 5))`
-/

namespace A351906.P14690954015365102926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A245092 (2 * (6 * (10 * Nat.choose n 5)))

end

end A351906.P14690954015365102926

namespace A351906

/-- `1-A245092(2*6*10*C(n, 5))` -/
def P14690954015365102926.Spec : Prop :=
  ∀ n, P14690954015365102926.a n = A351906 n

end A351906

/-!
# A351907: Number of prime quadruples p < q < r < prime(n) in arithmetic progression.

The programs for A351907, there is no canonical definition to state claims against.
-/

/-! ## A351907.P8739186535277510630

`Δ[A351908(C(2, n)+n)]`
-/

namespace A351907.P8739186535277510630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351908 (Nat.choose 2 n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A351907.P8739186535277510630

/-! ## A351907.P15570540181539283096

`Δ[A351908(round(acot(n)+n))]`
-/

namespace A351907.P15570540181539283096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351908 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A351907.P15570540181539283096

/-! ## A351907.P2243477516939390700

`Δ[A351908(n^floor(atan(n)))]`
-/

namespace A351907.P2243477516939390700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351908 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A351907.P2243477516939390700

/-! ## A351907.P6991407956539038166

`Δ[A351908(1+abs(1-n))]`
-/

namespace A351907.P6991407956539038166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351908 (1 + |1 - (n : ℤ)|).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A351907.P6991407956539038166

/-! ## A351907.P437374970355471508

`Δ[A351908(A028310(n))%A016900(n)]`
-/

namespace A351907.P437374970355471508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A351908 (A028310 n).toNat) (A016900 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A351907.P437374970355471508

/-! ## A351907.P5906606990886272859

`A351908(n+1)-A351908(A028310(n))`
-/

namespace A351907.P5906606990886272859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351908 (n + 1) - A351908 (A028310 n).toNat

end

end A351907.P5906606990886272859

/-! ## A351907.P14315341016087765160

`A351908(n+1)-A351908(A000007(n)+n)`
-/

namespace A351907.P14315341016087765160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351908 (n + 1) - A351908 (A000007 n + (n : ℤ)).toNat

end

end A351907.P14315341016087765160

/-!
# A351908: Number of prime quadruples p < q < r < s in arithmetic progression with all members less than or equal to prime(n).

The programs for A351908, there is no canonical definition to state claims against.
-/

/-! ## A351908.P10314650110118504670

`∑[A351907(1+n)]`
-/

namespace A351908.P10314650110118504670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351907 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A351908.P10314650110118504670

/-! ## A351908.P5922435731421165548

`A351907(n+1)+a(n-1)` with `a(0)=0, a(1)=0`
-/

namespace A351908.P5922435731421165548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  A351907 (n + 1) + a (n - 1)

end

end A351908.P5922435731421165548

/-! ## A351908.P14968819572168143331

`A351907(n+1)+A094382(A008578(n+1))`
-/

namespace A351908.P14968819572168143331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351907 (n + 1) + A094382 (A008578 (n + 1)).toNat

end

end A351908.P14968819572168143331

/-! ## A351908.P16493835488554244992

`A094382(p?[xor(1, n)])`
-/

namespace A351908.P16493835488554244992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094382 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A351908.P16493835488554244992

/-!
# A351910: Numbers k >= 1 such that A053818(k) divided by A000010(k) is an integer.

The programs for A351910, there is no canonical definition to state claims against.
-/

/-! ## A351910.P16724701248819793708

`eq[3, A355001(n+8^A001222(n+1)+1)]+1`
-/

namespace A351910.P16724701248819793708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355001 (SequenceMachineLib.roundAway ((n : ℚ) + (8 : ℚ) ^ (A001222 (n + 1) : ℤ) + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A351910.P16724701248819793708

/-!
# A351911: a(n) is the least integer m such that every m-element subset of {1,2,3,...,n} contains two nonempty and disjoint subsets whose sums are equal.

The programs for A351911, the canonical program `A351911.P15690135084485346349` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351911 has offset 3).

The definition of A351911 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A201052, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A351911.P15690135084485346349

`1+A201052(n+3)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A351911

/-- `1+A201052(n+3)` -/
def P15690135084485346349.Spec : Prop :=
  ∀ n, P15690135084485346349.a n = A351911 (n + 3)

theorem P15690135084485346349.correct : P15690135084485346349.Spec := by
  intro n
  simp only [A351911, Nat.add_sub_cancel]

end A351911

/-! ## A351911.P15646517233440723480

`floor(log2(A000404(2*n+5)-A212620(n+1)))`
-/

namespace A351911.P15646517233440723480
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A000404 (2 * n + 5) - A212620 (n + 1)).toNat

end

end A351911.P15646517233440723480

namespace A351911

/-- `floor(log2(A000404(2*n+5)-A212620(n+1)))` -/
def P15646517233440723480.Spec : Prop :=
  ∀ n, (P15646517233440723480.a n : ℤ) = A351911 (n + 3)

end A351911

/-! ## A351911.P4855662272134789216

`A327008(A000196(3*n+4)+n+4)`
-/

namespace A351911.P4855662272134789216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327008 (A000196 (3 * n + 4) + (n + 4 : ℤ)).toNat

end

end A351911.P4855662272134789216

namespace A351911

/-- `A327008(A000196(3*n+4)+n+4)` -/
def P4855662272134789216.Spec : Prop :=
  ∀ n, P4855662272134789216.a n = A351911 (n + 3)

end A351911

/-! ## A351911.P15399436398116246653

`A327008(A037259(1+n))`
-/

namespace A351911.P15399436398116246653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327008 (A037259 (1 + n)).toNat

end

end A351911.P15399436398116246653

namespace A351911

/-- `A327008(A037259(1+n))` -/
def P15399436398116246653.Spec : Prop :=
  ∀ n, P15399436398116246653.a n = A351911 (n + 3)

end A351911

/-! ## A351911.P13901833577058898608

`comp[(A383143(n)-1)*A261913(n)]-n`
-/

namespace A351911.P13901833577058898608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A383143 n - 1) * A261913 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A351911.P13901833577058898608

namespace A351911

/-- `comp[(A383143(n)-1)*A261913(n)]-n` -/
def P13901833577058898608.Spec : Prop :=
  ∀ n, P13901833577058898608.a n = A351911 (n + 3)

end A351911

/-! ## A351911.P10277956628751372880

`A000005(5^A278044(n+3))`
-/

namespace A351911.P10277956628751372880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (A278044 (n + 3) : ℤ))).toNat

end

end A351911.P10277956628751372880

namespace A351911

/-- `A000005(5^A278044(n+3))` -/
def P10277956628751372880.Spec : Prop :=
  ∀ n, P10277956628751372880.a n = A351911 (n + 3)

end A351911

/-! ## A351911.P290721141752290616

`A185679(A238410(n+1)+A112651(3*n+4))`
-/

namespace A351911.P290721141752290616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185679 (A238410 (n + 1) + A112651 (3 * n + 4)).toNat

end

end A351911.P290721141752290616

namespace A351911

/-- `A185679(A238410(n+1)+A112651(3*n+4))` -/
def P290721141752290616.Spec : Prop :=
  ∀ n, P290721141752290616.a n = A351911 (n + 3)

end A351911

/-! ## A351911.P10901424684465348060

`A134021(A395835(2*n+3)+A000414(n+1))`
-/

namespace A351911.P10901424684465348060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134021 (A395835 (2 * n + 3) + A000414 (n + 1)).toNat

end

end A351911.P10901424684465348060

namespace A351911

/-- `A134021(A395835(2*n+3)+A000414(n+1))` -/
def P10901424684465348060.Spec : Prop :=
  ∀ n, P10901424684465348060.a n = A351911 (n + 3)

end A351911

/-! ## A351911.P15573616365239664290

`ceil(log2(A363464(n+1)))`
-/

namespace A351911.P15573616365239664290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A363464 (n + 1) : ℝ)⌉

end

end A351911.P15573616365239664290

namespace A351911

/-- `ceil(log2(A363464(n+1)))` -/
def P15573616365239664290.Spec : Prop :=
  ∀ n, P15573616365239664290.a n = A351911 (n + 3)

end A351911

/-! ## A351911.P4716825801914869275

`A029837(A363464(n+1))`
-/

namespace A351911.P4716825801914869275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A363464 (n + 1)).toNat

end

end A351911.P4716825801914869275

namespace A351911

/-- `A029837(A363464(n+1))` -/
def P4716825801914869275.Spec : Prop :=
  ∀ n, P4716825801914869275.a n = A351911 (n + 3)

end A351911

/-!
# A351912: Period of binary representation of 1/n, or 0 if 1/n terminates.

The programs for A351912, there is no canonical definition to state claims against.
-/

/-! ## A351912.P7931647271012741178

`ceil(sqrt(A007733(n+1)²-1))`
-/

namespace A351912.P7931647271012741178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A007733 (n + 1) ^ 2 - 1 : ℝ)⌉

end

end A351912.P7931647271012741178

/-! ## A351912.P3952866478754745417

`round(sqrt(A066799(∑[n+2])²-1))`
-/

namespace A351912.P3952866478754745417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A066799 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - 1 : ℝ))

end

end A351912.P3952866478754745417

/-! ## A351912.P12015132252583946294

`round(sqrt(A007733(2*(n+1))²-1))`
-/

namespace A351912.P12015132252583946294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A007733 (2 * (n + 1)) ^ 2 - 1 : ℝ))

end

end A351912.P12015132252583946294

/-! ## A351912.P7091022074663611543

`A024222((n+1)/2^val(n+1, 2))`
-/

namespace A351912.P7091022074663611543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024222 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A351912.P7091022074663611543

/-! ## A351912.P8579854111758744672

`ceil(sqrt(2*C(A007733(2*n+2), 2)))`
-/

namespace A351912.P8579854111758744672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * Nat.choose (A007733 (2 * n + 2)).toNat 2 : ℝ)⌉

end

end A351912.P8579854111758744672

/-! ## A351912.P1334508972324215849

`A087156(A007733(n+1))`
-/

namespace A351912.P1334508972324215849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087156 (A007733 (n + 1)).toNat

end

end A351912.P1334508972324215849

/-! ## A351912.P11806967866687103311

`A007733(n+1)-A036987(n)`
-/

namespace A351912.P11806967866687103311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (n + 1) - A036987 n

end

end A351912.P11806967866687103311

/-! ## A351912.P1436417925116202514

`A007733(n+1)*A043545(n)`
-/

namespace A351912.P1436417925116202514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (n + 1) * A043545 n

end

end A351912.P1436417925116202514

/-! ## A351912.P13820052962738832642

`A007733(n+1)%A101623(n)`
-/

namespace A351912.P13820052962738832642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007733 (n + 1)) (A101623 n)

end

end A351912.P13820052962738832642

/-! ## A351912.P7669657916397136080

`A054703(n+1)-A135523(n+1)`
-/

namespace A351912.P7669657916397136080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054703 (n + 1) - A135523 (n + 1)

end

end A351912.P7669657916397136080

/-!
# A351915: Number of polynomials of degree n over GF(2) in which the degrees of all distinct irreducible factors are distinct.

The programs for A351915, there is no canonical definition to state claims against.
-/

/-! ## A351915.P15129569961372102038

`A383471(n)+A333768(A335472(n))`
-/

namespace A351915.P15129569961372102038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383471 n + A333768 (A335472 n).toNat

end

end A351915.P15129569961372102038

/-! ## A351915.P17473197906103679881

`A218867(A005384(n+1))+A008618(A168596(n))`
-/

namespace A351915.P17473197906103679881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218867 (A005384 (n + 1)).toNat + A008618 (A168596 n).toNat

end

end A351915.P17473197906103679881

/-! ## A351915.P18135379381863941798

`A080595(A176962(n))`
-/

namespace A351915.P18135379381863941798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080595 (A176962 n).toNat

end

end A351915.P18135379381863941798

/-! ## A351915.P17329484004879216638

`A172471(A360168(n))`
-/

namespace A351915.P17329484004879216638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A360168 n).toNat

end

end A351915.P17329484004879216638

/-! ## A351915.P12572150358184658379

`A177849(A250605(n+1))`
-/

namespace A351915.P12572150358184658379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177849 (A250605 (n + 1)).toNat

end

end A351915.P12572150358184658379

/-!
# A351916: a(1) = a(2) = 1; for n >= 2, a(n+1) = (a(n)^7 + 1)/a(n-1).

The programs for A351916, there is no canonical definition to state claims against.
-/

/-! ## A351916.P15906018192729167385

`(a(n-1)^7+1)/a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A351916.P15906018192729167385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (a (n - 1) ^ 7 + 1) / a (n - 2)

end

end A351916.P15906018192729167385

/-!
# A351917: G.f. A(x) = lim_{n->infinity} F(n), where F(0) = 1, F(n) = ( F(n-1)^n + (n*x)^n )^(1/n) for n = 1,2,3,...

The programs for A351917, there is no canonical definition to state claims against.
-/

/-! ## A351917.P14648697231068621544

`A296357(2*A185183(n))`
-/

namespace A351917.P14648697231068621544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296357 (2 * A185183 n).toNat

end

end A351917.P14648697231068621544

/-! ## A351917.P3589171992577263615

`A269371(A053507(n+1))+1`
-/

namespace A351917.P3589171992577263615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269371 (A053507 (n + 1)).toNat + 1

end

end A351917.P3589171992577263615

/-!
# A351918: G.f. A(x) satisfies: [x^n] (1 + n*x - A(x))^(2*n+1) = 0, for n > 0.

The programs for A351918, there is no canonical definition to state claims against.
-/

/-! ## A351918.P13719843590129126580

`A114871(A145112(∑[n]))`
-/

namespace A351918.P13719843590129126580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114871 (A145112 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A351918.P13719843590129126580

/-!
# A351919: E.g.f. A(x) satisfies: Sum_{k=0..n} [x^k/k!] 1/A(x)^(n+1-k) = 0 for n > 0.

The programs for A351919, there is no canonical definition to state claims against.
-/

/-! ## A351919.P17679714981470917246

`A008617(A000111(n)*(3*n+4))`
-/

namespace A351919.P17679714981470917246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (A000111 n * (3 * n + 4 : ℤ)).toNat

end

end A351919.P17679714981470917246

/-!
# A351920: E.g.f. A(x) satisfies: A(x/A(x)) = A(x) / (A(x) - x*A(x)').

The programs for A351920, there is no canonical definition to state claims against.
-/

/-! ## A351920.P12717424935172781674

`xor(-a(and(n, n-1)), A319759(2*(n+1)))` with `a(0)=1, a(1)=1`
-/

namespace A351920.P12717424935172781674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.xor (-a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat) (A319759 (2 * (n + 1)))

end

end A351920.P12717424935172781674

/-!
# A351923: Number of ordered pairs of positive integers (s,t), s,t <= n, such that (s^t) | n.

The programs for A351923, the canonical program `A351923.P5900735276508586646` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351923 has offset 1).

The definition of A351923 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A309891, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A351923.P5900735276508586646

`A309891(n+1)+n+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A351923

/-- `A309891(n+1)+n+1` -/
def P5900735276508586646.Spec : Prop :=
  ∀ n, P5900735276508586646.a n = A351923 (n + 1)

theorem P5900735276508586646.correct : P5900735276508586646.Spec := by
  intro n
  simp only [A351923, Nat.add_sub_cancel]

end A351923

/-! ## A351923.P9737610419951856205

`A169594(1+n)+n`
-/

namespace A351923.P9737610419951856205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169594 (1 + n) + (n : ℤ)

end

end A351923.P9737610419951856205

namespace A351923

/-- `A169594(1+n)+n` -/
def P9737610419951856205.Spec : Prop :=
  ∀ n, P9737610419951856205.a n = A351923 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9737610419951856205.correct : P9737610419951856205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A351923] [A351923.P9737610419951856205.a, A351923.P5900735276508586646.a] [A169594, A169594.P11711463441633845639.f1, A169594.P11711463441633845639.a, A309891, A309891.P3186262545884816110.a, A089723, A089723.P5950569877273017663.f1, A089723.P5950569877273017663.a, A052409, A052409.P6239454430129886752.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A067029, A067029.P8935409760018782162.a]

end A351923

/-! ## A351923.P7256940584730073459

`A309891(1+n)+1+n`
-/

namespace A351923.P7256940584730073459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309891 (1 + n) + 1 + (n : ℤ)

end

end A351923.P7256940584730073459

namespace A351923

/-- `A309891(1+n)+1+n` -/
def P7256940584730073459.Spec : Prop :=
  ∀ n, P7256940584730073459.a n = A351923 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7256940584730073459.correct : P7256940584730073459.Spec := by
  intro n
  simp only [A351923, Nat.add_sub_cancel, A351923.P7256940584730073459.a, A351923.P5900735276508586646.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A351923

/-! ## A351923.P10265319163325696951

`∑{d}[n+1, A089723(#)]+n`
-/

namespace A351923.P10265319163325696951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A089723 d + (n : ℤ)

end

end A351923.P10265319163325696951

namespace A351923

/-- `∑{d}[n+1, A089723(#)]+n` -/
def P10265319163325696951.Spec : Prop :=
  ∀ n, P10265319163325696951.a n = A351923 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10265319163325696951.correct : P10265319163325696951.Spec := by
  intro n
  simp only [A351923, Nat.add_sub_cancel, A351923.P10265319163325696951.f1, A351923.P10265319163325696951.a, A351923.P5900735276508586646.a, A089723, A089723.P5950569877273017663.f1, A089723.P5950569877273017663.a, A309891, A309891.P3186262545884816110.a, A052409, A052409.P6239454430129886752.a, A169594, A169594.P11711463441633845639.f1, A169594.P11711463441633845639.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A067029, A067029.P8935409760018782162.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A351923

/-! ## A351923.P4082624524934974649

`A342929(A101296(n+1))+n`
-/

namespace A351923.P4082624524934974649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342929 (A101296 (n + 1)).toNat + (n : ℤ)

end

end A351923.P4082624524934974649

namespace A351923

/-- `A342929(A101296(n+1))+n` -/
def P4082624524934974649.Spec : Prop :=
  ∀ n, P4082624524934974649.a n = A351923 (n + 1)

end A351923

/-! ## A351923.P17353449969696350027

`∑{d}[n+1, A000005(A253641(#))]+n`
-/

namespace A351923.P17353449969696350027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 (A253641 d).toNat + (n : ℤ)

end

end A351923.P17353449969696350027

namespace A351923

/-- `∑{d}[n+1, A000005(A253641(#))]+n` -/
def P17353449969696350027.Spec : Prop :=
  ∀ n, P17353449969696350027.a n = A351923 (n + 1)

end A351923

/-! ## A351923.P12184718523361196542

`A334739(A087560(n+1))+1+n`
-/

namespace A351923.P12184718523361196542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334739 (A087560 (n + 1)).toNat + 1 + (n : ℤ)

end

end A351923.P12184718523361196542

namespace A351923

/-- `A334739(A087560(n+1))+1+n` -/
def P12184718523361196542.Spec : Prop :=
  ∀ n, P12184718523361196542.a n = A351923 (n + 1)

end A351923

/-! ## A351923.P7214130015386936061

`A056239(A293514(n+1))+1+n`
-/

namespace A351923.P7214130015386936061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A293514 (n + 1)).toNat + 1 + (n : ℤ)

end

end A351923.P7214130015386936061

namespace A351923

/-- `A056239(A293514(n+1))+1+n` -/
def P7214130015386936061.Spec : Prop :=
  ∀ n, P7214130015386936061.a n = A351923 (n + 1)

end A351923

/-!
# A351924: The number of vertices on a diagonal of a regular 2n-gon when all its vertices are connected by lines and where the diagonal passes through the center of the 2n-gon.

The programs for A351924, there is no canonical definition to state claims against.
-/

/-! ## A351924.P6506314204013459987

`lt[A000005(A349271(n+1)), A001055(n+1)]`
-/

namespace A351924.P6506314204013459987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A349271 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A351924.P6506314204013459987

/-! ## A351924.P13637457563564355987

`A089401(∪[A339036(2*(n+2)), A002244(3*(n+1))])`
-/

namespace A351924.P13637457563564355987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339036 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002244 (3 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089401 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A351924.P13637457563564355987

/-! ## A351924.P11810329689597457927

`A162294(n+1)-gcd(A079356(n+2), A353430(2*n+3))`
-/

namespace A351924.P11810329689597457927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162294 (n + 1) - (Int.gcd (A079356 (n + 2)) (A353430 (2 * n + 3)) : ℤ)

end

end A351924.P11810329689597457927

/-!
# A351925: Squares which are the concatenation of two primes.

The programs for A351925, there is no canonical definition to state claims against.
-/

/-! ## A351925.P14558362618437497312

`∩[A121609(n+1), n²]`
-/

namespace A351925.P14558362618437497312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121609 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A351925.P14558362618437497312

/-! ## A351925.P8680754912875109522

`∩[A225135(n+1), A121609(n+1)]`
-/

namespace A351925.P8680754912875109522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225135 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121609 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A351925.P8680754912875109522

/-! ## A351925.P11086480414081949407

`∩[A106582(n+1), n²]`
-/

namespace A351925.P11086480414081949407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106582 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A351925.P11086480414081949407

/-! ## A351925.P16133062209603684485

`filter[A106582(n+1), A098108(#)]`
-/

namespace A351925.P16133062209603684485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106582 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A098108 (f1 j).toNat = 1) n)

end

end A351925.P16133062209603684485

/-! ## A351925.P14010186013651289151

`filter[A121609(n+1), A098108(#)]`
-/

namespace A351925.P14010186013651289151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121609 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A098108 (f1 j).toNat = 1) n)

end

end A351925.P14010186013651289151

/-!
# A351926: a(n) = Sum_{d|n, p|n, (p^d)|n, p prime} p.

The programs for A351926, there is no canonical definition to state claims against.
-/

/-! ## A351926.P5257834933669119303

`A087960((n+1)*Δ[n^3])+∑{p}[n+1, #]+1`
-/

namespace A351926.P5257834933669119303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 ((n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat + ((∑ p ∈ Nat.primeFactors (f2 n), p + 1 : ℕ) : ℤ)

end

end A351926.P5257834933669119303

/-! ## A351926.P2801247867450382226

`A345310(n+1)%A187550(n+1)`
-/

namespace A351926.P2801247867450382226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345310 (n + 1)) (A187550 (n + 1 + 65))

end

end A351926.P2801247867450382226

/-! ## A351926.P11100351578697933524

`A010673(A134171(n+1))+∑{p}[n+1, #]`
-/

namespace A351926.P11100351578697933524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 (A134171 (n + 1)).toNat + ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ)

end

end A351926.P11100351578697933524

/-! ## A351926.P16866707657382617511

`∑{p}[n+1, #*val(n+1, #)]-A078771(A187829(n+1))`
-/

namespace A351926.P16866707657382617511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) - A078771 (A187829 (n + 1)).toNat

end

end A351926.P16866707657382617511

/-! ## A351926.P4920538966725014085

`A345303(n+1)/A046643(A046630(n))`
-/

namespace A351926.P4920538966725014085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345303 (n + 1) : ℚ) / (A046643 (A046630 n).toNat : ℚ)

end

end A351926.P4920538966725014085

/-!
# A351929: Expansion of e.g.f. exp(x - x^3/6).

The programs for A351929, the canonical program `A351929.P14404470183204653642` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351929 has offset 0).

The definition of A351929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351929.P14404470183204653642

`a(n-1)-C(n-1, 2)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A351929

/-- `a(n-1)-C(n-1, 2)*a(n-3)` -/
def P14404470183204653642.Spec : Prop :=
  ∀ n, P14404470183204653642.a n = A351929 n

theorem P14404470183204653642.correct : P14404470183204653642.Spec := by
  intro n
  simp only [A351929]

end A351929

/-! ## A351929.P11030339556394335963

`A362302(∑[n+2]-1)`
-/

namespace A351929.P11030339556394335963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362302 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A351929.P11030339556394335963

namespace A351929

/-- `A362302(∑[n+2]-1)` -/
def P11030339556394335963.Spec : Prop :=
  ∀ n, P11030339556394335963.a n = A351929 n

end A351929

/-!
# A351930: Expansion of e.g.f. exp(x - x^4/24).

The programs for A351930, the canonical program `A351930.P8490410005937881530` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351930 has offset 0).

The definition of A351930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351930.P8490410005937881530

`a(n-1)-C(n-1, 3)*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A351930

/-- `a(n-1)-C(n-1, 3)*a(n-4)` -/
def P8490410005937881530.Spec : Prop :=
  ∀ n, P8490410005937881530.a n = A351930 n

theorem P8490410005937881530.correct : P8490410005937881530.Spec := by
  intro n
  simp only [A351930]

end A351930

/-! ## A351930.P5642786989046921825

`1-C(n, 4)/A344651(C(n, 4))`
-/

namespace A351930.P5642786989046921825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose n 4 : ℚ) / (A344651 (Nat.choose n 4) : ℚ)

end

end A351930.P5642786989046921825

namespace A351930

/-- `1-C(n, 4)/A344651(C(n, 4))` -/
def P5642786989046921825.Spec : Prop :=
  ∀ n, P5642786989046921825.a n = (A351930 n : ℚ)

end A351930

/-! ## A351930.P5519594602595029725

`1-C(floor(log2(A323357(2*(n+1)))), 4)`
-/

namespace A351930.P5519594602595029725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (Nat.log 2 (A323357 (2 * (n + 1))).toNat) 4 : ℤ)

end

end A351930.P5519594602595029725

namespace A351930

/-- `1-C(floor(log2(A323357(2*(n+1)))), 4)` -/
def P5519594602595029725.Spec : Prop :=
  ∀ n, P5519594602595029725.a n = A351930 n

end A351930

/-! ## A351930.P14641728683212136085

`1-A346752(A073790(n))`
-/

namespace A351930.P14641728683212136085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A346752 (A073790 n).toNat

end

end A351930.P14641728683212136085

namespace A351930

/-- `1-A346752(A073790(n))` -/
def P14641728683212136085.Spec : Prop :=
  ∀ n, P14641728683212136085.a n = A351930 n

end A351930

/-! ## A351930.P13770567039171112470

`1-A346752(A098755(n))`
-/

namespace A351930.P13770567039171112470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A346752 (A098755 n).toNat

end

end A351930.P13770567039171112470

namespace A351930

/-- `1-A346752(A098755(n))` -/
def P13770567039171112470.Spec : Prop :=
  ∀ n, P13770567039171112470.a n = A351930 n

end A351930

/-!
# A351931: Expansion of e.g.f. exp(x - x^5/120).

The programs for A351931, the canonical program `A351931.P4581366867110578014` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351931 has offset 0).

The definition of A351931 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351931.P4581366867110578014

`a(n-1)-C(n-1, 4)*a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A351931

/-- `a(n-1)-C(n-1, 4)*a(n-5)` -/
def P4581366867110578014.Spec : Prop :=
  ∀ n, P4581366867110578014.a n = A351931 n

theorem P4581366867110578014.correct : P4581366867110578014.Spec := by
  intro n
  simp only [A351931]

end A351931

/-! ## A351931.P6226255373961249242

`A289306(n-A059995(A062399(n)))`
-/

namespace A351931.P6226255373961249242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289306 ((n : ℤ) - A059995 (A062399 n).toNat).toNat

end

end A351931.P6226255373961249242

namespace A351931

/-- `A289306(n-A059995(A062399(n)))` -/
def P6226255373961249242.Spec : Prop :=
  ∀ n, P6226255373961249242.a n = A351931 n

end A351931

/-! ## A351931.P7312385080584840196

`A289306(A062399(n))/A063014(n)`
-/

namespace A351931.P7312385080584840196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289306 (A062399 n).toNat : ℚ) / (A063014 n : ℚ)

end

end A351931.P7312385080584840196

namespace A351931

/-- `A289306(A062399(n))/A063014(n)` -/
def P7312385080584840196.Spec : Prop :=
  ∀ n, P7312385080584840196.a n = (A351931 n : ℚ)

end A351931

/-! ## A351931.P16882428510965691758

`A289306(n)/A284582(A003724(n))`
-/

namespace A351931.P16882428510965691758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289306 n : ℚ) / (A284582 (A003724 n).toNat : ℚ)

end

end A351931.P16882428510965691758

namespace A351931

/-- `A289306(n)/A284582(A003724(n))` -/
def P16882428510965691758.Spec : Prop :=
  ∀ n, P16882428510965691758.a n = (A351931 n : ℚ)

end A351931

/-! ## A351931.P1535008627893620591

`A289306(A062399(n))/A348290(n)`
-/

namespace A351931.P1535008627893620591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289306 (A062399 n).toNat : ℚ) / (A348290 n : ℚ)

end

end A351931.P1535008627893620591

namespace A351931

/-- `A289306(A062399(n))/A348290(n)` -/
def P1535008627893620591.Spec : Prop :=
  ∀ n, P1535008627893620591.a n = (A351931 n : ℚ)

end A351931

/-!
# A351932: Number of set partitions of [n] such that block sizes are either 1 or 4.

The programs for A351932, the canonical program `A351932.P13334305106192349873` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351932 has offset 0).

The definition of A351932 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351932.P13334305106192349873

`a(n-1)+C(n-1, 3)*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A351932

/-- `a(n-1)+C(n-1, 3)*a(n-4)` -/
def P13334305106192349873.Spec : Prop :=
  ∀ n, (P13334305106192349873.a n : ℤ) = A351932 n

theorem P13334305106192349873.correct : P13334305106192349873.Spec := by
  intro n
  simp only [A351932]

end A351932

/-! ## A351932.P13551579459004989584

`n!*∑{#}[floor(n/4), (1/24)^#*C(n-3*#, #)/(n-3*#)!]`
-/

namespace A351932.P13551579459004989584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, ((1 : ℚ) / 24) ^ k * (Nat.choose ((n : ℤ) - (3 * k : ℤ)).toNat k : ℚ) / (Nat.factorial ((n : ℤ) - (3 * k : ℤ)).toNat : ℚ))

end

end A351932.P13551579459004989584

namespace A351932

/-- `n!*∑{#}[floor(n/4), (1/24)^#*C(n-3*#, #)/(n-3*#)!]` -/
def P13551579459004989584.Spec : Prop :=
  ∀ n, P13551579459004989584.a n = (A351932 n : ℚ)

end A351932

/-! ## A351932.P5120618719535538194

`A038572(∑{d}[70*C(n, 8)+2*C(n, 4)+1, #])`
-/

namespace A351932.P5120618719535538194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  70 * Nat.choose n 8 + 2 * Nat.choose n 4 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A351932.P5120618719535538194

namespace A351932

/-- `A038572(∑{d}[70*C(n, 8)+2*C(n, 4)+1, #])` -/
def P5120618719535538194.Spec : Prop :=
  ∀ n, P5120618719535538194.a n = A351932 n

end A351932

/-! ## A351932.P2906852858920534989

`A000217(70*C(n, 8)+2*C(n, 4)+1)/(70*C(n, 8)+2*C(n, 4)+1)`
-/

namespace A351932.P2906852858920534989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (70 * Nat.choose n 8 + 2 * Nat.choose n 4 + 1) : ℚ) / (70 * Nat.choose n 8 + 2 * Nat.choose n 4 + 1 : ℚ)

end

end A351932.P2906852858920534989

namespace A351932

/-- `A000217(70*C(n, 8)+2*C(n, 4)+1)/(70*C(n, 8)+2*C(n, 4)+1)` -/
def P2906852858920534989.Spec : Prop :=
  ∀ n, P2906852858920534989.a n = (A351932 n : ℚ)

end A351932

/-! ## A351932.P11739399707588782049

`A145392(A341705(n))`
-/

namespace A351932.P11739399707588782049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145392 (A341705 n).toNat

end

end A351932.P11739399707588782049

namespace A351932

/-- `A145392(A341705(n))` -/
def P11739399707588782049.Spec : Prop :=
  ∀ n, P11739399707588782049.a n = A351932 n

end A351932

/-!
# A351933: Expansion of e.g.f. exp(x / (1 - x^2/2)).

The programs for A351933, there is no canonical definition to state claims against.
-/

/-! ## A351933.P10470222846958051685

`A081753(A088688(n)²)`
-/

namespace A351933.P10470222846958051685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081753 (A088688 n ^ 2).toNat

end

end A351933.P10470222846958051685

/-! ## A351933.P13357756250584082345

`A110658(3*A107595(n))`
-/

namespace A351933.P13357756250584082345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110658 (3 * A107595 n).toNat

end

end A351933.P13357756250584082345

/-! ## A351933.P3899796542216180370

`A133813(A380653(n^n))`
-/

namespace A351933.P3899796542216180370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133813 (A380653 (n ^ n)).toNat

end

end A351933.P3899796542216180370

/-!
# A351934: Expansion of e.g.f. exp(x / (1 - x^3/6)).

The programs for A351934, there is no canonical definition to state claims against.
-/

/-! ## A351934.P11641206634357819831

`lcm(n, A217657(n!))+1`
-/

namespace A351934.P11641206634357819831
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A217657 (Nat.factorial n)) + 1

end

end A351934.P11641206634357819831

/-!
# A351935: Expansion of e.g.f. exp(x / (1 - x^4/24)).

The programs for A351935, there is no canonical definition to state claims against.
-/

/-! ## A351935.P17349464480643058226

`A000026(A356608(n))`
-/

namespace A351935.P17349464480643058226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000026 (A356608 n).toNat

end

end A351935.P17349464480643058226

/-! ## A351935.P6791172346092186856

`A356608(A002998(n))`
-/

namespace A351935.P6791172346092186856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356608 (A002998 n).toNat

end

end A351935.P6791172346092186856

/-! ## A351935.P780273928169306269

`A023443(A356608(n)+1)`
-/

namespace A351935.P780273928169306269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A356608 n + 1).toNat

end

end A351935.P780273928169306269

/-!
# A351936: Expansion of e.g.f. exp(x / (1 - x^5/5!)).

The programs for A351936, there is no canonical definition to state claims against.
-/

/-! ## A351936.P17711822523870906312

`A008621(24*C(n, 6))`
-/

namespace A351936.P17711822523870906312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (24 * Nat.choose n 6)

end

end A351936.P17711822523870906312

/-! ## A351936.P12642625377438062864

`A008624(24*C(n, 6))`
-/

namespace A351936.P12642625377438062864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (24 * Nat.choose n 6)

end

end A351936.P12642625377438062864

/-! ## A351936.P11465821327219901595

`A110659(24*C(n, 6))`
-/

namespace A351936.P11465821327219901595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110659 (24 * Nat.choose n 6)

end

end A351936.P11465821327219901595

/-! ## A351936.P12406294141317910955

`A143569(A055649(n))`
-/

namespace A351936.P12406294141317910955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143569 (A055649 n).toNat

end

end A351936.P12406294141317910955

/-! ## A351936.P11509845351310447380

`A058207(A361700(n))`
-/

namespace A351936.P11509845351310447380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058207 (A361700 n).toNat

end

end A351936.P11509845351310447380

/-!
# A351938: a(0) = 1; a(n) = -a(n-1) + 2 * Sum_{k=0..floor((n-1)/2)} a(k) * a(n-2*k-1).

The programs for A351938, there is no canonical definition to state claims against.
-/

/-! ## A351938.P193836733176230047

`or(1, A000006(A148082(n)))`
-/

namespace A351938.P193836733176230047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A000006 (A148082 n).toNat)

end

end A351938.P193836733176230047

/-! ## A351938.P1354587909303309665

`or(1, A033182(A304218(n+1)))`
-/

namespace A351938.P1354587909303309665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A033182 (A304218 (n + 1)).toNat)

end

end A351938.P1354587909303309665

/-! ## A351938.P15521429958994927881

`or(A160338(A275426(n)), A251705(n+1))`
-/

namespace A351938.P15521429958994927881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A160338 (A275426 n).toNat) (A251705 (n + 1))

end

end A351938.P15521429958994927881

/-! ## A351938.P7193553892766656451

`or(A001221(A089981(n+1)), A251705(n+1))`
-/

namespace A351938.P7193553892766656451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001221 (A089981 (n + 1)).toNat) (A251705 (n + 1))

end

end A351938.P7193553892766656451

/-! ## A351938.P13192974272135675713

`or(A160338(A007721(n+1)), A251705(n+1))`
-/

namespace A351938.P13192974272135675713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A160338 (A007721 (n + 1)).toNat) (A251705 (n + 1))

end

end A351938.P13192974272135675713

/-!
# A351939: Irregular triangle read by rows: the n-th row contains the values 0..2^n-1 sorted first by Hamming weight and then by position in reflected Gray code.

The programs for A351939, there is no canonical definition to state claims against.
-/

/-! ## A351939.P7084897692889739182

`A115352(A276441(n+1))%A118756(n+1)`
-/

namespace A351939.P7084897692889739182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A115352 (A276441 (n + 1)).toNat) (A118756 (n + 1))

end

end A351939.P7084897692889739182

/-!
# A351940: a(n) is the number of partitions of the set {1,2,...,n} into lists having a prime number of elements.

The programs for A351940, there is no canonical definition to state claims against.
-/

/-! ## A351940.P1601504945412079173

`A000002(A002293(n))*A376512(n)`
-/

namespace A351940.P1601504945412079173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (A002293 n).toNat * A376512 n

end

end A351940.P1601504945412079173

/-! ## A351940.P9223853303700150768

`A285572(A000262(n))*A376512(n)`
-/

namespace A351940.P9223853303700150768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285572 (A000262 n).toNat * A376512 n

end

end A351940.P9223853303700150768

/-! ## A351940.P7555644211417296928

`A274879(n)*A274881(A287542(n))`
-/

namespace A351940.P7555644211417296928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274879 n * A274881 (A287542 n).toNat

end

end A351940.P7555644211417296928

/-!
# A351942: Arithmetic derivative of A181819(n), where A181819(n) = Product prime(e(i)) when n = Product prime(i)^e(i).

The programs for A351942, the canonical program `A351942.P16038131348684486371` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351942 has offset 1).

The definition of A351942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351942.P16038131348684486371

`A003415(A181819(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A351942

/-- `A003415(A181819(n+1))` -/
def P16038131348684486371.Spec : Prop :=
  ∀ n, P16038131348684486371.a n = A351942 (n + 1)

theorem P16038131348684486371.correct : P16038131348684486371.Spec := by
  intro n
  simp only [A351942, Nat.add_sub_cancel]

end A351942

/-! ## A351942.P754905703474599100

`A351944(n+1)*A351945(n+1)`
-/

namespace A351942.P754905703474599100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351944 (n + 1) * A351945 (n + 1)

end

end A351942.P754905703474599100

namespace A351942

/-- `A351944(n+1)*A351945(n+1)` -/
def P754905703474599100.Spec : Prop :=
  ∀ n, P754905703474599100.a n = A351942 (n + 1)

end A351942

/-! ## A351942.P14592052814895509269

`A319703(2*A181819(n+1))`
-/

namespace A351942.P14592052814895509269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319703 (2 * A181819 (n + 1)).toNat

end

end A351942.P14592052814895509269

namespace A351942

/-- `A319703(2*A181819(n+1))` -/
def P14592052814895509269.Spec : Prop :=
  ∀ n, P14592052814895509269.a n = A351942 (n + 1)

end A351942

/-! ## A351942.P5627646625162561490

`∑{d}[A181819(n+1), A300251(#)]`
-/

namespace A351942.P5627646625162561490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A300251 d

end

end A351942.P5627646625162561490

namespace A351942

/-- `∑{d}[A181819(n+1), A300251(#)]` -/
def P5627646625162561490.Spec : Prop :=
  ∀ n, P5627646625162561490.a n = A351942 (n + 1)

end A351942

/-! ## A351942.P12486732965840184355

`A003557(A181819(n+1))*A351945(n+1)`
-/

namespace A351942.P12486732965840184355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A181819 (n + 1)).toNat * A351945 (n + 1)

end

end A351942.P12486732965840184355

namespace A351942

/-- `A003557(A181819(n+1))*A351945(n+1)` -/
def P12486732965840184355.Spec : Prop :=
  ∀ n, P12486732965840184355.a n = A351942 (n + 1)

end A351942

/-! ## A351942.P7980395824538534353

`A342001(A181819(n+1))*A351944(n+1)`
-/

namespace A351942.P7980395824538534353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (A181819 (n + 1)).toNat * A351944 (n + 1)

end

end A351942.P7980395824538534353

namespace A351942

/-- `A342001(A181819(n+1))*A351944(n+1)` -/
def P7980395824538534353.Spec : Prop :=
  ∀ n, P7980395824538534353.a n = A351942 (n + 1)

end A351942

/-! ## A351942.P7699674664006456878

`A181819(n+1)/A329601(n+1)*A351945(n+1)`
-/

namespace A351942.P7699674664006456878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (A329601 (n + 1) : ℚ) * (A351945 (n + 1) : ℚ)

end

end A351942.P7699674664006456878

namespace A351942

/-- `A181819(n+1)/A329601(n+1)*A351945(n+1)` -/
def P7699674664006456878.Spec : Prop :=
  ∀ n, P7699674664006456878.a n = (A351942 (n + 1) : ℚ)

end A351942

/-! ## A351942.P15090746701373999002

`A342001(A329601(n+1)*A351944(n+1))*A351944(n+1)`
-/

namespace A351942.P15090746701373999002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (A329601 (n + 1) * A351944 (n + 1)).toNat * A351944 (n + 1)

end

end A351942.P15090746701373999002

namespace A351942

/-- `A342001(A329601(n+1)*A351944(n+1))*A351944(n+1)` -/
def P15090746701373999002.Spec : Prop :=
  ∀ n, P15090746701373999002.a n = A351942 (n + 1)

end A351942

/-! ## A351942.P10216094144693367112

`A329033(A238745(n+1))`
-/

namespace A351942.P10216094144693367112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329033 (A238745 (n + 1)).toNat

end

end A351942.P10216094144693367112

namespace A351942

/-- `A329033(A238745(n+1))` -/
def P10216094144693367112.Spec : Prop :=
  ∀ n, P10216094144693367112.a n = A351942 (n + 1)

end A351942

/-!
# A351943: a(n) = A069359(A181819(n)).

The programs for A351943, the canonical program `A351943.P14893176643367496958` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351943 has offset 1).

The definition of A351943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351943.P14893176643367496958

`A069359(A181819(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A351943

/-- `A069359(A181819(n+1))` -/
def P14893176643367496958.Spec : Prop :=
  ∀ n, P14893176643367496958.a n = A351943 (n + 1)

theorem P14893176643367496958.correct : P14893176643367496958.Spec := by
  intro n
  simp only [A351943, Nat.add_sub_cancel]

end A351943

/-! ## A351943.P16823821137425026936

`∑{d}[A181819(n+1), A117494(#)]`
-/

namespace A351943.P16823821137425026936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A117494 d

end

end A351943.P16823821137425026936

namespace A351943

/-- `∑{d}[A181819(n+1), A117494(#)]` -/
def P16823821137425026936.Spec : Prop :=
  ∀ n, P16823821137425026936.a n = A351943 (n + 1)

end A351943

/-! ## A351943.P305797999023416450

`A342001(A181819(n+1)/A351944(n+1))*A351944(n+1)`
-/

namespace A351943.P305797999023416450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (SequenceMachineLib.roundAway ((A181819 (n + 1) : ℚ) / (A351944 (n + 1) : ℚ))).toNat * A351944 (n + 1)

end

end A351943.P305797999023416450

namespace A351943

/-- `A342001(A181819(n+1)/A351944(n+1))*A351944(n+1)` -/
def P305797999023416450.Spec : Prop :=
  ∀ n, P305797999023416450.a n = A351943 (n + 1)

end A351943

/-!
# A351944: a(n) = A003557(A181819(n)).

The programs for A351944, the canonical program `A351944.P14291555514904537231` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351944 has offset 1).

The definition of A351944 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351944.P14291555514904537231

`A003557(A181819(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A351944

/-- `A003557(A181819(n+1))` -/
def P14291555514904537231.Spec : Prop :=
  ∀ n, P14291555514904537231.a n = A351944 (n + 1)

theorem P14291555514904537231.correct : P14291555514904537231.Spec := by
  intro n
  simp only [A351944, Nat.add_sub_cancel]

end A351944

/-! ## A351944.P3529955352789621398

`A181819(n+1)/A329601(n+1)`
-/

namespace A351944.P3529955352789621398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (A329601 (n + 1) : ℚ)

end

end A351944.P3529955352789621398

namespace A351944

/-- `A181819(n+1)/A329601(n+1)` -/
def P3529955352789621398.Spec : Prop :=
  ∀ n, P3529955352789621398.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P132549985916775299

`A295657(A181819(n+1)²)`
-/

namespace A351944.P132549985916775299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295657 (A181819 (n + 1) ^ 2).toNat

end

end A351944.P132549985916775299

namespace A351944

/-- `A295657(A181819(n+1)²)` -/
def P132549985916775299.Spec : Prop :=
  ∀ n, P132549985916775299.a n = A351944 (n + 1)

end A351944

/-! ## A351944.P17230827288099838568

`A295658(A181819(n+1)²)`
-/

namespace A351944.P17230827288099838568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295658 (A181819 (n + 1) ^ 2).toNat

end

end A351944.P17230827288099838568

namespace A351944

/-- `A295658(A181819(n+1)²)` -/
def P17230827288099838568.Spec : Prop :=
  ∀ n, P17230827288099838568.a n = A351944 (n + 1)

end A351944

/-! ## A351944.P14451088486257585525

`A181819(n+1)/A019565(A297404(n+1))`
-/

namespace A351944.P14451088486257585525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (A019565 (A297404 (n + 1)).toNat : ℚ)

end

end A351944.P14451088486257585525

namespace A351944

/-- `A181819(n+1)/A019565(A297404(n+1))` -/
def P14451088486257585525.Spec : Prop :=
  ∀ n, P14451088486257585525.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P6326728310981519496

`A181819(n+1)/A181819(A328400(n+1))`
-/

namespace A351944.P6326728310981519496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (A181819 (A328400 (n + 1)).toNat : ℚ)

end

end A351944.P6326728310981519496

namespace A351944

/-- `A181819(n+1)/A181819(A328400(n+1))` -/
def P6326728310981519496.Spec : Prop :=
  ∀ n, P6326728310981519496.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P10621756447552428120

`A181819(n+1)/A007947(A181819(n+1)²)`
-/

namespace A351944.P10621756447552428120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (A007947 (A181819 (n + 1) ^ 2).toNat : ℚ)

end

end A351944.P10621756447552428120

namespace A351944

/-- `A181819(n+1)/A007947(A181819(n+1)²)` -/
def P10621756447552428120.Spec : Prop :=
  ∀ n, P10621756447552428120.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P15825623817856533412

`A181819(n+1)/∏{p}[A181819(n+1), A006530(#)]`
-/

namespace A351944.P15825623817856533412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, A006530 p : ℤ) : ℚ)

end

end A351944.P15825623817856533412

namespace A351944

/-- `A181819(n+1)/∏{p}[A181819(n+1), A006530(#)]` -/
def P15825623817856533412.Spec : Prop :=
  ∀ n, P15825623817856533412.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P6736675962415018961

`A181819(n+1)/A007913(∏{p}[A181819(n+1), #])`
-/

namespace A351944.P6736675962415018961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (A007913 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p) : ℚ)

end

end A351944.P6736675962415018961

namespace A351944

/-- `A181819(n+1)/A007913(∏{p}[A181819(n+1), #])` -/
def P6736675962415018961.Spec : Prop :=
  ∀ n, P6736675962415018961.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P148440199223583889

`A181819(n+1)/A007947(∏{p}[A181819(n+1), #])`
-/

namespace A351944.P148440199223583889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (A007947 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p) : ℚ)

end

end A351944.P148440199223583889

namespace A351944

/-- `A181819(n+1)/A007947(∏{p}[A181819(n+1), #])` -/
def P148440199223583889.Spec : Prop :=
  ∀ n, P148440199223583889.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P6043816750404586775

`A181819(n+1)/∏{p}[A181819(n+1), A014963(#)]`
-/

namespace A351944.P6043816750404586775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, A014963 p : ℤ) : ℚ)

end

end A351944.P6043816750404586775

namespace A351944

/-- `A181819(n+1)/∏{p}[A181819(n+1), A014963(#)]` -/
def P6043816750404586775.Spec : Prop :=
  ∀ n, P6043816750404586775.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P2527982970211668378

`A181819(n+1)/∏{p}[A181819(n+1), A020639(#)]`
-/

namespace A351944.P2527982970211668378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, A020639 p : ℤ) : ℚ)

end

end A351944.P2527982970211668378

namespace A351944

/-- `A181819(n+1)/∏{p}[A181819(n+1), A020639(#)]` -/
def P2527982970211668378.Spec : Prop :=
  ∀ n, P2527982970211668378.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P12513134837221778349

`A181819(A071364(n+1))/∏{p}[A181819(n+1), #]`
-/

namespace A351944.P12513134837221778349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (A071364 (n + 1)).toNat : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℚ)

end

end A351944.P12513134837221778349

namespace A351944

/-- `A181819(A071364(n+1))/∏{p}[A181819(n+1), #]` -/
def P12513134837221778349.Spec : Prop :=
  ∀ n, P12513134837221778349.a n = (A351944 (n + 1) : ℚ)

end A351944

/-! ## A351944.P17572451238508513307

`A181819(n+1)/gcd(A086568(n+1), A181819(n+1))`
-/

namespace A351944.P17572451238508513307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (Int.gcd (A086568 (n + 1)) (A181819 (n + 1)) : ℚ)

end

end A351944.P17572451238508513307

namespace A351944

/-- `A181819(n+1)/gcd(A086568(n+1), A181819(n+1))` -/
def P17572451238508513307.Spec : Prop :=
  ∀ n, P17572451238508513307.a n = (A351944 (n + 1) : ℚ)

end A351944

/-!
# A351945: a(n) = A342001(A181819(n)).

The programs for A351945, the canonical program `A351945.P12059152478053479325` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351945 has offset 1).

The definition of A351945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351945.P12059152478053479325

`A342001(A181819(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A351945

/-- `A342001(A181819(n+1))` -/
def P12059152478053479325.Spec : Prop :=
  ∀ n, P12059152478053479325.a n = A351945 (n + 1)

theorem P12059152478053479325.correct : P12059152478053479325.Spec := by
  intro n
  simp only [A351945, Nat.add_sub_cancel]

end A351945

/-! ## A351945.P5922417229062994348

`A351942(n+1)/A351944(n+1)`
-/

namespace A351945.P5922417229062994348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A351942 (n + 1) : ℚ) / (A351944 (n + 1) : ℚ)

end

end A351945.P5922417229062994348

namespace A351945

/-- `A351942(n+1)/A351944(n+1)` -/
def P5922417229062994348.Spec : Prop :=
  ∀ n, P5922417229062994348.a n = (A351945 (n + 1) : ℚ)

end A351945

/-! ## A351945.P7574253934608331808

`A348498(A181819(n+1)²)`
-/

namespace A351945.P7574253934608331808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348498 (A181819 (n + 1) ^ 2).toNat

end

end A351945.P7574253934608331808

namespace A351945

/-- `A348498(A181819(n+1)²)` -/
def P7574253934608331808.Spec : Prop :=
  ∀ n, P7574253934608331808.a n = A351945 (n + 1)

end A351945

/-! ## A351945.P8438845617240336746

`A003415(A181819(n+1))/A351944(n+1)`
-/

namespace A351945.P8438845617240336746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003415 (A181819 (n + 1)).toNat : ℚ) / (A351944 (n + 1) : ℚ)

end

end A351945.P8438845617240336746

namespace A351945

/-- `A003415(A181819(n+1))/A351944(n+1)` -/
def P8438845617240336746.Spec : Prop :=
  ∀ n, P8438845617240336746.a n = (A351945 (n + 1) : ℚ)

end A351945

/-! ## A351945.P4574357828896608813

`A351942(n+1)/A003557(A181819(n+1))`
-/

namespace A351945.P4574357828896608813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A351942 (n + 1) : ℚ) / (A003557 (A181819 (n + 1)).toNat : ℚ)

end

end A351945.P4574357828896608813

namespace A351945

/-- `A351942(n+1)/A003557(A181819(n+1))` -/
def P4574357828896608813.Spec : Prop :=
  ∀ n, P4574357828896608813.a n = (A351945 (n + 1) : ℚ)

end A351945

/-! ## A351945.P2005734289622995562

`A329601(n+1)/A181819(n+1)*A351942(n+1)`
-/

namespace A351945.P2005734289622995562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329601 (n + 1) : ℚ) / (A181819 (n + 1) : ℚ) * (A351942 (n + 1) : ℚ)

end

end A351945.P2005734289622995562

namespace A351945

/-- `A329601(n+1)/A181819(n+1)*A351942(n+1)` -/
def P2005734289622995562.Spec : Prop :=
  ∀ n, P2005734289622995562.a n = (A351945 (n + 1) : ℚ)

end A351945

/-!
# A351946: a(n) = A051903(A181819(n)).

The programs for A351946, the canonical program `A351946.P12489339685632914551` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351946 has offset 1).

The definition of A351946 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A351946.P12489339685632914551

`A051903(A181819(1+n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A351946

/-- `A051903(A181819(1+n))` -/
def P12489339685632914551.Spec : Prop :=
  ∀ n, P12489339685632914551.a n = A351946 (n + 1)

theorem P12489339685632914551.correct : P12489339685632914551.Spec := by
  intro n
  simp only [A351946, Nat.add_sub_cancel]

end A351946

/-! ## A351946.P6951684471147921685

`A286469(A238745(n+1))`
-/

namespace A351946.P6951684471147921685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286469 (A238745 (n + 1)).toNat

end

end A351946.P6951684471147921685

namespace A351946

/-- `A286469(A238745(n+1))` -/
def P6951684471147921685.Spec : Prop :=
  ∀ n, P6951684471147921685.a n = A351946 (n + 1)

end A351946

/-! ## A351946.P92277529145025039

`val(A046523(A181819(n+1)), 2)`
-/

namespace A351946.P92277529145025039
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A046523 (A181819 (n + 1)).toNat).toNat 2

end

end A351946.P92277529145025039

namespace A351946

/-- `val(A046523(A181819(n+1)), 2)` -/
def P92277529145025039.Spec : Prop :=
  ∀ n, (P92277529145025039.a n : ℤ) = A351946 (n + 1)

end A351946

/-! ## A351946.P11572103822054193481

`val(A046523(∏{e}[n+1, A127052(#)]), 2)`
-/

namespace A351946.P11572103822054193481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A046523 (∏ p ∈ Nat.primeFactors (f1 n), A127052 (Nat.factorization (f1 n) p)).toNat).toNat 2

end

end A351946.P11572103822054193481

namespace A351946

/-- `val(A046523(∏{e}[n+1, A127052(#)]), 2)` -/
def P11572103822054193481.Spec : Prop :=
  ∀ n, (P11572103822054193481.a n : ℤ) = A351946 (n + 1)

end A351946

/-! ## A351946.P3729608607056085165

`∑{e}[A238745(∏{e}[n+1, A005180(#+1)]), #]`
-/

namespace A351946.P3729608607056085165
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238745 (∏ p ∈ Nat.primeFactors (f2 n), A005180 (Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A351946.P3729608607056085165

namespace A351946

/-- `∑{e}[A238745(∏{e}[n+1, A005180(#+1)]), #]` -/
def P3729608607056085165.Spec : Prop :=
  ∀ n, (P3729608607056085165.a n : ℤ) = A351946 (n + 1)

end A351946

/-! ## A351946.P11401651914871681526

`A061395(A181819(A181819(n+1))²)`
-/

namespace A351946.P11401651914871681526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A181819 (A181819 (n + 1)).toNat ^ 2).toNat

end

end A351946.P11401651914871681526

namespace A351946

/-- `A061395(A181819(A181819(n+1))²)` -/
def P11401651914871681526.Spec : Prop :=
  ∀ n, P11401651914871681526.a n = A351946 (n + 1)

end A351946

/-! ## A351946.P5769737830598782083

`A324912(A181819(n+1))-A000007(n)`
-/

namespace A351946.P5769737830598782083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324912 (A181819 (n + 1)).toNat - A000007 n

end

end A351946.P5769737830598782083

namespace A351946

/-- `A324912(A181819(n+1))-A000007(n)` -/
def P5769737830598782083.Spec : Prop :=
  ∀ n, P5769737830598782083.a n = A351946 (n + 1)

end A351946

/-! ## A351946.P15245414692683756059

`A324912(A181819(n+1))%A026351(n)`
-/

namespace A351946.P15245414692683756059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324912 (A181819 (n + 1)).toNat) (A026351 n)

end

end A351946.P15245414692683756059

namespace A351946

/-- `A324912(A181819(n+1))%A026351(n)` -/
def P15245414692683756059.Spec : Prop :=
  ∀ n, P15245414692683756059.a n = A351946 (n + 1)

end A351946

/-! ## A351946.P3229827234815496999

`A001221(n+1)-A001221(A309004(n+1))`
-/

namespace A351946.P3229827234815496999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A001221 (A309004 (n + 1)).toNat

end

end A351946.P3229827234815496999

namespace A351946

/-- `A001221(n+1)-A001221(A309004(n+1))` -/
def P3229827234815496999.Spec : Prop :=
  ∀ n, P3229827234815496999.a n = A351946 (n + 1)

end A351946

/-! ## A351946.P4824810775965626851

`∑{e}[A238745(A329601(n+1)*A351944(n+1)), #]`
-/

namespace A351946.P4824810775965626851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238745 (A329601 (n + 1) * A351944 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A351946.P4824810775965626851

namespace A351946

/-- `∑{e}[A238745(A329601(n+1)*A351944(n+1)), #]` -/
def P4824810775965626851.Spec : Prop :=
  ∀ n, (P4824810775965626851.a n : ℤ) = A351946 (n + 1)

end A351946

/-! ## A351946.P2234769066321050235

`A072411(A181819(n+1))%record[A000010(n+1)]`
-/

namespace A351946.P2234769066321050235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072411 (A181819 (n + 1)).toNat) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A351946.P2234769066321050235

namespace A351946

/-- `A072411(A181819(n+1))%record[A000010(n+1)]` -/
def P2234769066321050235.Spec : Prop :=
  ∀ n, P2234769066321050235.a n = A351946 (n + 1)

end A351946

/-!
# A351947: Numbers k for which A327500(k) <> A351946(k).

The programs for A351947, there is no canonical definition to state claims against.
-/

/-! ## A351947.P16148015846524506332

`∩[A267892(n+1), A308222(n+1)]`
-/

namespace A351947.P16148015846524506332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267892 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A351947.P16148015846524506332

/-! ## A351947.P8906412915177931548

`∩[A308222(n+1), A378430(n+1)]`
-/

namespace A351947.P8906412915177931548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378430 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A351947.P8906412915177931548

/-! ## A351947.P6298083742484477470

`∩[A308222(n+1), A400773(n+1)]`
-/

namespace A351947.P6298083742484477470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400773 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A351947.P6298083742484477470

/-!
# A351949: Lexicographically earliest infinite sequence such that a(i) = a(j) => A246277(A329044(i)) = A246277(A329044(j)) and A003557(i) = A003557(j), for all i, j >= 1.

The programs for A351949, there is no canonical definition to state claims against.
-/

/-! ## A351949.P4195068392667863472

`A300246(n+1)%p?[A305902(A163511(n))]`
-/

namespace A351949.P4195068392667863472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (A163511 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A300246 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A351949.P4195068392667863472

/-! ## A351949.P1057135554983115490

`A329620(n+1)%A215246(A347538(n+3))`
-/

namespace A351949.P1057135554983115490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A329620 (n + 1)) (A215246 (A347538 (n + 3)).toNat)

end

end A351949.P1057135554983115490

/-! ## A351949.P8067960845657881829

`A300226(n+1)%A000010(A358708(2*(n+2)))`
-/

namespace A351949.P8067960845657881829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A300226 (n + 1)) (A000010 (A358708 (2 * (n + 2))).toNat)

end

end A351949.P8067960845657881829

/-!
# A351950: Arithmetic derivative of the factorial base exp-function: a(n) = A003415(A276076(n)).

The programs for A351950, the canonical program `A351950.P14265277843346123773` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351950 has offset 0).

The definition of A351950 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276076, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A351950.P256833428908241432

`A327860(A351576(n))`
-/

namespace A351950.P256833428908241432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 (A351576 n).toNat

end

end A351950.P256833428908241432

namespace A351950

/-- `A327860(A351576(n))` -/
def P256833428908241432.Spec : Prop :=
  ∀ n, P256833428908241432.a n = A351950 n

end A351950

/-! ## A351950.P14265277843346123773

`A003415(A276076(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A351950

/-- `A003415(A276076(n))` -/
def P14265277843346123773.Spec : Prop :=
  ∀ n, P14265277843346123773.a n = A351950 n

theorem P14265277843346123773.correct : P14265277843346123773.Spec := by
  intro n
  simp only [A351950]

end A351950

/-! ## A351950.P9007097817988154300

`A351577(n)*A351952(n)`
-/

namespace A351950.P9007097817988154300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351577 n * A351952 n

end

end A351950.P9007097817988154300

namespace A351950

/-- `A351577(n)*A351952(n)` -/
def P9007097817988154300.Spec : Prop :=
  ∀ n, P9007097817988154300.a n = A351950 n

end A351950

/-! ## A351950.P11272031461369767225

`A276076(A276009(n))*A351952(n)`
-/

namespace A351950.P11272031461369767225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276076 (A276009 n).toNat * A351952 n

end

end A351950.P11272031461369767225

namespace A351950

/-- `A276076(A276009(n))*A351952(n)` -/
def P11272031461369767225.Spec : Prop :=
  ∀ n, P11272031461369767225.a n = A351950 n

end A351950

/-! ## A351950.P326508526695863696

`A351577(n)*A351953(A225901(n))`
-/

namespace A351950.P326508526695863696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351577 n * A351953 (A225901 n).toNat

end

end A351950.P326508526695863696

namespace A351950

/-- `A351577(n)*A351953(A225901(n))` -/
def P326508526695863696.Spec : Prop :=
  ∀ n, P326508526695863696.a n = A351950 n

end A351950

/-! ## A351950.P10633399446995029033

`A342002(A351576(n))*A351577(n)`
-/

namespace A351950.P10633399446995029033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342002 (A351576 n).toNat * A351577 n

end

end A351950.P10633399446995029033

namespace A351950

/-- `A342002(A351576(n))*A351577(n)` -/
def P10633399446995029033.Spec : Prop :=
  ∀ n, P10633399446995029033.a n = A351950 n

end A351950

/-! ## A351950.P6328335166884773147

`A328572(A351576(n))*A351952(n)`
-/

namespace A351950.P6328335166884773147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 (A351576 n).toNat * A351952 n

end

end A351950.P6328335166884773147

namespace A351950

/-- `A328572(A351576(n))*A351952(n)` -/
def P6328335166884773147.Spec : Prop :=
  ∀ n, P6328335166884773147.a n = A351950 n

end A351950

/-! ## A351950.P1430176980533755494

`A344026(A277012(n))`
-/

namespace A351950.P1430176980533755494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344026 (A277012 n).toNat

end

end A351950.P1430176980533755494

namespace A351950

/-- `A344026(A277012(n))` -/
def P1430176980533755494.Spec : Prop :=
  ∀ n, P1430176980533755494.a n = A351950 n

end A351950

/-! ## A351950.P2171190641275180745

`A083345(A276076(n))*A351577(n)`
-/

namespace A351950.P2171190641275180745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083345 (A276076 n).toNat * A351577 n

end

end A351950.P2171190641275180745

namespace A351950

/-- `A083345(A276076(n))*A351577(n)` -/
def P2171190641275180745.Spec : Prop :=
  ∀ n, P2171190641275180745.a n = A351950 n

end A351950

/-!
# A351951: a(n) = A069359(A276076(n)).

The programs for A351951, the canonical program `A351951.P4205231245911444634` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351951 has offset 0).

The definition of A351951 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276076, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A351951.P13794267060901062385

`A329029(A351576(n))`
-/

namespace A351951.P13794267060901062385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329029 (A351576 n).toNat

end

end A351951.P13794267060901062385

namespace A351951

/-- `A329029(A351576(n))` -/
def P13794267060901062385.Spec : Prop :=
  ∀ n, P13794267060901062385.a n = A351951 n

end A351951

/-! ## A351951.P4205231245911444634

`A069359(A276076(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A351951

/-- `A069359(A276076(n))` -/
def P4205231245911444634.Spec : Prop :=
  ∀ n, P4205231245911444634.a n = A351951 n

theorem P4205231245911444634.correct : P4205231245911444634.Spec := by
  intro n
  simp only [A351951]

end A351951

/-! ## A351951.P7525188454621605036

`A328572(A351576(n))*A342001(A275733(n))`
-/

namespace A351951.P7525188454621605036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 (A351576 n).toNat * A342001 (A275733 n).toNat

end

end A351951.P7525188454621605036

namespace A351951

/-- `A328572(A351576(n))*A342001(A275733(n))` -/
def P7525188454621605036.Spec : Prop :=
  ∀ n, P7525188454621605036.a n = A351951 n

end A351951

/-! ## A351951.P8559070059934026443

`A342001(A276076(n)/A351577(n))*A351577(n)`
-/

namespace A351951.P8559070059934026443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (SequenceMachineLib.roundAway ((A276076 n : ℚ) / (A351577 n : ℚ))).toNat * A351577 n

end

end A351951.P8559070059934026443

namespace A351951

/-- `A342001(A276076(n)/A351577(n))*A351577(n)` -/
def P8559070059934026443.Spec : Prop :=
  ∀ n, P8559070059934026443.a n = A351951 n

end A351951

/-! ## A351951.P12695359772738929925

`A003415(A275733(n))*A351577(n)`
-/

namespace A351951.P12695359772738929925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A275733 n).toNat * A351577 n

end

end A351951.P12695359772738929925

namespace A351951

/-- `A003415(A275733(n))*A351577(n)` -/
def P12695359772738929925.Spec : Prop :=
  ∀ n, P12695359772738929925.a n = A351951 n

end A351951

/-! ## A351951.P9914106618050120880

`A003415(A276076(n)/A351577(n))*A351577(n)`
-/

namespace A351951.P9914106618050120880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (SequenceMachineLib.roundAway ((A276076 n : ℚ) / (A351577 n : ℚ))).toNat * A351577 n

end

end A351951.P9914106618050120880

namespace A351951

/-- `A003415(A276076(n)/A351577(n))*A351577(n)` -/
def P9914106618050120880.Spec : Prop :=
  ∀ n, P9914106618050120880.a n = A351951 n

end A351951

/-! ## A351951.P546347362809056438

`A344028(A277012(n))`
-/

namespace A351951.P546347362809056438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344028 (A277012 n).toNat

end

end A351951.P546347362809056438

namespace A351951

/-- `A344028(A277012(n))` -/
def P546347362809056438.Spec : Prop :=
  ∀ n, P546347362809056438.a n = A351951 n

end A351951

/-!
# A351952: a(n) = A351950(n) / A351577(n).

The programs for A351952, the canonical program `A351952.P17390184491718313601` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351952 has offset 0).

The definition of A351952 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276076, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A351952.P4811904574910462686

`A351950(n)/A351577(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A351952.P4811904574910462686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A351950 n : ℚ) / (A351577 n : ℚ)

end

end A351952.P4811904574910462686

namespace A351952

/-- `A351950(n)/A351577(n)` -/
def P4811904574910462686.Spec : Prop :=
  ∀ n, P4811904574910462686.a n = (A351952 n : ℚ)

end A351952

/-! ## A351952.P9684697759621456405

`A351953(A225901(n))`
-/

namespace A351952.P9684697759621456405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351953 (A225901 n).toNat

end

end A351952.P9684697759621456405

namespace A351952

/-- `A351953(A225901(n))` -/
def P9684697759621456405.Spec : Prop :=
  ∀ n, P9684697759621456405.a n = A351952 n

end A351952

/-! ## A351952.P17949026745006044

`A342002(A351576(n))`
-/

namespace A351952.P17949026745006044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342002 (A351576 n).toNat

end

end A351952.P17949026745006044

namespace A351952

/-- `A342002(A351576(n))` -/
def P17949026745006044.Spec : Prop :=
  ∀ n, P17949026745006044.a n = A351952 n

end A351952

/-! ## A351952.P17390184491718313601

`A083345(A276076(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A351952

/-- `A083345(A276076(n))` -/
def P17390184491718313601.Spec : Prop :=
  ∀ n, P17390184491718313601.a n = A351952 n

theorem P17390184491718313601.correct : P17390184491718313601.Spec := by
  intro n
  simp only [A351952]

end A351952

/-! ## A351952.P2026627496512190177

`A342001(A276076(n))`
-/

namespace A351952.P2026627496512190177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (A276076 n).toNat

end

end A351952.P2026627496512190177

namespace A351952

/-- `A342001(A276076(n))` -/
def P2026627496512190177.Spec : Prop :=
  ∀ n, P2026627496512190177.a n = A351952 n

end A351952

/-! ## A351952.P12364976112124122244

`A351950(n)/A276076(A276009(n))`
-/

namespace A351952.P12364976112124122244
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A351950 n : ℚ) / (A276076 (A276009 n).toNat : ℚ)

end

end A351952.P12364976112124122244

namespace A351952

/-- `A351950(n)/A276076(A276009(n))` -/
def P12364976112124122244.Spec : Prop :=
  ∀ n, P12364976112124122244.a n = (A351952 n : ℚ)

end A351952

/-! ## A351952.P9551885327359304127

`A351950(n)/gcd(A276076(n), A351950(n))`
-/

namespace A351952.P9551885327359304127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A351950 n : ℚ) / (Int.gcd (A276076 n) (A351950 n) : ℚ)

end

end A351952.P9551885327359304127

namespace A351952

/-- `A351950(n)/gcd(A276076(n), A351950(n))` -/
def P9551885327359304127.Spec : Prop :=
  ∀ n, P9551885327359304127.a n = (A351952 n : ℚ)

end A351952

/-! ## A351952.P13924794485038717150

`A327860(A351576(n))/A351577(n)`
-/

namespace A351952.P13924794485038717150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327860 (A351576 n).toNat : ℚ) / (A351577 n : ℚ)

end

end A351952.P13924794485038717150

namespace A351952

/-- `A327860(A351576(n))/A351577(n)` -/
def P13924794485038717150.Spec : Prop :=
  ∀ n, P13924794485038717150.a n = (A351952 n : ℚ)

end A351952

/-! ## A351952.P15574106667630414593

`A351950(n)/A328572(A351576(n))`
-/

namespace A351952.P15574106667630414593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A351950 n : ℚ) / (A328572 (A351576 n).toNat : ℚ)

end

end A351952.P15574106667630414593

namespace A351952

/-- `A351950(n)/A328572(A351576(n))` -/
def P15574106667630414593.Spec : Prop :=
  ∀ n, P15574106667630414593.a n = (A351952 n : ℚ)

end A351952

/-! ## A351952.P8479126420231917981

`A366801(A277012(n))`
-/

namespace A351952.P8479126420231917981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366801 (A277012 n).toNat

end

end A351952.P8479126420231917981

namespace A351952

/-- `A366801(A277012(n))` -/
def P8479126420231917981.Spec : Prop :=
  ∀ n, P8479126420231917981.a n = A351952 n

end A351952

/-!
# A351953: a(n) = A351952(A225901(n)).

The programs for A351953, the canonical program `A351953.P5966261690025347992` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351953 has offset 0).

The definition of A351953 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A225901, A351952, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A351953.P5966261690025347992

`A351952(A225901(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A351953

/-- `A351952(A225901(n))` -/
def P5966261690025347992.Spec : Prop :=
  ∀ n, P5966261690025347992.a n = A351953 n

theorem P5966261690025347992.correct : P5966261690025347992.Spec := by
  intro n
  simp only [A351953]

end A351953

/-! ## A351953.P12422139757249628977

`A342001(A276076(A225901(n)))`
-/

namespace A351953.P12422139757249628977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (A276076 (A225901 n).toNat).toNat

end

end A351953.P12422139757249628977

namespace A351953

/-- `A342001(A276076(A225901(n)))` -/
def P12422139757249628977.Spec : Prop :=
  ∀ n, P12422139757249628977.a n = A351953 n

end A351953

/-! ## A351953.P8880540130722578956

`A342002(A225901(n)%A090165(n+4))`
-/

namespace A351953.P8880540130722578956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342002 (Int.tmod (A225901 n) (A090165 (n + 4))).toNat

end

end A351953.P8880540130722578956

namespace A351953

/-- `A342002(A225901(n)%A090165(n+4))` -/
def P8880540130722578956.Spec : Prop :=
  ∀ n, P8880540130722578956.a n = A351953 n

end A351953

/-! ## A351953.P111174390110660994

`A083345(A276076(A225901(A351576(n))))`
-/

namespace A351953.P111174390110660994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083345 (A276076 (A225901 (A351576 n).toNat).toNat).toNat

end

end A351953.P111174390110660994

namespace A351953

/-- `A083345(A276076(A225901(A351576(n))))` -/
def P111174390110660994.Spec : Prop :=
  ∀ n, P111174390110660994.a n = A351953 n

end A351953

/-!
# A351954: Arithmetic derivative without its inherited divisor applied to the prime shadow of the factorial base exp-function: a(n) = A342001(A181819(A276076(n))).

The programs for A351954, the canonical program `A351954.P8229627452442876681` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351954 has offset 0).

The definition of A351954 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276076, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A351954.P17410967727449115392

`A342001(A275735(n))`
-/

namespace A351954.P17410967727449115392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (A275735 n).toNat

end

end A351954.P17410967727449115392

namespace A351954

/-- `A342001(A275735(n))` -/
def P17410967727449115392.Spec : Prop :=
  ∀ n, P17410967727449115392.a n = A351954 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17410967727449115392.correct : P17410967727449115392.Spec := by
  sequence_tactic Tactics.offset_window_closers [A351954] [A351954.P17410967727449115392.a, A351954.P8229627452442876681.a] []

end A351954

/-! ## A351954.P789049460864302691

`A353577(A351576(n))`
-/

namespace A351954.P789049460864302691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353577 (A351576 n).toNat

end

end A351954.P789049460864302691

namespace A351954

/-- `A353577(A351576(n))` -/
def P789049460864302691.Spec : Prop :=
  ∀ n, P789049460864302691.a n = A351954 n

end A351954

/-! ## A351954.P17557204900227097650

`A351945(A276076(n))`
-/

namespace A351954.P17557204900227097650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351945 (A276076 n).toNat

end

end A351954.P17557204900227097650

namespace A351954

/-- `A351945(A276076(n))` -/
def P17557204900227097650.Spec : Prop :=
  ∀ n, P17557204900227097650.a n = A351954 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17557204900227097650.correct : P17557204900227097650.Spec := by
  sequence_tactic Tactics.offset_window_closers [A351954] [A351954.P17557204900227097650.a, A351954.P8229627452442876681.a] []

end A351954

/-! ## A351954.P8229627452442876681

`A342001(A181819(A276076(n)))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A351954

/-- `A342001(A181819(A276076(n)))` -/
def P8229627452442876681.Spec : Prop :=
  ∀ n, P8229627452442876681.a n = A351954 n

theorem P8229627452442876681.correct : P8229627452442876681.Spec := by
  intro n
  simp only [A351954]

end A351954

/-! ## A351954.P5791052187631751714

`∑{d}[A275735(n), A346485(#)]`
-/

namespace A351954.P5791052187631751714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275735 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A346485 d

end

end A351954.P5791052187631751714

namespace A351954

/-- `∑{d}[A275735(n), A346485(#)]` -/
def P5791052187631751714.Spec : Prop :=
  ∀ n, P5791052187631751714.a n = A351954 n

end A351954

/-! ## A351954.P14250179101963154091

`A348498(A275735(n)²)`
-/

namespace A351954.P14250179101963154091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348498 (A275735 n ^ 2).toNat

end

end A351954.P14250179101963154091

namespace A351954

/-- `A348498(A275735(n)²)` -/
def P14250179101963154091.Spec : Prop :=
  ∀ n, P14250179101963154091.a n = A351954 n

end A351954

/-!
# A351955: Lexicographically earliest infinite sequence such that a(i) = a(j) => A328571(A108951(i)) = A328571(A108951(j)) for all i, j >= 1.

The programs for A351955, there is no canonical definition to state claims against.
-/

/-! ## A351955.P4154448987239795893

`A349526(record[abs(A053222(n+1))])`
-/

namespace A351955.P4154448987239795893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A053222 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349526 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A351955.P4154448987239795893

/-!
# A351956: a(n) = 1 if either n = 1 or the primorial inflation of n is equal to k * p#, where p# is the primorial (A034386) of some prime p, and 1 <= k < p, otherwise 0.

The programs for A351956, the canonical program `A351956.P6589697871042675156` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351956 has offset 1).

The definition of A351956 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A351956.P13156662749942800783

`Δ[fp[A351958(n+1)]]`
-/

namespace A351956.P13156662749942800783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351958 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A351956.P13156662749942800783

namespace A351956

/-- `Δ[fp[A351958(n+1)]]` -/
def P13156662749942800783.Spec : Prop :=
  ∀ n, P13156662749942800783.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P11564911364657025226

`floor(1/A329040(1+n))`
-/

namespace A351956.P11564911364657025226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A329040 (1 + n) : ℚ)⌋

end

end A351956.P11564911364657025226

namespace A351956

/-- `floor(1/A329040(1+n))` -/
def P11564911364657025226.Spec : Prop :=
  ∀ n, P11564911364657025226.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P8415064745398892989

`char[eq[0, A329343(n+1)]]`
-/

namespace A351956.P8415064745398892989
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329343 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A351956.P8415064745398892989

namespace A351956

/-- `char[eq[0, A329343(n+1)]]` -/
def P8415064745398892989.Spec : Prop :=
  ∀ n, (P8415064745398892989.a n : ℤ) = A351956 (n + 1)

end A351956

/-! ## A351956.P1405858818190876023

`char[eq[1, A329040(n+1)]]`
-/

namespace A351956.P1405858818190876023
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329040 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A351956.P1405858818190876023

namespace A351956

/-- `char[eq[1, A329040(n+1)]]` -/
def P1405858818190876023.Spec : Prop :=
  ∀ n, (P1405858818190876023.a n : ℤ) = A351956 (n + 1)

end A351956

/-! ## A351956.P12613334946666258035

`char[lt[A331293(1+n), 1]]`
-/

namespace A351956.P12613334946666258035
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331293 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A351956.P12613334946666258035

namespace A351956

/-- `char[lt[A331293(1+n), 1]]` -/
def P12613334946666258035.Spec : Prop :=
  ∀ n, (P12613334946666258035.a n : ℤ) = A351956 (n + 1)

end A351956

/-! ## A351956.P3891925218833575199

`A000007(A329343(1+n))`
-/

namespace A351956.P3891925218833575199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A329343 (1 + n)).toNat

end

end A351956.P3891925218833575199

namespace A351956

/-- `A000007(A329343(1+n))` -/
def P3891925218833575199.Spec : Prop :=
  ∀ n, P3891925218833575199.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P3320888477014200212

`A067158(A329343(n+1))`
-/

namespace A351956.P3320888477014200212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067158 ((A329343 (n + 1)).toNat + 11)

end

end A351956.P3320888477014200212

namespace A351956

/-- `A067158(A329343(n+1))` -/
def P3320888477014200212.Spec : Prop :=
  ∀ n, P3320888477014200212.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P2828508067623081559

`A008683(A329040(n+1)²)`
-/

namespace A351956.P2828508067623081559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A329040 (n + 1) ^ 2).toNat

end

end A351956.P2828508067623081559

namespace A351956

/-- `A008683(A329040(n+1)²)` -/
def P2828508067623081559.Spec : Prop :=
  ∀ n, P2828508067623081559.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P3569148312134501632

`A109247(A329343(n+1)²)`
-/

namespace A351956.P3569148312134501632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109247 (A329343 (n + 1) ^ 2).toNat

end

end A351956.P3569148312134501632

namespace A351956

/-- `A109247(A329343(n+1)²)` -/
def P3569148312134501632.Spec : Prop :=
  ∀ n, P3569148312134501632.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P5212272253359064682

`A323239(A329040(n+1)²)`
-/

namespace A351956.P5212272253359064682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323239 (A329040 (n + 1) ^ 2).toNat

end

end A351956.P5212272253359064682

namespace A351956

/-- `A323239(A329040(n+1)²)` -/
def P5212272253359064682.Spec : Prop :=
  ∀ n, P5212272253359064682.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P6703365629631160458

`A088156(A329040(n+1)-1)`
-/

namespace A351956.P6703365629631160458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088156 (A329040 (n + 1) - 1).toNat

end

end A351956.P6703365629631160458

namespace A351956

/-- `A088156(A329040(n+1)-1)` -/
def P6703365629631160458.Spec : Prop :=
  ∀ n, P6703365629631160458.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P15545887187195162471

`A154272(A329343(n+1)+3)`
-/

namespace A351956.P15545887187195162471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (A329343 (n + 1) + 3).toNat

end

end A351956.P15545887187195162471

namespace A351956

/-- `A154272(A329343(n+1)+3)` -/
def P15545887187195162471.Spec : Prop :=
  ∀ n, P15545887187195162471.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P3418491529267359073

`A010051(2*A329040(n+1))`
-/

namespace A351956.P3418491529267359073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * A329040 (n + 1)).toNat

end

end A351956.P3418491529267359073

namespace A351956

/-- `A010051(2*A329040(n+1))` -/
def P3418491529267359073.Spec : Prop :=
  ∀ n, P3418491529267359073.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P4069617457006140564

`A079261(3*A329040(n+1))`
-/

namespace A351956.P4069617457006140564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079261 (3 * A329040 (n + 1)).toNat

end

end A351956.P4069617457006140564

namespace A351956

/-- `A079261(3*A329040(n+1))` -/
def P4069617457006140564.Spec : Prop :=
  ∀ n, P4069617457006140564.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P6470308091283928649

`A193238(C(2, A329040(n+1)))`
-/

namespace A351956.P6470308091283928649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 (Nat.choose 2 (A329040 (n + 1)).toNat)

end

end A351956.P6470308091283928649

namespace A351956

/-- `A193238(C(2, A329040(n+1)))` -/
def P6470308091283928649.Spec : Prop :=
  ∀ n, P6470308091283928649.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P10208873993052423998

`A007814(A000040(A329040(n+1)²))`
-/

namespace A351956.P10208873993052423998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A000040 (A329040 (n + 1) ^ 2).toNat).toNat

end

end A351956.P10208873993052423998

namespace A351956

/-- `A007814(A000040(A329040(n+1)²))` -/
def P10208873993052423998.Spec : Prop :=
  ∀ n, P10208873993052423998.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P3243238614964075305

`A171182(A144711(A329040(n+1)²))`
-/

namespace A351956.P3243238614964075305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171182 (A144711 (A329040 (n + 1) ^ 2).toNat).toNat

end

end A351956.P3243238614964075305

namespace A351956

/-- `A171182(A144711(A329040(n+1)²))` -/
def P3243238614964075305.Spec : Prop :=
  ∀ n, P3243238614964075305.a n = A351956 (n + 1)

end A351956

/-! ## A351956.P6589697871042675156

`val(A346091(A006530(n+1)), A346091(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A351956

/-- `val(A346091(A006530(n+1)), A346091(n+1))` -/
def P6589697871042675156.Spec : Prop :=
  ∀ n, (P6589697871042675156.a n : ℤ) = A351956 (n + 1)

theorem P6589697871042675156.correct : P6589697871042675156.Spec := by
  intro n
  simp only [A351956, Nat.add_sub_cancel]

end A351956

/-! ## A351956.P9011314846825736175

`A351957(A346091(n+1))`
-/

namespace A351956.P9011314846825736175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351957 (A346091 (n + 1)).toNat

end

end A351956.P9011314846825736175

namespace A351956

/-- `A351957(A346091(n+1))` -/
def P9011314846825736175.Spec : Prop :=
  ∀ n, P9011314846825736175.a n = A351956 (n + 1)

end A351956

/-!
# A351957: a(n) = 1 if the primorial inflation of k is a sum of distinct primorial numbers, otherwise 0.

The programs for A351957, the canonical program `A351957.P16426354530462027839` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351957 has offset 1).

The definition of A351957 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A351957.P3425391681678731304

`round(acot(A329344(n+1)))`
-/

namespace A351957.P3425391681678731304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A329344 (n + 1) : ℝ))

end

end A351957.P3425391681678731304

namespace A351957

/-- `round(acot(A329344(n+1)))` -/
def P3425391681678731304.Spec : Prop :=
  ∀ n, P3425391681678731304.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P2136354902280620944

`Δ[fp[A344591(n+1)]]`
-/

namespace A351957.P2136354902280620944
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344591 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A351957.P2136354902280620944

namespace A351957

/-- `Δ[fp[A344591(n+1)]]` -/
def P2136354902280620944.Spec : Prop :=
  ∀ n, P2136354902280620944.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P3945717035801828460

`floor(1/A344593(1+n))`
-/

namespace A351957.P3945717035801828460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A344593 (1 + n) : ℚ)⌋

end

end A351957.P3945717035801828460

namespace A351957

/-- `floor(1/A344593(1+n))` -/
def P3945717035801828460.Spec : Prop :=
  ∀ n, P3945717035801828460.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P1152471676053590972

`char[A344591(1+n)-1]`
-/

namespace A351957.P1152471676053590972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344591 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A351957.P1152471676053590972

namespace A351957

/-- `char[A344591(1+n)-1]` -/
def P1152471676053590972.Spec : Prop :=
  ∀ n, (P1152471676053590972.a n : ℤ) = A351957 (n + 1)

end A351957

/-! ## A351957.P14682947647374832286

`char[eq[1, A344593(n+1)]]`
-/

namespace A351957.P14682947647374832286
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344593 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A351957.P14682947647374832286

namespace A351957

/-- `char[eq[1, A344593(n+1)]]` -/
def P14682947647374832286.Spec : Prop :=
  ∀ n, (P14682947647374832286.a n : ℤ) = A351957 (n + 1)

end A351957

/-! ## A351957.P7829737878353042098

`A019590(A329344(n+1)+1)`
-/

namespace A351957.P7829737878353042098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (A329344 (n + 1) + 1).toNat

end

end A351957.P7829737878353042098

namespace A351957

/-- `A019590(A329344(n+1)+1)` -/
def P7829737878353042098.Spec : Prop :=
  ∀ n, P7829737878353042098.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P16728354597676254104

`A000007(A329344(n+1)-1)`
-/

namespace A351957.P16728354597676254104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A329344 (n + 1) - 1).toNat

end

end A351957.P16728354597676254104

namespace A351957

/-- `A000007(A329344(n+1)-1)` -/
def P16728354597676254104.Spec : Prop :=
  ∀ n, P16728354597676254104.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P15471779690517216667

`A091225(2*A344593(n+1))`
-/

namespace A351957.P15471779690517216667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 (2 * A344593 (n + 1)).toNat

end

end A351957.P15471779690517216667

namespace A351957

/-- `A091225(2*A344593(n+1))` -/
def P15471779690517216667.Spec : Prop :=
  ∀ n, P15471779690517216667.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P3666379110577446655

`A000073(C(2, A329344(n+1)))`
-/

namespace A351957.P3666379110577446655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (Nat.choose 2 (A329344 (n + 1)).toNat)

end

end A351957.P3666379110577446655

namespace A351957

/-- `A000073(C(2, A329344(n+1)))` -/
def P3666379110577446655.Spec : Prop :=
  ∀ n, P3666379110577446655.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P1142436309644161925

`A032741(C(2, A329344(n+1)))`
-/

namespace A351957.P1142436309644161925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (Nat.choose 2 (A329344 (n + 1)).toNat)

end

end A351957.P1142436309644161925

namespace A351957

/-- `A032741(C(2, A329344(n+1)))` -/
def P1142436309644161925.Spec : Prop :=
  ∀ n, P1142436309644161925.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P4644624907500569236

`A236266(C(2, A329344(n+1)))`
-/

namespace A351957.P4644624907500569236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236266 (Nat.choose 2 (A329344 (n + 1)).toNat)

end

end A351957.P4644624907500569236

namespace A351957

/-- `A236266(C(2, A329344(n+1)))` -/
def P4644624907500569236.Spec : Prop :=
  ∀ n, P4644624907500569236.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P11074432579424524033

`∏{p}[A329344(n+1), A329343(#)]`
-/

namespace A351957.P11074432579424524033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A329343 p

end

end A351957.P11074432579424524033

namespace A351957

/-- `∏{p}[A329344(n+1), A329343(#)]` -/
def P11074432579424524033.Spec : Prop :=
  ∀ n, P11074432579424524033.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P11526916318746126749

`∏{p}[A329344(n+1), A329375(#)]`
-/

namespace A351957.P11526916318746126749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A329375 p

end

end A351957.P11526916318746126749

namespace A351957

/-- `∏{p}[A329344(n+1), A329375(#)]` -/
def P11526916318746126749.Spec : Prop :=
  ∀ n, P11526916318746126749.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P17953550646528770188

`A329344(n+1)^-A001737(n)`
-/

namespace A351957.P17953550646528770188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329344 (n + 1) : ℚ) ^ (-A001737 n : ℤ)

end

end A351957.P17953550646528770188

namespace A351957

/-- `A329344(n+1)^-A001737(n)` -/
def P17953550646528770188.Spec : Prop :=
  ∀ n, P17953550646528770188.a n = (A351957 (n + 1) : ℚ)

end A351957

/-! ## A351957.P4213268036154537138

`∏{p}[A329344(n+1), 1-A329344(#)]`
-/

namespace A351957.P4213268036154537138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - A329344 p)

end

end A351957.P4213268036154537138

namespace A351957

/-- `∏{p}[A329344(n+1), 1-A329344(#)]` -/
def P4213268036154537138.Spec : Prop :=
  ∀ n, P4213268036154537138.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P16426354530462027839

`val(2*A329040(n+1), A329046(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A351957

/-- `val(2*A329040(n+1), A329046(n+1))` -/
def P16426354530462027839.Spec : Prop :=
  ∀ n, (P16426354530462027839.a n : ℤ) = A351957 (n + 1)

theorem P16426354530462027839.correct : P16426354530462027839.Spec := by
  intro n
  simp only [A351957, Nat.add_sub_cancel]

end A351957

/-! ## A351957.P4650833178054027320

`val(A329053(A329040(n+1)), A329046(n+1))`
-/

namespace A351957.P4650833178054027320
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A329053 (A329040 (n + 1)).toNat).toNat (A329046 (n + 1)).toNat

end

end A351957.P4650833178054027320

namespace A351957

/-- `val(A329053(A329040(n+1)), A329046(n+1))` -/
def P4650833178054027320.Spec : Prop :=
  ∀ n, (P4650833178054027320.a n : ℤ) = A351957 (n + 1)

end A351957

/-! ## A351957.P15099848954075491029

`val(A183979(A329344(n+1)+1), 4)`
-/

namespace A351957.P15099848954075491029
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A183979 (A329344 (n + 1) + 1).toNat).toNat 4

end

end A351957.P15099848954075491029

namespace A351957

/-- `val(A183979(A329344(n+1)+1), 4)` -/
def P15099848954075491029.Spec : Prop :=
  ∀ n, (P15099848954075491029.a n : ℤ) = A351957 (n + 1)

end A351957

/-! ## A351957.P9171204441511053288

`A008683(A329344(n+1)²)`
-/

namespace A351957.P9171204441511053288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A329344 (n + 1) ^ 2).toNat

end

end A351957.P9171204441511053288

namespace A351957

/-- `A008683(A329344(n+1)²)` -/
def P9171204441511053288.Spec : Prop :=
  ∀ n, P9171204441511053288.a n = A351957 (n + 1)

end A351957

/-! ## A351957.P11345124006583544719

`A351956(A329344(n+1)²²)`
-/

namespace A351957.P11345124006583544719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351956 ((A329344 (n + 1) ^ 2) ^ 2).toNat

end

end A351957.P11345124006583544719

namespace A351957

/-- `A351956(A329344(n+1)²²)` -/
def P11345124006583544719.Spec : Prop :=
  ∀ n, P11345124006583544719.a n = A351957 (n + 1)

end A351957

/-!
# A351958: a(1) = 1, followed by numbers k for which the primorial inflation of k is equal to x * p#, where p# is the primorial (A034386) of some prime p, and 1 <= x < p.

The programs for A351958, the canonical program `A351958.P6390232434387240718` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351958 has offset 1).

The definition of A351958 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A351958.P4861437591563059664

`eq[0, A329343(1+n)]+1`
-/

namespace A351958.P4861437591563059664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329343 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A351958.P4861437591563059664

namespace A351958

/-- `eq[0, A329343(1+n)]+1` -/
def P4861437591563059664.Spec : Prop :=
  ∀ n, (P4861437591563059664.a n : ℤ) = A351958 (n + 1)

end A351958

/-! ## A351958.P1009365926588887950

`eq[1, A329040(1+n)]+1`
-/

namespace A351958.P1009365926588887950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329040 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A351958.P1009365926588887950

namespace A351958

/-- `eq[1, A329040(1+n)]+1` -/
def P1009365926588887950.Spec : Prop :=
  ∀ n, (P1009365926588887950.a n : ℤ) = A351958 (n + 1)

end A351958

/-! ## A351958.P6390232434387240718

`lt[0, A351956(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A351958

/-- `lt[0, A351956(n+1)]+1` -/
def P6390232434387240718.Spec : Prop :=
  ∀ n, (P6390232434387240718.a n : ℤ) = A351958 (n + 1)

theorem P6390232434387240718.correct : P6390232434387240718.Spec := by
  intro n
  simp only [A351958, Nat.add_sub_cancel]

end A351958

/-! ## A351958.P427569346273228891

`eq[1, A351956(1+n)]+1`
-/

namespace A351958.P427569346273228891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351956 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A351958.P427569346273228891

namespace A351958

/-- `eq[1, A351956(1+n)]+1` -/
def P427569346273228891.Spec : Prop :=
  ∀ n, (P427569346273228891.a n : ℤ) = A351958 (n + 1)

end A351958

/-! ## A351958.P1217914011559737901

`lt[A329343(n+1), 1]+1`
-/

namespace A351958.P1217914011559737901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329343 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A351958.P1217914011559737901

namespace A351958

/-- `lt[A329343(n+1), 1]+1` -/
def P1217914011559737901.Spec : Prop :=
  ∀ n, (P1217914011559737901.a n : ℤ) = A351958 (n + 1)

end A351958

/-! ## A351958.P14753846567720195723

`lt[A329040(n+1), 2]+1`
-/

namespace A351958.P14753846567720195723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329040 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A351958.P14753846567720195723

namespace A351958

/-- `lt[A329040(n+1), 2]+1` -/
def P14753846567720195723.Spec : Prop :=
  ∀ n, (P14753846567720195723.a n : ℤ) = A351958 (n + 1)

end A351958

/-! ## A351958.P9158317865170637379

`filter[A356438(n+1), A351956(#)]`
-/

namespace A351958.P9158317865170637379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351956 (f1 j).toNat = 1) n)

end

end A351958.P9158317865170637379

namespace A351958

/-- `filter[A356438(n+1), A351956(#)]` -/
def P9158317865170637379.Spec : Prop :=
  ∀ n, P9158317865170637379.a n = A351958 (n + 1)

end A351958

/-! ## A351958.P16785629211111370504

`record[A000027(n+1)*A351956(n+1)]`
-/

namespace A351958.P16785629211111370504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A351956 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351958.P16785629211111370504

namespace A351958

/-- `record[A000027(n+1)*A351956(n+1)]` -/
def P16785629211111370504.Spec : Prop :=
  ∀ n, P16785629211111370504.a n = A351958 (n + 1)

end A351958

/-! ## A351958.P1759534421961511220

`filter[A390538(n+1), A351956(#)]`
-/

namespace A351958.P1759534421961511220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351956 (f1 j).toNat = 1) n)

end

end A351958.P1759534421961511220

namespace A351958

/-- `filter[A390538(n+1), A351956(#)]` -/
def P1759534421961511220.Spec : Prop :=
  ∀ n, P1759534421961511220.a n = A351958 (n + 1)

end A351958

/-! ## A351958.P5059147053009619012

`lt[A331293(1+n), 1]+1`
-/

namespace A351958.P5059147053009619012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331293 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A351958.P5059147053009619012

namespace A351958

/-- `lt[A331293(1+n), 1]+1` -/
def P5059147053009619012.Spec : Prop :=
  ∀ n, (P5059147053009619012.a n : ℤ) = A351958 (n + 1)

end A351958

/-! ## A351958.P12739628199270712208

`record[gcd(n+1, A331293(n+1))]`
-/

namespace A351958.P12739628199270712208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A331293 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351958.P12739628199270712208

namespace A351958

/-- `record[gcd(n+1, A331293(n+1))]` -/
def P12739628199270712208.Spec : Prop :=
  ∀ n, (P12739628199270712208.a n : ℤ) = A351958 (n + 1)

end A351958

/-! ## A351958.P11424817330737020886

`filter[A068937(n+1), A351956(#)]`
-/

namespace A351958.P11424817330737020886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068937 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351956 (f1 j).toNat = 1) n)

end

end A351958.P11424817330737020886

namespace A351958

/-- `filter[A068937(n+1), A351956(#)]` -/
def P11424817330737020886.Spec : Prop :=
  ∀ n, P11424817330737020886.a n = A351958 (n + 1)

end A351958

/-! ## A351958.P17833868511918310762

`filter[A069782(n+1), A351956(#)]`
-/

namespace A351958.P17833868511918310762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351956 (f1 j).toNat = 1) n)

end

end A351958.P17833868511918310762

namespace A351958

/-- `filter[A069782(n+1), A351956(#)]` -/
def P17833868511918310762.Spec : Prop :=
  ∀ n, P17833868511918310762.a n = A351958 (n + 1)

end A351958

/-! ## A351958.P13751614950927590304

`record[(1-A001489(n))*A351956(n+1)]`
-/

namespace A351958.P13751614950927590304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A001489 n) * A351956 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351958.P13751614950927590304

namespace A351958

/-- `record[(1-A001489(n))*A351956(n+1)]` -/
def P13751614950927590304.Spec : Prop :=
  ∀ n, P13751614950927590304.a n = A351958 (n + 1)

end A351958

/-! ## A351958.P17624987271848817227

`eq[A057427(n), A351956(A028310(n))]`
-/

namespace A351958.P17624987271848817227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351956 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A351958.P17624987271848817227

namespace A351958

/-- `eq[A057427(n), A351956(A028310(n))]` -/
def P17624987271848817227.Spec : Prop :=
  ∀ n, (P17624987271848817227.a n : ℤ) = A351958 (n + 1)

end A351958

/-! ## A351958.P18401682939285914002

`filter[A038459(n+1), A351956(#)]`
-/

namespace A351958.P18401682939285914002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351956 (f1 j).toNat = 1) n)

end

end A351958.P18401682939285914002

namespace A351958

/-- `filter[A038459(n+1), A351956(#)]` -/
def P18401682939285914002.Spec : Prop :=
  ∀ n, P18401682939285914002.a n = A351958 (n + 1)

end A351958

/-! ## A351958.P2025953539004953726

`lt[1, A014963(A346091(n+1))]+1`
-/

namespace A351958.P2025953539004953726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A346091 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A351958.P2025953539004953726

namespace A351958

/-- `lt[1, A014963(A346091(n+1))]+1` -/
def P2025953539004953726.Spec : Prop :=
  ∀ n, (P2025953539004953726.a n : ℤ) = A351958 (n + 1)

end A351958

/-!
# A351959: Composite k such that the primorial inflation of k is a sum of distinct primorial numbers.

The programs for A351959, there is no canonical definition to state claims against.
-/

/-! ## A351959.P6773422755054920169

`eq[4, A329045(n+1)]+1`
-/

namespace A351959.P6773422755054920169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329045 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A351959.P6773422755054920169

/-! ## A351959.P63414023833289845

`eq[4, A329045(A066182(n+1))]`
-/

namespace A351959.P63414023833289845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329045 (A066182 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A351959.P63414023833289845

/-! ## A351959.P15885947684563561526

`filter[A264828(n+2), A351957(#)]`
-/

namespace A351959.P15885947684563561526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264828 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351957 (f1 j).toNat = 1) n)

end

end A351959.P15885947684563561526

/-! ## A351959.P2752375857333395423

`filter[A002808(n+1), A351957(#)]`
-/

namespace A351959.P2752375857333395423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351957 (f1 j).toNat = 1) n)

end

end A351959.P2752375857333395423

/-! ## A351959.P13668828984242125345

`filter[A018252(n+2), A351957(#)]`
-/

namespace A351959.P13668828984242125345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351957 (f1 j).toNat = 1) n)

end

end A351959.P13668828984242125345

/-!
# A351960: Square array A(n,k) = A156552(A005940(1+n) + A005940(1+k)), read by antidiagonals.

The programs for A351960, the canonical program `A351960.P5730986733368331848` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351960 has offset 0).

The definition of A351960 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351960.P5730986733368331848

`A156552(A005940(1+col(n))+A005940(1+row(n)-col(n)))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A351960

/-- `A156552(A005940(1+col(n))+A005940(1+row(n)-col(n)))` -/
def P5730986733368331848.Spec : Prop :=
  ∀ n, P5730986733368331848.a n = A351960 n

theorem P5730986733368331848.correct : P5730986733368331848.Spec := by
  intro n
  simp only [A351960]

end A351960

/-! ## A351960.P9196129457116846936

`A156552(A005940(1+row(n)-col(n))+A005940(1+col(n)))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A351960.P9196129457116846936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (A005940 (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat + A005940 (1 + SequenceMachineLib.triCol n)).toNat

end

end A351960.P9196129457116846936

namespace A351960

/-- `A156552(A005940(1+row(n)-col(n))+A005940(1+col(n)))` -/
def P9196129457116846936.Spec : Prop :=
  ∀ n, P9196129457116846936.a n = A351960 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9196129457116846936.correct : P9196129457116846936.Spec := by
  intro n
  simp only [A351960, Nat.add_sub_cancel, A351960.P9196129457116846936.a, A351960.P5730986733368331848.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A351960

/-!
# A351961: Square array A(n,k) = A156552(gcd(A005940(1+n), A005940(1+k))), read by antidiagonals.

The programs for A351961, the canonical program `A351961.P15081743314886604888` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351961 has offset 0).

The definition of A351961 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351961.P15081743314886604888

`A156552(gcd(A005940(1+col(n)), A005940(1+row(n)-col(n))))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A351961

/-- `A156552(gcd(A005940(1+col(n)), A005940(1+row(n)-col(n))))` -/
def P15081743314886604888.Spec : Prop :=
  ∀ n, P15081743314886604888.a n = A351961 n

theorem P15081743314886604888.correct : P15081743314886604888.Spec := by
  intro n
  simp only [A351961]

end A351961

/-! ## A351961.P17511949754143051270

`A156552(gcd(A005940(1+row(n)-col(n)), A005940(1+col(n))))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A351961.P17511949754143051270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (Int.gcd (A005940 (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat) (A005940 (1 + SequenceMachineLib.triCol n)))

end

end A351961.P17511949754143051270

namespace A351961

/-- `A156552(gcd(A005940(1+row(n)-col(n)), A005940(1+col(n))))` -/
def P17511949754143051270.Spec : Prop :=
  ∀ n, P17511949754143051270.a n = A351961 n

end A351961

/-! ## A351961.P10760088044877372627

`A000229(n+1)%A003989(n+1)`
-/

namespace A351961.P10760088044877372627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000229 (n + 1)) (A003989 (n + 1))

end

end A351961.P10760088044877372627

namespace A351961

/-- `A000229(n+1)%A003989(n+1)` -/
def P10760088044877372627.Spec : Prop :=
  ∀ n, P10760088044877372627.a n = A351961 n

end A351961

/-! ## A351961.P5589607202021426853

`A089695(n+1)%A003989(n+1)`
-/

namespace A351961.P5589607202021426853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089695 (n + 1)) (A003989 (n + 1))

end

end A351961.P5589607202021426853

namespace A351961

/-- `A089695(n+1)%A003989(n+1)` -/
def P5589607202021426853.Spec : Prop :=
  ∀ n, P5589607202021426853.a n = A351961 n

end A351961

/-!
# A351962: Square array A(n,k) = A156552(lcm(A005940(1+n), A005940(1+k))), read by antidiagonals.

The programs for A351962, the canonical program `A351962.P12724612518308762857` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351962 has offset 0).

The definition of A351962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351962.P12724612518308762857

`A156552(lcm(A005940(1+col(n)), A005940(1+row(n)-col(n))))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A351962

/-- `A156552(lcm(A005940(1+col(n)), A005940(1+row(n)-col(n))))` -/
def P12724612518308762857.Spec : Prop :=
  ∀ n, P12724612518308762857.a n = A351962 n

theorem P12724612518308762857.correct : P12724612518308762857.Spec := by
  intro n
  simp only [A351962]

end A351962

/-! ## A351962.P1936831045272963648

`A156552(lcm(A005940(1+row(n)-col(n)), A005940(1+col(n))))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A351962.P1936831045272963648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (Int.lcm (A005940 (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat) (A005940 (1 + SequenceMachineLib.triCol n)))

end

end A351962.P1936831045272963648

namespace A351962

/-- `A156552(lcm(A005940(1+row(n)-col(n)), A005940(1+col(n))))` -/
def P1936831045272963648.Spec : Prop :=
  ∀ n, P1936831045272963648.a n = A351962 n

end A351962

/-! ## A351962.P1447592066803041477

`A003990(n+1)-(A184955(A003990(n+1))+1)`
-/

namespace A351962.P1447592066803041477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003990 (n + 1) - (A184955 (A003990 (n + 1)).toNat + 1)

end

end A351962.P1447592066803041477

namespace A351962

/-- `A003990(n+1)-(A184955(A003990(n+1))+1)` -/
def P1447592066803041477.Spec : Prop :=
  ∀ n, P1447592066803041477.a n = A351962 n

end A351962

/-! ## A351962.P213335503259910545

`A023443(A003990(n+1))-A184955(A003990(n+1))`
-/

namespace A351962.P213335503259910545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A003990 (n + 1)).toNat - A184955 (A003990 (n + 1)).toNat

end

end A351962.P213335503259910545

namespace A351962

/-- `A023443(A003990(n+1))-A184955(A003990(n+1))` -/
def P213335503259910545.Spec : Prop :=
  ∀ n, P213335503259910545.a n = A351962 n

end A351962

/-! ## A351962.P6235463253498507663

`A003990(n+1)-A165661(A165661(n)²)`
-/

namespace A351962.P6235463253498507663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003990 (n + 1) - A165661 (A165661 n ^ 2).toNat

end

end A351962.P6235463253498507663

namespace A351962

/-- `A003990(n+1)-A165661(A165661(n)²)` -/
def P6235463253498507663.Spec : Prop :=
  ∀ n, P6235463253498507663.a n = A351962 n

end A351962

/-!
# A351963: Lexicographically earliest infinite sequence such that a(i) = a(j) => A278222(A109812(i)) = A278222(A109812(j)), for all i, j >= 1.

The programs for A351963, there is no canonical definition to state claims against.
-/

/-! ## A351963.P971651144959833518

`A352201(A352884(n+1)²*A351965(n+1))`
-/

namespace A351963.P971651144959833518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352201 (A352884 (n + 1) ^ 2 * A351965 (n + 1)).toNat

end

end A351963.P971651144959833518

/-! ## A351963.P3958136642906395633

`A001222(A329727(n+1)-A060271(n+1))`
-/

namespace A351963.P3958136642906395633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A329727 (n + 1) - A060271 (n + 1)).toNat

end

end A351963.P3958136642906395633

/-!
# A351964: The 2-adic valuation of A109812(n); The exponent of the highest power of 2 dividing A109812(n).

The programs for A351964, there is no canonical definition to state claims against.
-/

/-! ## A351964.P3636093960603346747

`A007814(A109812(n+1))`
-/

namespace A351964.P3636093960603346747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A109812 (n + 1)).toNat

end

end A351964.P3636093960603346747

/-! ## A351964.P9622117135567696287

`val(A109812(1+n), 2)`
-/

namespace A351964.P9622117135567696287
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A109812 (1 + n)).toNat 2

end

end A351964.P9622117135567696287

/-! ## A351964.P12669606937718957002

`val(A352575(1+n), 2)`
-/

namespace A351964.P12669606937718957002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A352575 (1 + n)).toNat 2

end

end A351964.P12669606937718957002

/-! ## A351964.P10930831849883421768

`val(A352794(1+n)+1+n, 2)`
-/

namespace A351964.P10930831849883421768
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A352794 (1 + n) + 1 + (n : ℤ)).toNat 2

end

end A351964.P10930831849883421768

/-! ## A351964.P3266082915569552732

`A032741(A109812(n+1)/A351965(n+1))`
-/

namespace A351964.P3266082915569552732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (SequenceMachineLib.roundAway ((A109812 (n + 1) : ℚ) / (A351965 (n + 1) : ℚ))).toNat

end

end A351964.P3266082915569552732

/-! ## A351964.P16491430173404955032

`val(A305371(2*(n+1)), 2)-1`
-/

namespace A351964.P16491430173404955032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A305371 (2 * (n + 1))).toNat 2 : ℤ) - 1

end

end A351964.P16491430173404955032

/-! ## A351964.P3652089276752795375

`val(A305371(2*(1+n))/2, 2)`
-/

namespace A351964.P3652089276752795375
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((A305371 (2 * (1 + n)) : ℚ) / 2)).toNat 2

end

end A351964.P3652089276752795375

/-! ## A351964.P14941859015562320390

`val(A113232(A113233(n+1)), 2)`
-/

namespace A351964.P14941859015562320390
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A113232 (A113233 (n + 1)).toNat).toNat 2

end

end A351964.P14941859015562320390

/-! ## A351964.P6439798148346007375

`val(A113233(A113232(n+1)), 2)`
-/

namespace A351964.P6439798148346007375
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A113233 (A113232 (n + 1)).toNat).toNat 2

end

end A351964.P6439798148346007375

/-! ## A351964.P3717191904899272638

`A001222(gcd(2^n, A109812(n+1)))`
-/

namespace A351964.P3717191904899272638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.gcd (2 ^ n : ℤ) (A109812 (n + 1)))

end

end A351964.P3717191904899272638

/-!
# A351965: The odd part of A109812(n).

The programs for A351965, there is no canonical definition to state claims against.
-/

/-! ## A351965.P14619495632009389694

`A000265(A109812(n+1))`
-/

namespace A351965.P14619495632009389694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A109812 (n + 1)).toNat

end

end A351965.P14619495632009389694

/-! ## A351965.P7903959825311662668

`A109812(n+1)/2^A351964(n+1)`
-/

namespace A351965.P7903959825311662668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109812 (n + 1) : ℚ) / (2 : ℚ) ^ (A351964 (n + 1) : ℤ)

end

end A351965.P7903959825311662668

/-! ## A351965.P13185240552436999733

`A302044(2*A109812(n+1))`
-/

namespace A351965.P13185240552436999733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (2 * A109812 (n + 1)).toNat

end

end A351965.P13185240552436999733

/-! ## A351965.P4613623783161432034

`A109812(n+1)/A000079(A351964(n+1))`
-/

namespace A351965.P4613623783161432034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109812 (n + 1) : ℚ) / (A000079 (A351964 (n + 1)).toNat : ℚ)

end

end A351965.P4613623783161432034

/-! ## A351965.P3488187029917296251

`A028234(2*A109812(n+1))`
-/

namespace A351965.P3488187029917296251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (2 * A109812 (n + 1)).toNat

end

end A351965.P3488187029917296251

/-! ## A351965.P1449504877737638473

`A093803(2*A109812(n+1))`
-/

namespace A351965.P1449504877737638473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093803 (2 * A109812 (n + 1)).toNat

end

end A351965.P1449504877737638473

/-! ## A351965.P7453073048967579773

`A139391(2*A109812(n+1))`
-/

namespace A351965.P7453073048967579773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139391 (2 * A109812 (n + 1)).toNat

end

end A351965.P7453073048967579773

/-! ## A351965.P3312495301938928292

`A322821(A353954(n+1))`
-/

namespace A351965.P3312495301938928292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322821 (A353954 (n + 1)).toNat

end

end A351965.P3312495301938928292

/-!
# A351968: a(0) = 1; a(n) = Sum_{k=0..floor((n-1)/3)} binomial(n-1,3*k) * a(k) * a(n-3*k-1).

The programs for A351968, there is no canonical definition to state claims against.
-/

/-! ## A351968.P9973392908014300694

`A333881(n)+A025466(A008862(n))`
-/

namespace A351968.P9973392908014300694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333881 n + A025466 (A008862 n).toNat

end

end A351968.P9973392908014300694

/-! ## A351968.P12092021949476259326

`A333881(n)+A185284(A011971(n))`
-/

namespace A351968.P12092021949476259326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333881 n + A185284 (A011971 n).toNat

end

end A351968.P12092021949476259326

/-! ## A351968.P12786284772781844416

`A333881(n)+A007949(A222364(n+1))`
-/

namespace A351968.P12786284772781844416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333881 n + A007949 (A222364 (n + 1)).toNat

end

end A351968.P12786284772781844416

/-! ## A351968.P3783546282445406448

`A333881(n)+A007949(A296419(n+1))`
-/

namespace A351968.P3783546282445406448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333881 n + A007949 (A296419 (n + 1)).toNat

end

end A351968.P3783546282445406448

/-! ## A351968.P12833595628006362596

`A333881(n)+A185284(∑[A253626(2*n)])`
-/

namespace A351968.P12833595628006362596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253626 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333881 n + A185284 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A351968.P12833595628006362596

/-!
# A351969: a(0) = 1; a(n) = Sum_{k=0..floor((n-1)/4)} binomial(n-1,4*k) * a(k) * a(n-4*k-1).

The programs for A351969, there is no canonical definition to state claims against.
-/

/-! ## A351969.P1322015873254841349

`or(A266070(A186725(n)), A306347(n))`
-/

namespace A351969.P1322015873254841349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266070 (A186725 n).toNat) (A306347 n)

end

end A351969.P1322015873254841349

/-! ## A351969.P1663173277445948494

`A306347(n)+A045698(A275266(n+1))`
-/

namespace A351969.P1663173277445948494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306347 n + A045698 (A275266 (n + 1)).toNat

end

end A351969.P1663173277445948494

/-! ## A351969.P9614809585780515582

`A306347(n)+A185238(A274846(n+1))`
-/

namespace A351969.P9614809585780515582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306347 n + A185238 (A274846 (n + 1)).toNat

end

end A351969.P9614809585780515582

/-!
# A351970: a(0) = 1; a(n) = Sum_{k=0..floor(n/3)} binomial(n,3*k) * a(k).

The programs for A351970, there is no canonical definition to state claims against.
-/

/-! ## A351970.P10927588139188840392

`A024493(n)+A014382(A081165(n))`
-/

namespace A351970.P10927588139188840392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 n + A014382 (A081165 n).toNat

end

end A351970.P10927588139188840392

/-! ## A351970.P1786953210644487125

`A024493(n)+A004883(A309863(n))`
-/

namespace A351970.P1786953210644487125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 n + A004883 (A309863 n).toNat

end

end A351970.P1786953210644487125

/-! ## A351970.P10442279481651725235

`A309863(A062399(n))+A111927(n)`
-/

namespace A351970.P10442279481651725235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309863 (A062399 n).toNat + A111927 n

end

end A351970.P10442279481651725235

/-! ## A351970.P14334828896075886899

`A302843(A309863(n))+A111927(n)`
-/

namespace A351970.P14334828896075886899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302843 (A309863 n).toNat + A111927 n

end

end A351970.P14334828896075886899

/-! ## A351970.P11136162462932430266

`or(A024493(n), A172986(A035040(n)))`
-/

namespace A351970.P11136162462932430266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A024493 n) (A172986 (A035040 n).toNat)

end

end A351970.P11136162462932430266

/-!
# A351971: a(0) = 1; a(n) = Sum_{k=0..floor(n/4)} binomial(n,4*k) * a(k).

The programs for A351971, there is no canonical definition to state claims against.
-/

/-! ## A351971.P9225029594353471216

`A038503(n)+A010051(A022171(n))`
-/

namespace A351971.P9225029594353471216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038503 n + A010051 (A022171 n).toNat

end

end A351971.P9225029594353471216

/-! ## A351971.P15622279004012875399

`A038503(n)+A010051(A022177(n))`
-/

namespace A351971.P15622279004012875399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038503 n + A010051 (A022177 n).toNat

end

end A351971.P15622279004012875399

/-! ## A351971.P92754162537843134

`A038503(n)+A010054(A023502(n))`
-/

namespace A351971.P92754162537843134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038503 n + A010054 (A023502 n).toNat

end

end A351971.P92754162537843134

/-! ## A351971.P3827513875714931781

`A044941(A000079(n))+A038503(n)`
-/

namespace A351971.P3827513875714931781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044941 (A000079 n).toNat + A038503 n

end

end A351971.P3827513875714931781

/-! ## A351971.P17607561915613104821

`A038503(n)+A016389(A120258(n))`
-/

namespace A351971.P17607561915613104821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038503 n + A016389 (A120258 n).toNat

end

end A351971.P17607561915613104821

/-!
# A351972: a(n) = 1 + Sum_{k=0..floor((n-1)/2)} a(k) * a(n-2*k-1).

The programs for A351972, there is no canonical definition to state claims against.
-/

/-! ## A351972.P8220163692263942422

`A367467(A390425(n))`
-/

namespace A351972.P8220163692263942422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367467 (A390425 n).toNat

end

end A351972.P8220163692263942422

/-! ## A351972.P15760764356956446715

`round(root(A331942(3*n+1), 5))`
-/

namespace A351972.P15760764356956446715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A331942 (3 * n + 1) : ℝ) ^ (1 / (5 : ℝ)))

end

end A351972.P15760764356956446715

/-! ## A351972.P4547783996903266212

`A226190(A288231(n)+1)`
-/

namespace A351972.P4547783996903266212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A288231 n + 1).toNat

end

end A351972.P4547783996903266212

/-! ## A351972.P14336487489514704634

`A000006(A364463(n)+A341072(n))`
-/

namespace A351972.P14336487489514704634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A364463 n + A341072 n).toNat

end

end A351972.P14336487489514704634

/-! ## A351972.P17588381218206043521

`A172471(A047016(n))`
-/

namespace A351972.P17588381218206043521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A047016 n).toNat

end

end A351972.P17588381218206043521

/-!
# A351973: a(n) = (-1)^n + Sum_{k=0..floor((n-1)/2)} a(k) * a(n-2*k-1).

The programs for A351973, there is no canonical definition to state claims against.
-/

/-! ## A351973.P4996299789378304381

`A145816(a(n-2)+n)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A351973.P4996299789378304381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  A145816 (a (n - 2) + (n : ℤ)).toNat

end

end A351973.P4996299789378304381

/-! ## A351973.P12301267393353126958

`A143644(∑[A143668(2^n)])`
-/

namespace A351973.P12301267393353126958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143668 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143644 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A351973.P12301267393353126958

/-! ## A351973.P4502146670799850853

`A127321(A099962(n)-A000035(n))`
-/

namespace A351973.P4502146670799850853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (A099962 n - A000035 n).toNat

end

end A351973.P4502146670799850853

/-! ## A351973.P9369073450173445241

`Δ[A121900(A019299(n)-1)]`
-/

namespace A351973.P9369073450173445241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 (A019299 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A351973.P9369073450173445241

/-! ## A351973.P703065066259290371

`Δ[A121900(record[A178841(n)-1])]`
-/

namespace A351973.P703065066259290371
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178841 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A351973.P703065066259290371

/-!
# A351974: a(n) is the first maximum reached by iterating the reduced Collatz function R on 4n-1: a(n) = R^s(4n-1), where R(k) = A139391(k) and s the number of iterations required.

The programs for A351974, there is no canonical definition to state claims against.
-/

/-! ## A351974.P9603214643838546706

`A375911(3*(1+n))`
-/

namespace A351974.P9603214643838546706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375911 (3 * (1 + n))

end

end A351974.P9603214643838546706

/-! ## A351974.P10726837579516200457

`A254070(4*(1+n))`
-/

namespace A351974.P10726837579516200457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254070 (4 * (1 + n))

end

end A351974.P10726837579516200457

/-! ## A351974.P17098215063122502602

`12*A085062(n)+5`
-/

namespace A351974.P17098215063122502602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A085062 n + 5

end

end A351974.P17098215063122502602

/-! ## A351974.P15839327114083717896

`4/3*A085060(n)+1`
-/

namespace A351974.P15839327114083717896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 3 * (A085060 n : ℚ) + 1

end

end A351974.P15839327114083717896

/-! ## A351974.P648621183201270489

`2*A394497(3*(n+1))-1`
-/

namespace A351974.P648621183201270489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A394497 (3 * (n + 1)) - 1

end

end A351974.P648621183201270489

/-! ## A351974.P11666552883062000862

`A001651(4*(3/2)^val(n+1, 2)*(n+1))`
-/

namespace A351974.P11666552883062000862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (SequenceMachineLib.roundAway (4 * (((3 : ℚ) / 2) ^ SequenceMachineLib.valuation (n + 1) 2 * (n + 1 : ℚ)))).toNat

end

end A351974.P11666552883062000862

/-! ## A351974.P6353617246229174335

`xor(2, A168489((3/2)^val(n+1, 2)*(n+1)))`
-/

namespace A351974.P6353617246229174335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A168489 (SequenceMachineLib.roundAway (((3 : ℚ) / 2) ^ SequenceMachineLib.valuation (n + 1) 2 * (n + 1 : ℚ))).toNat)

end

end A351974.P6353617246229174335

/-! ## A351974.P2461877061515309855

`A017581(A085062(n))`
-/

namespace A351974.P2461877061515309855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017581 (A085062 n).toNat

end

end A351974.P2461877061515309855

/-! ## A351974.P14439428601404654602

`A117899(A085060(n))`
-/

namespace A351974.P14439428601404654602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117899 (A085060 n).toNat

end

end A351974.P14439428601404654602

/-! ## A351974.P17046859362177972038

`A004773(A085060(n)+1)`
-/

namespace A351974.P17046859362177972038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (A085060 n + 1).toNat

end

end A351974.P17046859362177972038

/-!
# A351975: Numbers k such that A037276(k) == -1 (mod k).

The programs for A351975, there is no canonical definition to state claims against.
-/

/-! ## A351975.P17715670559482754570

`lt[(A289660(n+1)+1)%(n+1), 1]+1`
-/

namespace A351975.P17715670559482754570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289660 (n + 1) + 1) (n + 1 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A351975.P17715670559482754570

/-! ## A351975.P6818811567446112385

`A348551(A289508(n+1)+A000110(n))`
-/

namespace A351975.P6818811567446112385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348551 (A289508 (n + 1) + A000110 n).toNat

end

end A351975.P6818811567446112385

/-!
# A351977: Number of integer partitions of n with as many even parts as odd parts and as many even conjugate parts as odd conjugate parts.

The programs for A351977, there is no canonical definition to state claims against.
-/

/-! ## A351977.P7485576931570511689

`A351981(n-A343222(A351938(n)))`
-/

namespace A351977.P7485576931570511689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351981 ((n : ℤ) - A343222 (A351938 n).toNat).toNat

end

end A351977.P7485576931570511689

/-! ## A351977.P8753835394286248788

`and(A008578(A304867(n)), A351981(n))`
-/

namespace A351977.P8753835394286248788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008578 (A304867 n).toNat) (A351981 n)

end

end A351977.P8753835394286248788

/-! ## A351977.P15701841395735197283

`A051699(A351981(n)+A338132(n+1))`
-/

namespace A351977.P15701841395735197283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (A351981 n + A338132 (n + 1)).toNat

end

end A351977.P15701841395735197283

/-! ## A351977.P5338008925914326708

`A351981(n)%A380120(A317180(n+1))`
-/

namespace A351977.P5338008925914326708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A351981 n) (A380120 (A317180 (n + 1)).toNat)

end

end A351977.P5338008925914326708

/-! ## A351977.P10934667813076054411

`A188038(A272919(2*n+3))*A351981(n)`
-/

namespace A351977.P10934667813076054411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188038 (A272919 (2 * n + 3)).toNat * A351981 n

end

end A351977.P10934667813076054411

/-!
# A351978: Number of integer partitions of n for which the number of even parts, the number of odd parts, the number of even conjugate parts, and the number of odd conjugate parts are all equal.

The programs for A351978, there is no canonical definition to state claims against.
-/

/-! ## A351978.P9241215937456105046

`and(A328391(A060477(n+1)), A329359(n+1))`
-/

namespace A351978.P9241215937456105046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A328391 (A060477 (n + 1)).toNat) (A329359 (n + 1))

end

end A351978.P9241215937456105046

/-! ## A351978.P558955233944022478

`A287345(A331987(n)+∑[A280667(n+1)]+16)`
-/

namespace A351978.P558955233944022478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287345 (A331987 n + (∑ j ∈ Finset.range (n + 1), f1 j + 16)).toNat

end

end A351978.P558955233944022478

/-! ## A351978.P15037419683872938704

`A059252(A299483(3*(n+1)))%A272725(n+1)`
-/

namespace A351978.P15037419683872938704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059252 (A299483 (3 * (n + 1))).toNat) (A272725 (n + 1))

end

end A351978.P15037419683872938704

/-! ## A351978.P14090254394060830908

`A241386(A351977(n)^A333733(n))`
-/

namespace A351978.P14090254394060830908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241386 (SequenceMachineLib.roundAway ((A351977 n : ℚ) ^ (A333733 n : ℤ))).toNat

end

end A351978.P14090254394060830908

/-! ## A351978.P16573585927755603401

`A039651(A204983(n+1))*A259776(n)`
-/

namespace A351978.P16573585927755603401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039651 (A204983 (n + 1)).toNat * A259776 n

end

end A351978.P16573585927755603401

/-!
# A351979: Numbers whose prime factorization has all odd prime indices and all even prime exponents.

The programs for A351979, the canonical program `A351979.P3489854722003170254` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351979 has offset 1).

The definition of A351979 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A351979.P3489854722003170254

`A066208(1+n)²`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A351979

/-- `A066208(1+n)²` -/
def P3489854722003170254.Spec : Prop :=
  ∀ n, P3489854722003170254.a n = A351979 (n + 1)

theorem P3489854722003170254.correct : P3489854722003170254.Spec := by
  intro n
  simp only [A351979, Nat.add_sub_cancel]

end A351979

/-! ## A351979.P17368873752926522612

`A066208(n+1)^2`
-/

namespace A351979.P17368873752926522612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066208 (n + 1) ^ 2

end

end A351979.P17368873752926522612

namespace A351979

/-- `A066208(n+1)^2` -/
def P17368873752926522612.Spec : Prop :=
  ∀ n, P17368873752926522612.a n = A351979 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17368873752926522612.correct : P17368873752926522612.Spec := by
  intro n
  simp only [A351979, Nat.add_sub_cancel, A351979.P17368873752926522612.a, A351979.P3489854722003170254.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A351979

/-! ## A351979.P17038524883585250786

`(lt[A257992(n+1), 1]+1)²`
-/

namespace A351979.P17038524883585250786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A351979.P17038524883585250786

namespace A351979

/-- `(lt[A257992(n+1), 1]+1)²` -/
def P17038524883585250786.Spec : Prop :=
  ∀ n, (P17038524883585250786.a n : ℤ) = A351979 (n + 1)

end A351979

/-! ## A351979.P6394712732367902927

`(lt[A344931(n+1), 1]+1)²`
-/

namespace A351979.P6394712732367902927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344931 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A351979.P6394712732367902927

namespace A351979

/-- `(lt[A344931(n+1), 1]+1)²` -/
def P6394712732367902927.Spec : Prop :=
  ∀ n, (P6394712732367902927.a n : ℤ) = A351979 (n + 1)

end A351979

/-! ## A351979.P11869032580010342107

`record[A247503(1+n)²]`
-/

namespace A351979.P11869032580010342107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (1 + n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351979.P11869032580010342107

namespace A351979

/-- `record[A247503(1+n)²]` -/
def P11869032580010342107.Spec : Prop :=
  ∀ n, P11869032580010342107.a n = A351979 (n + 1)

end A351979

/-! ## A351979.P8379049380603240683

`record[A247503(n+1)^2]`
-/

namespace A351979.P8379049380603240683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351979.P8379049380603240683

namespace A351979

/-- `record[A247503(n+1)^2]` -/
def P8379049380603240683.Spec : Prop :=
  ∀ n, P8379049380603240683.a n = A351979 (n + 1)

end A351979

/-! ## A351979.P3483808117109822778

`record[A247503(-xor(n, -1))]²`
-/

namespace A351979.P3483808117109822778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (-Int.xor (n : ℤ) (-1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A351979.P3483808117109822778

namespace A351979

/-- `record[A247503(-xor(n, -1))]²` -/
def P3483808117109822778.Spec : Prop :=
  ∀ n, P3483808117109822778.a n = A351979 (n + 1)

end A351979

/-! ## A351979.P15214293136543608825

`(eq[0, A324967(n+1)]+1)²`
-/

namespace A351979.P15214293136543608825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324967 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A351979.P15214293136543608825

namespace A351979

/-- `(eq[0, A324967(n+1)]+1)²` -/
def P15214293136543608825.Spec : Prop :=
  ∀ n, (P15214293136543608825.a n : ℤ) = A351979 (n + 1)

end A351979

/-! ## A351979.P14672425971595624175

`(eq[1, A248101(n+1)]+1)²`
-/

namespace A351979.P14672425971595624175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248101 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A351979.P14672425971595624175

namespace A351979

/-- `(eq[1, A248101(n+1)]+1)²` -/
def P14672425971595624175.Spec : Prop :=
  ∀ n, (P14672425971595624175.a n : ℤ) = A351979 (n + 1)

end A351979

/-! ## A351979.P16378633387619532126

`A000290(A066208(n+1))`
-/

namespace A351979.P16378633387619532126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A066208 (n + 1)).toNat

end

end A351979.P16378633387619532126

namespace A351979

/-- `A000290(A066208(n+1))` -/
def P16378633387619532126.Spec : Prop :=
  ∀ n, P16378633387619532126.a n = A351979 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16378633387619532126.correct : P16378633387619532126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A351979] [A351979.P16378633387619532126.a, A351979.P3489854722003170254.a] [A000290, A000290.P12206242496348924484.a, A066208, A066208.P16602124900019423257.f1, A066208.P16602124900019423257.f2, A066208.P16602124900019423257.a, A353372, A353372.P6208270260937475359.f1, A353372.P6208270260937475359.a, A353370, A353370.P18220420676454407085.f2, A353370.P18220420676454407085.f1, A353370.P18220420676454407085.a, A325698, A325698.P12350898067219436297.f1, A325698.P12350898067219436297.f2, A325698.P12350898067219436297.a]

end A351979

/-! ## A351979.P15149490168633009613

`eq[1, char[A319525(n+1)]]²`
-/

namespace A351979.P15149490168633009613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319525 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2

end

end A351979.P15149490168633009613

namespace A351979

/-- `eq[1, char[A319525(n+1)]]²` -/
def P15149490168633009613.Spec : Prop :=
  ∀ n, (P15149490168633009613.a n : ℤ) = A351979 (n + 1)

end A351979

/-! ## A351979.P17842487026560126427

`A374611(A066207(n+1))²`
-/

namespace A351979.P17842487026560126427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374611 (A066207 (n + 1)).toNat ^ 2

end

end A351979.P17842487026560126427

namespace A351979

/-- `A374611(A066207(n+1))²` -/
def P17842487026560126427.Spec : Prop :=
  ∀ n, P17842487026560126427.a n = A351979 (n + 1)

end A351979

/-! ## A351979.P3298851931541155931

`A374611(record[A374611(n+1)])²`
-/

namespace A351979.P3298851931541155931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374611 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat ^ 2

end

end A351979.P3298851931541155931

namespace A351979

/-- `A374611(record[A374611(n+1)])²` -/
def P3298851931541155931.Spec : Prop :=
  ∀ n, P3298851931541155931.a n = A351979 (n + 1)

end A351979

/-! ## A351979.P4365993227283470306

`A066208(n+1)*A374611(A066207(n+1))`
-/

namespace A351979.P4365993227283470306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066208 (n + 1) * A374611 (A066207 (n + 1)).toNat

end

end A351979.P4365993227283470306

namespace A351979

/-- `A066208(n+1)*A374611(A066207(n+1))` -/
def P4365993227283470306.Spec : Prop :=
  ∀ n, P4365993227283470306.a n = A351979 (n + 1)

end A351979

/-! ## A351979.P460687972187035960

`record[A008619(n+1)*A247503(A008619(n+1))]`
-/

namespace A351979.P460687972187035960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (n + 1) * A247503 (A008619 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351979.P460687972187035960

namespace A351979

/-- `record[A008619(n+1)*A247503(A008619(n+1))]` -/
def P460687972187035960.Spec : Prop :=
  ∀ n, P460687972187035960.a n = A351979 (n + 1)

end A351979

/-! ## A351979.P10215927303280348777

`lt[A008458(n), A247503(A022144(n))]²`
-/

namespace A351979.P10215927303280348777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (A022144 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n ^ 2

end

end A351979.P10215927303280348777

namespace A351979

/-- `lt[A008458(n), A247503(A022144(n))]²` -/
def P10215927303280348777.Spec : Prop :=
  ∀ n, (P10215927303280348777.a n : ℤ) = A351979 (n + 1)

end A351979

/-! ## A351979.P13769604417720241103

`lt[A008574(n), A247503(A022144(n))]²`
-/

namespace A351979.P13769604417720241103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (A022144 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n ^ 2

end

end A351979.P13769604417720241103

namespace A351979

/-- `lt[A008574(n), A247503(A022144(n))]²` -/
def P13769604417720241103.Spec : Prop :=
  ∀ n, (P13769604417720241103.a n : ℤ) = A351979 (n + 1)

end A351979

/-!
# A351980: Heinz numbers of integer partitions with as many even parts as odd conjugate parts and as many odd parts as even conjugate parts.

The programs for A351980, there is no canonical definition to state claims against.
-/

/-! ## A351980.P18046407859136084719

`∩[A349157(n+1), A350943(n+1)]`
-/

namespace A351980.P18046407859136084719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350943 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A351980.P18046407859136084719

/-!
# A351981: Number of integer partitions of n with as many even parts as odd conjugate parts, and as many odd parts as even conjugate parts.

The programs for A351981, there is no canonical definition to state claims against.
-/

/-! ## A351981.P8579033792694846897

`A351977(n)+A343222(A351938(n))`
-/

namespace A351981.P8579033792694846897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351977 n + A343222 (A351938 n).toNat

end

end A351981.P8579033792694846897

/-! ## A351981.P15729427527786961920

`A351977(n)+A349797(A349814(n))`
-/

namespace A351981.P15729427527786961920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351977 n + A349797 (A349814 n).toNat

end

end A351981.P15729427527786961920

/-! ## A351981.P15860907222918848336

`gcd(A351977(A102480(n)), A351977(n))`
-/

namespace A351981.P15860907222918848336
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A351977 (A102480 n).toNat) (A351977 n)

end

end A351981.P15860907222918848336

/-! ## A351981.P769778007950866963

`A351977(n)+A064741(A351241(n+1))`
-/

namespace A351981.P769778007950866963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351977 n + A064741 (A351241 (n + 1)).toNat

end

end A351981.P769778007950866963

/-! ## A351981.P3303170451985378369

`A139354(A166300(n)+A004016(n+4))`
-/

namespace A351981.P3303170451985378369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139354 (A166300 n + A004016 (n + 4)).toNat

end

end A351981.P3303170451985378369

/-!
# A351982: Number of integer partitions of n into prime parts with prime multiplicities.

The programs for A351982, there is no canonical definition to state claims against.
-/

/-! ## A351982.P14770260848938766350

`A349164(n+1)%A272020(A052964(n))`
-/

namespace A351982.P14770260848938766350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A349164 (n + 1)) (A272020 (A052964 n).toNat)

end

end A351982.P14770260848938766350

/-! ## A351982.P1830118740626986518

`and(∑[A127384(n)], A086623(n+1))`
-/

namespace A351982.P1830118740626986518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A086623 (n + 1))

end

end A351982.P1830118740626986518

/-! ## A351982.P12246622178978467205

`and(Δ[A256218(n+1)], A339218(n))`
-/

namespace A351982.P12246622178978467205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256218 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (n + 1) - f1 n) (A339218 n)

end

end A351982.P12246622178978467205

/-! ## A351982.P530036592638710255

`A353429(n)-A352516(A298732(n))`
-/

namespace A351982.P530036592638710255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353429 n - A352516 (A298732 n).toNat

end

end A351982.P530036592638710255

/-! ## A351982.P1524545287211270374

`A136766(n)%A136766(A005126(n))`
-/

namespace A351982.P1524545287211270374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A136766 n) (A136766 (A005126 n).toNat)

end

end A351982.P1524545287211270374

/-!
# A351983: Number of integer compositions of n with exactly one part above the diagonal.

The programs for A351983, there is no canonical definition to state claims against.
-/

/-! ## A351983.P17839362509312924995

`A059995(A062092(n)+floor(π*(3/2)^n))`
-/

namespace A351983.P17839362509312924995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A062092 n + ⌊Real.pi * (((3 : ℚ) / 2) ^ n : ℝ)⌋).toNat

end

end A351983.P17839362509312924995

/-! ## A351983.P8461757899337517027

`A026819(floor(sqrt(A099152(n+3))))-1`
-/

namespace A351983.P8461757899337517027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026819 (Int.sqrt (A099152 (n + 3))).toNat - 1

end

end A351983.P8461757899337517027

/-! ## A351983.P10852917304043113080

`A002024(A148572(n))-1`
-/

namespace A351983.P10852917304043113080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A148572 n).toNat - 1

end

end A351983.P10852917304043113080

/-! ## A351983.P16922997799495478604

`A003056(A148572(n)-1)`
-/

namespace A351983.P16922997799495478604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A148572 n - 1).toNat

end

end A351983.P16922997799495478604

/-! ## A351983.P5779066028502778566

`A085141(A108153(n))`
-/

namespace A351983.P5779066028502778566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085141 (A108153 n).toNat

end

end A351983.P5779066028502778566

/-!
# A351984: a(n) is the number of symmetric anti-Hadamard matrices of order n whose sum of the inverse squares of their singular values is maximal.

The programs for A351984, there is no canonical definition to state claims against.
-/

/-! ## A351984.P4045335842449193630

`(col(n)!+n)*n!`
-/

namespace A351984.P4045335842449193630
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triCol n) + n) * Nat.factorial n

end

end A351984.P4045335842449193630

/-! ## A351984.P7430767575590555704

`(char[5]+1+n)*n!`
-/

namespace A351984.P7430767575590555704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0) + 1 + n) * Nat.factorial n

end

end A351984.P7430767575590555704

/-! ## A351984.P18330424606159321151

`∏[xor(n+1, floor(n/5))]`
-/

namespace A351984.P18330424606159321151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) ⌊(n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A351984.P18330424606159321151

/-!
# A351985: If n = abcd... in decimal, a(n) = |a^3 - b^3 + c^3 - d^3 + ...|.

The programs for A351985, there is no canonical definition to state claims against.
-/

/-! ## A351985.P434550254438624232

`A376270(n%A161409(3*(n+1)))`
-/

namespace A351985.P434550254438624232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376270 (Int.tmod (n : ℤ) (A161409 (3 * (n + 1)))).toNat

end

end A351985.P434550254438624232

/-! ## A351985.P8934238922317509271

`C(∑{digits}[n, #^3], A062378(A176639(n)))`
-/

namespace A351985.P8934238922317509271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x ^ 3).sum (A062378 (A176639 n).toNat).toNat

end

end A351985.P8934238922317509271

/-! ## A351985.P11294581070017644702

`A055012(n)-A000122(A117845(n))`
-/

namespace A351985.P11294581070017644702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055012 n - A000122 (A117845 n).toNat

end

end A351985.P11294581070017644702

/-! ## A351985.P9948758855395024482

`A055012(n)*A293388(A390736(n))`
-/

namespace A351985.P9948758855395024482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055012 n * A293388 (A390736 n).toNat

end

end A351985.P9948758855395024482

/-! ## A351985.P3039132948160414795

`A007376(n)^A063438(A005176(n))`
-/

namespace A351985.P3039132948160414795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007376 n : ℚ) ^ (A063438 (A005176 n).toNat : ℤ)

end

end A351985.P3039132948160414795

/-!
# A351987: Numbers with factorial base expansion digits in nonincreasing order.

The programs for A351987, there is no canonical definition to state claims against.
-/

/-! ## A351987.P13151323587053296279

`eq[1, A381770(n)]`
-/

namespace A351987.P13151323587053296279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381770 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A351987.P13151323587053296279

/-! ## A351987.P6899040463309322533

`eq[n, A381771(n)]`
-/

namespace A351987.P6899040463309322533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A351987.P6899040463309322533

/-! ## A351987.P13684138219398439344

`eq[n, A351988(n)]`
-/

namespace A351987.P13684138219398439344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351988 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A351987.P13684138219398439344

/-! ## A351987.P17914616755299053110

`record[A005843(n)-A351988(n)]`
-/

namespace A351987.P17914616755299053110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n - A351988 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351987.P17914616755299053110

/-! ## A351987.P6754560460888395939

`lt[A351988(n), A000027(n+1)]`
-/

namespace A351987.P6754560460888395939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351988 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A351987.P6754560460888395939

/-! ## A351987.P3681375496839863684

`A351988(lt[A351988(n), n+1])`
-/

namespace A351987.P3681375496839863684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351988 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351988 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A351987.P3681375496839863684

/-! ## A351987.P17004951397217686646

`record[A008588(n)-A008587(A351988(n))]`
-/

namespace A351987.P17004951397217686646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 n - A008587 (A351988 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351987.P17004951397217686646

/-! ## A351987.P5956668087819049632

`record[n-A351988(A064680(n))]`
-/

namespace A351987.P5956668087819049632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A351988 (A064680 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351987.P5956668087819049632

/-! ## A351987.P13211781056091210055

`record[n-A351988(A006370(n))]`
-/

namespace A351987.P13211781056091210055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A351988 (A006370 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351987.P13211781056091210055

/-!
# A351989: Fibonacci(p-J(p,5)) mod p^3, where p is the n-th prime and J is the Jacobi symbol.

The programs for A351989, there is no canonical definition to state claims against.
-/

/-! ## A351989.P1364982841572424943

`p?[A011867(n)]*A092330(n+1)`
-/

namespace A351989.P1364982841572424943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011867 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A092330 (n + 1)

end

end A351989.P1364982841572424943

/-! ## A351989.P14535921790846378533

`p?[A019565(n)]*A092330(n+1)`
-/

namespace A351989.P14535921790846378533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A092330 (n + 1)

end

end A351989.P14535921790846378533

/-! ## A351989.P10739860118728771713

`p?[A077168(n)]*A092330(n+1)`
-/

namespace A351989.P10739860118728771713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077168 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A092330 (n + 1)

end

end A351989.P10739860118728771713

/-!
# A351990: Number of minimum edge covers of the complete graph K_n.

The programs for A351990, the canonical program `A351990.P2498827943485649658` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351990 has offset 1).

The definition of A351990 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A351990.P2498827943485649658

`∏[A093178(n+1)]*A057979(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A351990

/-- `∏[A093178(n+1)]*A057979(n+1)` -/
def P2498827943485649658.Spec : Prop :=
  ∀ n, P2498827943485649658.a n = A351990 (n + 1)

theorem P2498827943485649658.correct : P2498827943485649658.Spec := by
  intro n
  simp only [A351990, Nat.add_sub_cancel]

end A351990

/-! ## A351990.P4973641575839725459

`A001497(A008795(n))*A026741(n)`
-/

namespace A351990.P4973641575839725459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001497 (A008795 n).toNat * A026741 n

end

end A351990.P4973641575839725459

namespace A351990

/-- `A001497(A008795(n))*A026741(n)` -/
def P4973641575839725459.Spec : Prop :=
  ∀ n, P4973641575839725459.a n = A351990 (n + 1)

end A351990

/-! ## A351990.P16262644793367319445

`A001147(A028242(n))*A026741(n)`
-/

namespace A351990.P16262644793367319445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 (A028242 n).toNat * A026741 n

end

end A351990.P16262644793367319445

namespace A351990

/-- `A001147(A028242(n))*A026741(n)` -/
def P16262644793367319445.Spec : Prop :=
  ∀ n, P16262644793367319445.a n = A351990 (n + 1)

end A351990

/-! ## A351990.P13986794362796861758

`A000124(n)*A123023(n)-A055634(n)`
-/

namespace A351990.P13986794362796861758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n * A123023 n - A055634 n

end

end A351990.P13986794362796861758

namespace A351990

/-- `A000124(n)*A123023(n)-A055634(n)` -/
def P13986794362796861758.Spec : Prop :=
  ∀ n, P13986794362796861758.a n = A351990 (n + 1)

end A351990

/-! ## A351990.P9139498618309856968

`A123023(n+1)+A000217(n)*A123023(n)`
-/

namespace A351990.P9139498618309856968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123023 (n + 1) + A000217 n * A123023 n

end

end A351990.P9139498618309856968

namespace A351990

/-- `A123023(n+1)+A000217(n)*A123023(n)` -/
def P9139498618309856968.Spec : Prop :=
  ∀ n, P9139498618309856968.a n = A351990 (n + 1)

end A351990

/-! ## A351990.P12764641256880167566

`A390893(A024206(n+2))`
-/

namespace A351990.P12764641256880167566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390893 (A024206 (n + 2)).toNat

end

end A351990.P12764641256880167566

namespace A351990

/-- `A390893(A024206(n+2))` -/
def P12764641256880167566.Spec : Prop :=
  ∀ n, P12764641256880167566.a n = A351990 (n + 1)

end A351990

/-!
# A351991: Expansion of e.g.f. Product_{k>=1} 1/(1 - x^prime(k)/prime(k)!).

The programs for A351991, there is no canonical definition to state claims against.
-/

/-! ## A351991.P18108983448143196836

`A357526(A027261(n))`
-/

namespace A351991.P18108983448143196836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357526 (A027261 n).toNat

end

end A351991.P18108983448143196836

/-! ## A351991.P15011544171032671950

`A065712(Δ[A116485(n)])`
-/

namespace A351991.P15011544171032671950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116485 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065712 (f1 (n + 1) - f1 n).toNat

end

end A351991.P15011544171032671950

/-! ## A351991.P13107859769359196950

`A339219(n*A029963(n+1))`
-/

namespace A351991.P13107859769359196950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339219 ((n : ℤ) * A029963 (n + 1)).toNat

end

end A351991.P13107859769359196950

/-!
# A351992: Number of minimum edge covers in the n-vertex wheel graph.

The programs for A351992, the canonical program `A351992.P7224041903805318169` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A351992 has offset 1).

The definition of A351992 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A351992.P7224041903805318169

`ogf((x+5x^2+x^4-x^5)/(1-3x^2+3x^4-x^6))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A351992

/-- `ogf((x+5x^2+x^4-x^5)/(1-3x^2+3x^4-x^6))` -/
def P7224041903805318169.Spec : Prop :=
  ∀ n, P7224041903805318169.a n = A351992 (n + 1)

theorem P7224041903805318169.correct : P7224041903805318169.Spec := by
  intro n
  simp only [A351992, Nat.add_sub_cancel]

end A351992

/-! ## A351992.P8751017129503748290

`(3*(n+1)²+2*(n+1)-3*(-1)^(n+1)*n²-5)/8`
-/

namespace A351992.P8751017129503748290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * (n + 1) ^ 2 + 2 * (n + 1) : ℤ) - 3 * (-1) ^ (n + 1) * (n ^ 2 : ℤ) - 5 : ℚ) / 8

end

end A351992.P8751017129503748290

namespace A351992

/-- `(3*(n+1)²+2*(n+1)-3*(-1)^(n+1)*n²-5)/8` -/
def P8751017129503748290.Spec : Prop :=
  ∀ n, P8751017129503748290.a n = (A351992 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8751017129503748290.correct : P8751017129503748290.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A351992, Nat.add_sub_cancel, A351992.P8751017129503748290.a, A351992.P7224041903805318169.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A351992

/-! ## A351992.P17943942668383192977

`∑[2*n]-gcd(n, ∑[n])²`
-/

namespace A351992.P17943942668383192977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℤ)

end

end A351992.P17943942668383192977

namespace A351992

/-- `∑[2*n]-gcd(n, ∑[n])²` -/
def P17943942668383192977.Spec : Prop :=
  ∀ n, P17943942668383192977.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P10016315030220637726

`∑[2*n]-(lcm(2, n)/2)²`
-/

namespace A351992.P10016315030220637726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - ((Nat.lcm 2 n : ℚ) / 2) ^ 2

end

end A351992.P10016315030220637726

namespace A351992

/-- `∑[2*n]-(lcm(2, n)/2)²` -/
def P10016315030220637726.Spec : Prop :=
  ∀ n, P10016315030220637726.a n = (A351992 (n + 1) : ℚ)

end A351992

/-! ## A351992.P7409322657748422534

`(n+1)*n-lcm(4, n²)/4`
-/

namespace A351992.P7409322657748422534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * n : ℚ) - (Nat.lcm 4 (n ^ 2) : ℚ) / 4

end

end A351992.P7409322657748422534

namespace A351992

/-- `(n+1)*n-lcm(4, n²)/4` -/
def P7409322657748422534.Spec : Prop :=
  ∀ n, P7409322657748422534.a n = (A351992 (n + 1) : ℚ)

end A351992

/-! ## A351992.P749076631607895641

`n²+n-A168077(n)`
-/

namespace A351992.P749076631607895641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + n : ℤ) - A168077 n

end

end A351992.P749076631607895641

namespace A351992

/-- `n²+n-A168077(n)` -/
def P749076631607895641.Spec : Prop :=
  ∀ n, P749076631607895641.a n = A351992 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P749076631607895641.correct : P749076631607895641.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A351992, Nat.add_sub_cancel, A351992.P749076631607895641.a, A351992.P7224041903805318169.a, A168077, A168077.P7958937707597585952.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 5, 0, 1, -1] [1, 0, -3, 0, 3, 0, -1] [1] [1, 0, -3, 0, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A351992

/-! ## A351992.P12158716412533676206

`A002378(n)-A026741(n)²`
-/

namespace A351992.P12158716412533676206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n - A026741 n ^ 2

end

end A351992.P12158716412533676206

namespace A351992

/-- `A002378(n)-A026741(n)²` -/
def P12158716412533676206.Spec : Prop :=
  ∀ n, P12158716412533676206.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P7395448637889450970

`A144391(n+1)%A014255(n)`
-/

namespace A351992.P7395448637889450970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144391 (n + 1)) (A014255 n)

end

end A351992.P7395448637889450970

namespace A351992

/-- `A144391(n+1)%A014255(n)` -/
def P7395448637889450970.Spec : Prop :=
  ∀ n, P7395448637889450970.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P11428753644443324786

`A240134(n+1)+A142150(n)²`
-/

namespace A351992.P11428753644443324786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240134 (n + 1) + A142150 n ^ 2

end

end A351992.P11428753644443324786

namespace A351992

/-- `A240134(n+1)+A142150(n)²` -/
def P11428753644443324786.Spec : Prop :=
  ∀ n, P11428753644443324786.a n = A351992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11428753644443324786.correct : P11428753644443324786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A351992] [A351992.P11428753644443324786.a, A351992.P7224041903805318169.a] [A142150, A142150.P17187063318547882225.a, A240134, A240134.P1427659284845399540.a]

end A351992

/-! ## A351992.P11843007896306182513

`(A066043(n+1)-A026741(n))*A026741(n)`
-/

namespace A351992.P11843007896306182513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A066043 (n + 1) - A026741 n) * A026741 n

end

end A351992.P11843007896306182513

namespace A351992

/-- `(A066043(n+1)-A026741(n))*A026741(n)` -/
def P11843007896306182513.Spec : Prop :=
  ∀ n, P11843007896306182513.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P7935519564407535488

`(A109043(n+1)-A026741(n))*A026741(n)`
-/

namespace A351992.P7935519564407535488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109043 (n + 1) - A026741 n) * A026741 n

end

end A351992.P7935519564407535488

namespace A351992

/-- `(A109043(n+1)-A026741(n))*A026741(n)` -/
def P7935519564407535488.Spec : Prop :=
  ∀ n, P7935519564407535488.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P6572614509307557266

`(A008585(n+1)-A165367(n))*A026741(n)`
-/

namespace A351992.P6572614509307557266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008585 (n + 1) - A165367 n) * A026741 n

end

end A351992.P6572614509307557266

namespace A351992

/-- `(A008585(n+1)-A165367(n))*A026741(n)` -/
def P6572614509307557266.Spec : Prop :=
  ∀ n, P6572614509307557266.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P13162172076654059740

`A002378(n)-A181318(2*n)`
-/

namespace A351992.P13162172076654059740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n - A181318 (2 * n)

end

end A351992.P13162172076654059740

namespace A351992

/-- `A002378(n)-A181318(2*n)` -/
def P13162172076654059740.Spec : Prop :=
  ∀ n, P13162172076654059740.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P2409721633681445952

`A002620(A114752(n+1))-A008794(n)`
-/

namespace A351992.P2409721633681445952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A114752 (n + 1)).toNat - A008794 n

end

end A351992.P2409721633681445952

namespace A351992

/-- `A002620(A114752(n+1))-A008794(n)` -/
def P2409721633681445952.Spec : Prop :=
  ∀ n, P2409721633681445952.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P5308988039931686310

`∑{#}[n-1, (floor(n/2)+n)*(floor(n/2)-#)+1]`
-/

namespace A351992.P5308988039931686310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((⌊(n : ℚ) / 2⌋ + (n : ℤ)) * (⌊(n : ℚ) / 2⌋ - (k : ℤ)) + 1)

end

end A351992.P5308988039931686310

namespace A351992

/-- `∑{#}[n-1, (floor(n/2)+n)*(floor(n/2)-#)+1]` -/
def P5308988039931686310.Spec : Prop :=
  ∀ n, P5308988039931686310.a n = A351992 (n + 1)

end A351992

/-! ## A351992.P361750674713863248

`A083381(A092530(n))`
-/

namespace A351992.P361750674713863248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083381 (A092530 n).toNat

end

end A351992.P361750674713863248

namespace A351992

/-- `A083381(A092530(n))` -/
def P361750674713863248.Spec : Prop :=
  ∀ n, P361750674713863248.a n = A351992 (n + 1)

end A351992

/-!
# A351995: Square array A(n, k), n, k >= 0, read by antidiagonals upwards; A(n, k) = Sum_{ i >= 0 } b_i * 2^(k*i) where n = Sum_{ i >= 0 } b_i * 2^i.

The programs for A351995, there is no canonical definition to state claims against.
-/

/-! ## A351995.P17559350471477573998

`A001221(C(A098550(n+1), A277504(n)))`
-/

namespace A351995.P17559350471477573998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.choose (A098550 (n + 1)).toNat (A277504 n).toNat)

end

end A351995.P17559350471477573998

/-! ## A351995.P13363634697652339758

`A264620(A208913(n+2))`
-/

namespace A351995.P13363634697652339758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264620 (A208913 (n + 2)).toNat

end

end A351995.P13363634697652339758

/-! ## A351995.P4772517519469529899

`A333632(A048790(n+2)-1)`
-/

namespace A351995.P4772517519469529899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333632 (A048790 (n + 2) - 1).toNat

end

end A351995.P4772517519469529899

/-! ## A351995.P14572278557179885339

`A196564(A230675(n+1)+6)`
-/

namespace A351995.P14572278557179885339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 (A230675 (n + 1) + 6).toNat

end

end A351995.P14572278557179885339

/-! ## A351995.P11287594333936160612

`A057945(A187558(n+1))`
-/

namespace A351995.P11287594333936160612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057945 (A187558 (n + 1)).toNat

end

end A351995.P11287594333936160612

/-!
# A351996: A chain reaction sequence: a digit d1 from a(n) is expelled towards a(n+1) where it hits a digit d2 [from a(n+1)] and replaces it; d2 in turn is expelled towards a(n+2), hits a digit d3 there and replaces it; d3 in turn is expelled towards a(n+3), hits a digit there, and replaces it; d4 is expelled... etc. At the end of the chain reaction, only prime numbers will be left. This is the lexicographically earliest sequence of distinct positive integers with this property.

The programs for A351996, there is no canonical definition to state claims against.
-/

/-! ## A351996.P14095168144640502164

`eq[A002851(A061358(n+2)), A007954(n)]`
-/

namespace A351996.P14095168144640502164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002851 (A061358 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A351996.P14095168144640502164

/-! ## A351996.P15831225236608187674

`∩[A250040(n+1), A055649(n)]`
-/

namespace A351996.P15831225236608187674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055649 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A351996.P15831225236608187674

/-!
# A351997: A chain reaction sequence: a digit d1 from a(n) is expelled towards a(n+1) where it hits a digit d2 [from a(n+1)] and replaces it; d2 in turn is expelled towards a(n+2), hits a digit d3 there and replaces it; d3 in turn is expelled towards a(n+3), hits a digit there, and replaces it; d4 is expelled... etc. At the end of the chain reaction, only odd numbers will be left. This is the lexicographically earliest sequence of distinct positive integers with this property.

The programs for A351997, there is no canonical definition to state claims against.
-/

/-! ## A351997.P12476426599925835865

`A292690(eq[A264945(n+1), A368711(n+1)])`
-/

namespace A351997.P12476426599925835865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292690 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A351997.P12476426599925835865

/-! ## A351997.P11062357836412452913

`A275536(A392604(n+2))`
-/

namespace A351997.P11062357836412452913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275536 (A392604 (n + 2)).toNat

end

end A351997.P11062357836412452913

/-!
# A351999: A chain reaction sequence: a digit d1 from a(n) is expelled towards a(n+1) where it hits a digit d2 [from a(n+1)] and replaces it; d2 in turn is expelled towards a(n+2), hits a digit d3 there and replaces it; d3 in turn is expelled towards a(n+3), hits a digit there, and replaces it; d4 is expelled... etc. At the end of the chain reaction, only Fibonacci numbers will be left. This is the lexicographically earliest sequence of distinct positive integers with this property.

The programs for A351999, there is no canonical definition to state claims against.
-/

/-! ## A351999.P10112635443671959951

`record[gcd(A226195(n+1), A236987(n+1))]`
-/

namespace A351999.P10112635443671959951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A226195 (n + 1)) (A236987 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A351999.P10112635443671959951

/-! ## A351999.P12018339599266194606

`A368155(A001333(n))+A000035(n)`
-/

namespace A351999.P12018339599266194606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368155 (A001333 n).toNat + A000035 n

end

end A351999.P12018339599266194606

