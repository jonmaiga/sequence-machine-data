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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A216800: T(n,k)=Number of permutations of an nXk array with each element moving exactly one horizontally or vertically and without 2-loops.

The programs for A216800, there is no canonical definition to state claims against.
-/

/-! ## A216800.P15077144373766705462

`A215462(4*A300380(n+1))`
-/

namespace A216800.P15077144373766705462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215462 (4 * A300380 (n + 1)).toNat

end

end A216800.P15077144373766705462

/-! ## A216800.P2477772364005282767

`A006666(A300089(n+1)^A034852(n))`
-/

namespace A216800.P2477772364005282767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (SequenceMachineLib.roundAway ((A300089 (n + 1) : ℚ) ^ (A034852 n : ℤ))).toNat

end

end A216800.P2477772364005282767

/-! ## A216800.P4719502633997858070

`A032741(A300089(n+1)^A034852(n))`
-/

namespace A216800.P4719502633997858070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (SequenceMachineLib.roundAway ((A300089 (n + 1) : ℚ) ^ (A034852 n : ℤ))).toNat

end

end A216800.P4719502633997858070

/-! ## A216800.P7681958079847491294

`A243503(A300089(n+1)^A034852(n))`
-/

namespace A216800.P7681958079847491294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243503 (SequenceMachineLib.roundAway ((A300089 (n + 1) : ℚ) ^ (A034852 n : ℤ))).toNat

end

end A216800.P7681958079847491294

/-! ## A216800.P13563679615440847620

`and(A001223(A203984(n+1)), A124975(n+1))`
-/

namespace A216800.P13563679615440847620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001223 (A203984 (n + 1)).toNat) (A124975 (n + 1))

end

end A216800.P13563679615440847620

/-!
# A216801: a(n) = 13*a(n-1) - 65*a(n-2) + 156*a(n-3) - 182*a(n-4) + 91*a(n-5) - 13*a(n-6).

The programs for A216801, the canonical program `A216801.P13511102156190236656` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216801 has offset 1).

The definition of A216801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216801.P13511102156190236656

`ogf((2-48x+299x^2-689x^3+520x^4-52x^5)/(1-13x+65x^2-156x^3+182x^4-91x^5+13x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216801

/-- `ogf((2-48x+299x^2-689x^3+520x^4-52x^5)/(1-13x+65x^2-156x^3+182x^4-91x^5+13x^6))` -/
def P13511102156190236656.Spec : Prop :=
  ∀ n, P13511102156190236656.a n = A216801 (n + 1)

theorem P13511102156190236656.correct : P13511102156190236656.Spec := by
  intro n
  simp only [A216801, Nat.add_sub_cancel]

end A216801

/-!
# A216802: Govindarajan's triangle F arising in enumeration of multi-dimensional partitions, read by rows.

The programs for A216802, there is no canonical definition to state claims against.
-/

/-! ## A216802.P9037928454953435032

`A216806(A091018(n))+char[19]`
-/

namespace A216802.P9037928454953435032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216806 (A091018 n).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A216802.P9037928454953435032

/-! ## A216802.P1617524624288970829

`A216806(A056536(n+1)-1)+char[A038943(3*(n+1))]`
-/

namespace A216802.P1617524624288970829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038943 (3 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216806 (A056536 (n + 1) - 1).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A216802.P1617524624288970829

/-! ## A216802.P5596168540512561547

`A216806(A056536(n+1)-1)+char[A038957(3*(n+1))]`
-/

namespace A216802.P5596168540512561547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038957 (3 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216806 (A056536 (n + 1) - 1).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A216802.P5596168540512561547

/-! ## A216802.P12543797380756780268

`A316869(A029120(n))+A216806(A091018(n))`
-/

namespace A216802.P12543797380756780268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316869 (A029120 n).toNat + A216806 (A091018 n).toNat

end

end A216802.P12543797380756780268

/-!
# A216803: Govindarajan's triangle C arising in enumeration of multi-dimensional partitions, read by rows.

The programs for A216803, there is no canonical definition to state claims against.
-/

/-! ## A216803.P2903674499557189537

`A004525(A316649(n*A061906(n)))`
-/

namespace A216803.P2903674499557189537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A316649 ((n : ℤ) * A061906 n).toNat).toNat

end

end A216803.P2903674499557189537

/-!
# A216806: Govindarajan's triangle C-hat arising in enumeration of multi-dimensional partitions, read by rows.

The programs for A216806, there is no canonical definition to state claims against.
-/

/-! ## A216806.P7911365868040200791

`A216807(A056537(n+1)-1)`
-/

namespace A216806.P7911365868040200791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216807 (A056537 (n + 1) - 1).toNat

end

end A216806.P7911365868040200791

/-! ## A216806.P6353190298406098066

`∑{d}[A327027(n), A194980(#)]-char[12]`
-/

namespace A216806.P6353190298406098066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327027 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A194980 d - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A216806.P6353190298406098066

/-! ## A216806.P495809341348466799

`A290776(n)-A102683(A006822(n))`
-/

namespace A216806.P495809341348466799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290776 n - A102683 (A006822 n).toNat

end

end A216806.P495809341348466799

/-! ## A216806.P5513626132638059975

`A290776(n)-A185284(A055922(n))`
-/

namespace A216806.P5513626132638059975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290776 n - A185284 (A055922 n).toNat

end

end A216806.P5513626132638059975

/-! ## A216806.P4039119011283150470

`A290776(n)-A185284(A349061(n))`
-/

namespace A216806.P4039119011283150470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290776 n - A185284 (A349061 n).toNat

end

end A216806.P4039119011283150470

/-!
# A216807: Govindarajan's triangle F-hat arising in enumeration of multi-dimensional partitions, read by rows.

The programs for A216807, there is no canonical definition to state claims against.
-/

/-! ## A216807.P17067673451264351650

`A216806(A091018(n))`
-/

namespace A216807.P17067673451264351650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216806 (A091018 n).toNat

end

end A216807.P17067673451264351650

/-! ## A216807.P8879116691989879978

`A216802(n+1)-A185037(A257493(n))`
-/

namespace A216807.P8879116691989879978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216802 (n + 1) - A185037 (A257493 n).toNat

end

end A216807.P8879116691989879978

/-!
# A216810: Total number of components of the fruitful tree A_n(y_n).

The programs for A216810, there is no canonical definition to state claims against.
-/

/-! ## A216810.P18073866074869142305

`A060018(A188917(n²+1))`
-/

namespace A216810.P18073866074869142305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060018 (A188917 (n ^ 2 + 1)).toNat

end

end A216810.P18073866074869142305

/-! ## A216810.P8523862181910574839

`A000267(A102223(n))+n-1`
-/

namespace A216810.P8523862181910574839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A102223 n).toNat + ((n : ℤ) - 1)

end

end A216810.P8523862181910574839

/-!
# A216811: Total number of components of the fruitful tree A_n(d_n).

The programs for A216811, there is no canonical definition to state claims against.
-/

/-! ## A216811.P8335455893842199540

`n*A055086(A182100(n))`
-/

namespace A216811.P8335455893842199540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A055086 (A182100 n).toNat

end

end A216811.P8335455893842199540

/-! ## A216811.P6552827502174494208

`n*A273432(A381772(n))`
-/

namespace A216811.P6552827502174494208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A273432 (A381772 n).toNat

end

end A216811.P6552827502174494208

/-!
# A216812: Smallest positive number divisible by n whose decimal expansion has the form 22...200...0.

The programs for A216812, there is no canonical definition to state claims against.
-/

/-! ## A216812.P14001443459115356710

`lcm(A078241(n+1), A216479(A032567(n+1)))`
-/

namespace A216812.P14001443459115356710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A078241 (n + 1)) (A216479 (A032567 (n + 1)).toNat)

end

end A216812.P14001443459115356710

/-! ## A216812.P8736899234176751405

`lcm(A078243(2*(n+1))/2, A216481(A032567(n+1)))`
-/

namespace A216812.P8736899234176751405
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((A078243 (2 * (n + 1)) : ℚ) / 2)) (A216481 (A032567 (n + 1)).toNat)

end

end A216812.P8736899234176751405

/-! ## A216812.P11544521465866690950

`lcm(A078245(3*(n+1))/3, A216485(A032567(n+1)))`
-/

namespace A216812.P11544521465866690950
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((A078245 (3 * (n + 1)) : ℚ) / 3)) (A216485 (A032567 (n + 1)).toNat)

end

end A216812.P11544521465866690950

/-! ## A216812.P5741201047385468253

`lcm(A000027(A078241(n+1)), A216479(n+1))`
-/

namespace A216812.P5741201047385468253
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000027 (A078241 (n + 1)).toNat) (A216479 (n + 1))

end

end A216812.P5741201047385468253

/-!
# A216813: Sum of tail length of S over all 2^n strings S consisting of n 2's and 3's.

The programs for A216813, there is no canonical definition to state claims against.
-/

/-! ## A216813.P16325032762528772498

`A094005(n+1)-(n+1)*2^(n+1)`
-/

namespace A216813.P16325032762528772498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094005 (n + 1) - ((n + 1) * 2 ^ (n + 1) : ℤ)

end

end A216813.P16325032762528772498

/-! ## A216813.P11569089627641178427

`A094005(n+1)%A176900(n)`
-/

namespace A216813.P11569089627641178427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094005 (n + 1)) (A176900 n)

end

end A216813.P11569089627641178427

/-!
# A216814: Given n and a constant C, define a sequence b(m) by the recurrence in the comments; a(n) = smallest positive integer C such that for some prime p the denominators of all b(m) are powers of p (conjectured).

The programs for A216814, there is no canonical definition to state claims against.
-/

/-! ## A216814.P13095795762232387955

`A275325(4*A276586(n))`
-/

namespace A216814.P13095795762232387955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275325 (4 * A276586 n).toNat

end

end A216814.P13095795762232387955

/-! ## A216814.P13625991771608053884

`record[A335866(A242119(n+1))]`
-/

namespace A216814.P13625991771608053884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335866 (A242119 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216814.P13625991771608053884

/-!
# A216815: Primes congruent to 1 or 9 mod 20.

The programs for A216815, the canonical program `A216815.P15216159589608017189` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216815 has offset 1).

The definition of A216815 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216815.P15216159589608017189

`p?[or(2, 5*n)-1]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216815

/-- `p?[or(2, 5*n)-1]` -/
def P15216159589608017189.Spec : Prop :=
  ∀ n, P15216159589608017189.a n = A216815 (n + 1)

theorem P15216159589608017189.correct : P15216159589608017189.Spec := by
  intro n
  simp only [A216815, Nat.add_sub_cancel]

end A216815

/-! ## A216815.P15696549844979294976

`p?[xor(1, 9*n)+n]`
-/

namespace A216815.P15696549844979294976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (9 * n) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A216815.P15696549844979294976

namespace A216815

/-- `p?[xor(1, 9*n)+n]` -/
def P15696549844979294976.Spec : Prop :=
  ∀ n, (P15696549844979294976.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P7751393139626776068

`p?[and(10*n+1, -3)]`
-/

namespace A216815.P7751393139626776068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (10 * n + 1 : ℤ) (-3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216815.P7751393139626776068

namespace A216815

/-- `p?[and(10*n+1, -3)]` -/
def P7751393139626776068.Spec : Prop :=
  ∀ n, P7751393139626776068.a n = A216815 (n + 1)

end A216815

/-! ## A216815.P13621830554911297095

`p?[(-1)^n+10*n]`
-/

namespace A216815.P13621830554911297095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n + (10 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216815.P13621830554911297095

namespace A216815

/-- `p?[(-1)^n+10*n]` -/
def P13621830554911297095.Spec : Prop :=
  ∀ n, P13621830554911297095.a n = A216815 (n + 1)

end A216815

/-! ## A216815.P13164982256326274731

`∪[A106963(n+2), A047650(n)]`
-/

namespace A216815.P13164982256326274731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106963 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047650 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P13164982256326274731

namespace A216815

/-- `∪[A106963(n+2), A047650(n)]` -/
def P13164982256326274731.Spec : Prop :=
  ∀ n, (P13164982256326274731.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P15832187822863220843

`A033205(2+n)`
-/

namespace A216815.P15832187822863220843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033205 (2 + n)

end

end A216815.P15832187822863220843

namespace A216815

/-- `A033205(2+n)` -/
def P15832187822863220843.Spec : Prop :=
  ∀ n, P15832187822863220843.a n = A216815 (n + 1)

end A216815

/-! ## A216815.P8402889323533705144

`∩[A008846(n+1), A045468(n+1)]`
-/

namespace A216815.P8402889323533705144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P8402889323533705144

namespace A216815

/-- `∩[A008846(n+1), A045468(n+1)]` -/
def P8402889323533705144.Spec : Prop :=
  ∀ n, (P8402889323533705144.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P3267243326512564834

`∩[A002144(n+1), A045468(n+1)]`
-/

namespace A216815.P3267243326512564834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P3267243326512564834

namespace A216815

/-- `∩[A002144(n+1), A045468(n+1)]` -/
def P3267243326512564834.Spec : Prop :=
  ∀ n, (P3267243326512564834.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P2873877037678434703

`∩[A002313(n+1), A045468(n+1)]`
-/

namespace A216815.P2873877037678434703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P2873877037678434703

namespace A216815

/-- `∩[A002313(n+1), A045468(n+1)]` -/
def P2873877037678434703.Spec : Prop :=
  ∀ n, (P2873877037678434703.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P5027550056644506765

`∩[A002144(n+1), A064739(n+1)]`
-/

namespace A216815.P5027550056644506765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064739 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P5027550056644506765

namespace A216815

/-- `∩[A002144(n+1), A064739(n+1)]` -/
def P5027550056644506765.Spec : Prop :=
  ∀ n, (P5027550056644506765.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P16810429670347260695

`∩[A002144(n+2), A038872(n+2)]`
-/

namespace A216815.P16810429670347260695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038872 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P16810429670347260695

namespace A216815

/-- `∩[A002144(n+2), A038872(n+2)]` -/
def P16810429670347260695.Spec : Prop :=
  ∀ n, (P16810429670347260695.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P9409862247887377790

`∩[A002313(n+2), A038872(n+2)]`
-/

namespace A216815.P9409862247887377790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038872 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P9409862247887377790

namespace A216815

/-- `∩[A002313(n+2), A038872(n+2)]` -/
def P9409862247887377790.Spec : Prop :=
  ∀ n, (P9409862247887377790.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P7512472580968710894

`∩[A002144(n+1), A076518(n+1)]`
-/

namespace A216815.P7512472580968710894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076518 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P7512472580968710894

namespace A216815

/-- `∩[A002144(n+1), A076518(n+1)]` -/
def P7512472580968710894.Spec : Prop :=
  ∀ n, (P7512472580968710894.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P7759101990362635691

`∩[A045468(n+1), A055025(n+1)]`
-/

namespace A216815.P7759101990362635691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P7759101990362635691

namespace A216815

/-- `∩[A045468(n+1), A055025(n+1)]` -/
def P7759101990362635691.Spec : Prop :=
  ∀ n, (P7759101990362635691.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P7866174750630511617

`∩[A045468(n+1), A230779(n+1)]`
-/

namespace A216815.P7866174750630511617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P7866174750630511617

namespace A216815

/-- `∩[A045468(n+1), A230779(n+1)]` -/
def P7866174750630511617.Spec : Prop :=
  ∀ n, (P7866174750630511617.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P16649789721952696281

`∩[A064739(n+1), A230779(n+1)]`
-/

namespace A216815.P16649789721952696281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P16649789721952696281

namespace A216815

/-- `∩[A064739(n+1), A230779(n+1)]` -/
def P16649789721952696281.Spec : Prop :=
  ∀ n, (P16649789721952696281.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P9893579034091169274

`∩[A076518(n+1), A230779(n+1)]`
-/

namespace A216815.P9893579034091169274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076518 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P9893579034091169274

namespace A216815

/-- `∩[A076518(n+1), A230779(n+1)]` -/
def P9893579034091169274.Spec : Prop :=
  ∀ n, (P9893579034091169274.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P8998124442137710158

`∩[A139513(n+1), A230779(n+1)]`
-/

namespace A216815.P8998124442137710158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P8998124442137710158

namespace A216815

/-- `∩[A139513(n+1), A230779(n+1)]` -/
def P8998124442137710158.Spec : Prop :=
  ∀ n, (P8998124442137710158.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P5914375503894181683

`∩[A002144(n+1), A023173(n+1)]`
-/

namespace A216815.P5914375503894181683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023173 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P5914375503894181683

namespace A216815

/-- `∩[A002144(n+1), A023173(n+1)]` -/
def P5914375503894181683.Spec : Prop :=
  ∀ n, (P5914375503894181683.a n : ℤ) = A216815 (n + 1)

end A216815

/-! ## A216815.P17452917438486997770

`∩[A003653(n+1), A045468(n+1)]`
-/

namespace A216815.P17452917438486997770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216815.P17452917438486997770

namespace A216815

/-- `∩[A003653(n+1), A045468(n+1)]` -/
def P17452917438486997770.Spec : Prop :=
  ∀ n, (P17452917438486997770.a n : ℤ) = A216815 (n + 1)

end A216815

/-!
# A216819: Number of simply 8-connected polyominoes of site-perimeter n.

The programs for A216819, there is no canonical definition to state claims against.
-/

/-! ## A216819.P11947731744944644343

`A216820(n+4)-A216805(A208164(n+2))`
-/

namespace A216819.P11947731744944644343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216820 (n + 4) - A216805 (A208164 (n + 2)).toNat

end

end A216819.P11947731744944644343

/-!
# A216820: Number of polyominoes of site-perimeter n with 8-holes allowed.

The programs for A216820, there is no canonical definition to state claims against.
-/

/-! ## A216820.P6399016354594665283

`A216819(A004914(n+1)+4)`
-/

namespace A216820.P6399016354594665283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216819 (A004914 (n + 1) + 4).toNat

end

end A216820.P6399016354594665283

/-! ## A216820.P12746171268192130034

`A216819(n+4)%A229542(n+1)`
-/

namespace A216820.P12746171268192130034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A216819 (n + 4)) (A229542 (n + 1))

end

end A216820.P12746171268192130034

/-! ## A216820.P15291658042612601656

`A216819(n+4)+A000038(A017928(n))`
-/

namespace A216820.P15291658042612601656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216819 (n + 4) + A000038 (A017928 n).toNat

end

end A216820.P15291658042612601656

/-! ## A216820.P9310056496528257707

`A216819(n+4)+A073490(A000142(n))`
-/

namespace A216820.P9310056496528257707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216819 (n + 4) + A073490 (A000142 n).toNat

end

end A216820.P9310056496528257707

/-!
# A216821: Number of standardized 4-connected side polyominoes of inner site-perimeter n.

The programs for A216821, there is no canonical definition to state claims against.
-/

/-! ## A216821.P5385365752071209764

`A219842(A150807(n))`
-/

namespace A216821.P5385365752071209764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219842 (A150807 n).toNat

end

end A216821.P5385365752071209764

/-!
# A216822: Numbers n such that 2^n == 2 (mod n*(n+1)).

The programs for A216822, there is no canonical definition to state claims against.
-/

/-! ## A216822.P13966427141148947925

`filter[A375793(1+n), A290098(#)]`
-/

namespace A216822.P13966427141148947925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A290098 (f1 j).toNat = 1) n)

end

end A216822.P13966427141148947925

/-! ## A216822.P12824283764217311866

`∩[A039955(n+1), A375793(n+1)]`
-/

namespace A216822.P12824283764217311866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P12824283764217311866

/-! ## A216822.P15486894257437793114

`∩[A375793(n+1), A016813(n)]`
-/

namespace A216822.P15486894257437793114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P15486894257437793114

/-! ## A216822.P16962126628390090044

`∩[A003658(n+1), A375793(n+1)]`
-/

namespace A216822.P16962126628390090044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003658 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P16962126628390090044

/-! ## A216822.P13082483092370463541

`∩[A007674(n+1), A375793(n+1)]`
-/

namespace A216822.P13082483092370463541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007674 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P13082483092370463541

/-! ## A216822.P9573283682570643980

`∩[A081083(n+1), A375793(n+1)]`
-/

namespace A216822.P9573283682570643980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081083 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P9573283682570643980

/-! ## A216822.P3516718377044530521

`∩[A079523(n+1), A375793(n+1)]`
-/

namespace A216822.P3516718377044530521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P3516718377044530521

/-! ## A216822.P11095066780274462907

`∩[A277549(n+1), A375793(n+1)]`
-/

namespace A216822.P11095066780274462907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P11095066780274462907

/-! ## A216822.P12351690305878590424

`∩[A304868(n+1), A375793(n+1)]`
-/

namespace A216822.P12351690305878590424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304868 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P12351690305878590424

/-! ## A216822.P4949643917069774659

`∩[A344314(n+1), A375793(n+1)]`
-/

namespace A216822.P4949643917069774659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344314 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P4949643917069774659

/-! ## A216822.P10355462896408529966

`∩[A369166(n+1), A375793(n+1)]`
-/

namespace A216822.P10355462896408529966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P10355462896408529966

/-! ## A216822.P6707389681101324187

`∩[A369211(n+1), A375793(n+1)]`
-/

namespace A216822.P6707389681101324187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369211 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P6707389681101324187

/-! ## A216822.P2250739556325827630

`∩[A358817(n+1), A375793(n+1)]`
-/

namespace A216822.P2250739556325827630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358817 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P2250739556325827630

/-! ## A216822.P738633835576121732

`∩[A026448(n+1), A375793(n+1)]`
-/

namespace A216822.P738633835576121732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026448 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P738633835576121732

/-! ## A216822.P3530114574367507239

`∩[A047438(n+1), A375793(n+1)]`
-/

namespace A216822.P3530114574367507239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047438 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P3530114574367507239

/-! ## A216822.P9653218054154088598

`∩[A047478(n+1), A375793(n+1)]`
-/

namespace A216822.P9653218054154088598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047478 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P9653218054154088598

/-! ## A216822.P1499613378014051149

`∩[A047610(n+1), A375793(n+1)]`
-/

namespace A216822.P1499613378014051149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P1499613378014051149

/-! ## A216822.P5657519341792246232

`∩[A047616(n+1), A375793(n+1)]`
-/

namespace A216822.P5657519341792246232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047616 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P5657519341792246232

/-! ## A216822.P11125127434130389481

`∩[A047619(n+1), A375793(n+1)]`
-/

namespace A216822.P11125127434130389481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P11125127434130389481

/-! ## A216822.P16005950112208077936

`∩[A375793(n+1), A398166(n+1)]`
-/

namespace A216822.P16005950112208077936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398166 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216822.P16005950112208077936

/-!
# A216823: Prime factors of Giuga numbers A007850 with 8 or fewer prime divisors.

The programs for A216823, there is no canonical definition to state claims against.
-/

/-! ## A216823.P10480567445019335484

`eq[1, char[A236434(n+1)]]`
-/

namespace A216823.P10480567445019335484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236434 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216823.P10480567445019335484

/-! ## A216823.P1178935380649932015

`record[A104887(A210953(n+1)+n)]`
-/

namespace A216823.P1178935380649932015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104887 (A210953 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216823.P1178935380649932015

/-! ## A216823.P730542986180382428

`A000040(ceil(sqrt(A392071(3*n+1))))`
-/

namespace A216823.P730542986180382428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 ⌈Real.sqrt (A392071 (3 * n + 1) : ℝ)⌉.toNat

end

end A216823.P730542986180382428

/-! ## A216823.P14459121286914838907

`A175584(A043316(n+1))`
-/

namespace A216823.P14459121286914838907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175584 (A043316 (n + 1)).toNat

end

end A216823.P14459121286914838907

/-! ## A216823.P11108055484378016347

`eq[A030121(n), A051699(n)]`
-/

namespace A216823.P11108055484378016347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030121 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216823.P11108055484378016347

/-!
# A216824: Largest prime factor of the n-th Giuga number A007850(n).

The programs for A216824, there is no canonical definition to state claims against.
-/

/-! ## A216824.P8355003350399286908

`A236434(∑[A257923(n+1)])`
-/

namespace A216824.P8355003350399286908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257923 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236434 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A216824.P8355003350399286908

/-!
# A216825: Prime factors of the first 8 primary pseudoperfect numbers A054377.

The programs for A216825, there is no canonical definition to state claims against.
-/

/-! ## A216825.P15772800511993894708

`p?[∑[A105248(A286102(n+1))]]`
-/

namespace A216825.P15772800511993894708
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105248 (A286102 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216825.P15772800511993894708

/-! ## A216825.P6517481059948956883

`p?[∑[A102454(A073165(n))]]`
-/

namespace A216825.P6517481059948956883
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102454 (A073165 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216825.P6517481059948956883

/-! ## A216825.P7514785313008246107

`p?[lcm(A247180(n+1), A297323(n))]`
-/

namespace A216825.P7514785313008246107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A247180 (n + 1)) (A297323 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A216825.P7514785313008246107

/-! ## A216825.P10197511460492040559

`A000040(lt[A046752(3*(n+2)), A073759(2*(n+2))])`
-/

namespace A216825.P10197511460492040559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046752 (3 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073759 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A216825.P10197511460492040559

/-!
# A216826: Largest prime factor of the n-th primary pseudoperfect number A054377(n).

The programs for A216826, there is no canonical definition to state claims against.
-/

/-! ## A216826.P4639879847072113009

`A236433(A025706(n))`
-/

namespace A216826.P4639879847072113009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236433 (A025706 n).toNat

end

end A216826.P4639879847072113009

/-!
# A216827: Numbers whose squares can be written neither as a^2 + b^2, nor as a^2 + 2*b^2, nor as a^2 + 3*b^2, nor as a^2 + 7*b^2, with a > 0 and b > 0.

The programs for A216827, there is no canonical definition to state claims against.
-/

/-! ## A216827.P14259313278674292101

`sqrt(A216408(n+1))`
-/

namespace A216827.P14259313278674292101
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A216408 (n + 1) : ℝ)

end

end A216827.P14259313278674292101

/-! ## A216827.P2288480040468195295

`∏{p}[A216408(A068860(n+1)), #]`
-/

namespace A216827.P2288480040468195295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216408 (A068860 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A216827.P2288480040468195295

/-!
# A216828: Numbers whose squares can be written in all the four forms a^2 + b^2, a^2 + 2*b^2, a^2 + 3*b^2 and a^2 + 7*b^2, with a > 0 and b > 0.

The programs for A216828, there is no canonical definition to state claims against.
-/

/-! ## A216828.P17912103855991288069

`sqrt(A216682(n+1))`
-/

namespace A216828.P17912103855991288069
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A216682 (n + 1) : ℝ)

end

end A216828.P17912103855991288069

/-!
# A216829: 2*a(n) is the multiplicative order of 2 mod 3*(2n-1).

The programs for A216829, there is no canonical definition to state claims against.
-/

/-! ## A216829.P5938669776362813863

`A216833(n+1)/2`
-/

namespace A216829.P5938669776362813863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216833 (n + 1) : ℚ) / 2

end

end A216829.P5938669776362813863

/-! ## A216829.P8728616757051019299

`lcm(A047789(n), A055388(n+1))/2`
-/

namespace A216829.P8728616757051019299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A047789 n) (A055388 (n + 1)) : ℚ) / 2

end

end A216829.P8728616757051019299

/-! ## A216829.P14092620926153431869

`A336843(A243502(n+1))/2`
-/

namespace A216829.P14092620926153431869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336843 (A243502 (n + 1)).toNat : ℚ) / 2

end

end A216829.P14092620926153431869

/-! ## A216829.P4407206804959824184

`A336843(2*A064216(n+1))/2`
-/

namespace A216829.P4407206804959824184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336843 (2 * A064216 (n + 1)).toNat : ℚ) / 2

end

end A216829.P4407206804959824184

/-! ## A216829.P8728466185087973371

`A050976(3*n+1)`
-/

namespace A216829.P8728466185087973371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050976 (3 * n + 1)

end

end A216829.P8728466185087973371

/-! ## A216829.P13605182022623459264

`A002326(3*n+1)/2`
-/

namespace A216829.P13605182022623459264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002326 (3 * n + 1) : ℚ) / 2

end

end A216829.P13605182022623459264

/-! ## A216829.P14115295735626902945

`(A002326(A016777(n))-2)/2+1`
-/

namespace A216829.P14115295735626902945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002326 (A016777 n).toNat - 2 : ℚ) / 2 + 1

end

end A216829.P14115295735626902945

/-! ## A216829.P17948498698651558342

`A003569(3*n+1)`
-/

namespace A216829.P17948498698651558342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003569 (3 * n + 1)

end

end A216829.P17948498698651558342

/-! ## A216829.P4787759359485876588

`A053447(3*n+1)`
-/

namespace A216829.P4787759359485876588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053447 (3 * n + 1)

end

end A216829.P4787759359485876588

/-! ## A216829.P4650131596141937050

`A055388(3*n+2)/2`
-/

namespace A216829.P4650131596141937050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055388 (3 * n + 2) : ℚ) / 2

end

end A216829.P4650131596141937050

/-! ## A216829.P5810298079454514998

`A001281(A216833(n+1))`
-/

namespace A216829.P5810298079454514998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A216833 (n + 1)).toNat

end

end A216829.P5810298079454514998

/-! ## A216829.P9324659349146452905

`A004525(A002326(3*n+1))`
-/

namespace A216829.P9324659349146452905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A002326 (3 * n + 1)).toNat

end

end A216829.P9324659349146452905

/-! ## A216829.P16709775020911114559

`A006370(A002326(2*n+n+1))`
-/

namespace A216829.P16709775020911114559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A002326 (2 * n + (n + 1))).toNat

end

end A216829.P16709775020911114559

/-! ## A216829.P1308999186985828804

`A049206(A002326(2*n+1+n))`
-/

namespace A216829.P1308999186985828804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049206 (A002326 (2 * n + 1 + n)).toNat

end

end A216829.P1308999186985828804

/-! ## A216829.P11738953194610008797

`A007735((2*n+1)²/A051724(2*n+1))`
-/

namespace A216829.P11738953194610008797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007735 (SequenceMachineLib.roundAway (((2 * n + 1) ^ 2 : ℚ) / (A051724 (2 * n + 1) : ℚ))).toNat

end

end A216829.P11738953194610008797

/-! ## A216829.P14887280466920433430

`A007735(6*n+3)`
-/

namespace A216829.P14887280466920433430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007735 (6 * n + 3)

end

end A216829.P14887280466920433430

/-! ## A216829.P16171901946617679311

`A054705(6*n+3)`
-/

namespace A216829.P16171901946617679311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054705 (6 * n + 3)

end

end A216829.P16171901946617679311

/-! ## A216829.P17888942567344298733

`A007733(6*n+3)/2`
-/

namespace A216829.P17888942567344298733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007733 (6 * n + 3) : ℚ) / 2

end

end A216829.P17888942567344298733

/-! ## A216829.P5914409249450996779

`lcm(2, A323712(2*n+1))/2`
-/

namespace A216829.P5914409249450996779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A323712 (2 * n + 1)) : ℚ) / 2

end

end A216829.P5914409249450996779

/-! ## A216829.P16603450166566117193

`A026741(A323712(2*n+1))`
-/

namespace A216829.P16603450166566117193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A323712 (2 * n + 1)).toNat

end

end A216829.P16603450166566117193

/-!
# A216831: a(n) = Sum_{k=0..n} binomial(n,k)^3 * k!.

The programs for A216831, the canonical program `A216831.P3075437566443112453` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216831 has offset 0).

The definition of A216831 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)^3*#!]` (program `A216831.P3075437566443112453`, by `A216831.P3075437566443112453.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216831.P3075437566443112453

`∑{#}[n, C(n, #)^3*#!]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216831

/-- `∑{#}[n, C(n, #)^3*#!]` -/
def P3075437566443112453.Spec : Prop :=
  ∀ n, (P3075437566443112453.a n : ℤ) = A216831 n

theorem P3075437566443112453.correct : P3075437566443112453.Spec := by
  intro n
  simp only [A216831]

end A216831

/-!
# A216833: Multiplicative order of 2 mod 3*(2n-1).

The programs for A216833, there is no canonical definition to state claims against.
-/

/-! ## A216833.P15425804083623700594

`2*A216829(n+1)`
-/

namespace A216833.P15425804083623700594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A216829 (n + 1)

end

end A216833.P15425804083623700594

/-! ## A216833.P4005389905238798395

`lcm(A047789(n), A055388(n+1))`
-/

namespace A216833.P4005389905238798395
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A047789 n) (A055388 (n + 1))

end

end A216833.P4005389905238798395

/-! ## A216833.P11091091716377289940

`lcm(A004277(A053447(n)), A216829(n+1))`
-/

namespace A216833.P11091091716377289940
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A004277 (A053447 n).toNat) (A216829 (n + 1))

end

end A216833.P11091091716377289940

/-! ## A216833.P7142500880452603059

`A216829(A000027(n+1))+A216829(n+1)`
-/

namespace A216833.P7142500880452603059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216829 (A000027 (n + 1)).toNat + A216829 (n + 1)

end

end A216833.P7142500880452603059

/-! ## A216833.P15365602532966726587

`A004277(A216829(n+1))`
-/

namespace A216833.P15365602532966726587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A216829 (n + 1)).toNat

end

end A216833.P15365602532966726587

/-! ## A216833.P9184879163405651138

`A005843(A216829(n+1)%A034821(n))`
-/

namespace A216833.P9184879163405651138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (Int.tmod (A216829 (n + 1)) (A034821 n)).toNat

end

end A216833.P9184879163405651138

/-! ## A216833.P6362971175404250851

`A336843(A243502(n+1))`
-/

namespace A216833.P6362971175404250851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336843 (A243502 (n + 1)).toNat

end

end A216833.P6362971175404250851

/-! ## A216833.P4642301140344315514

`A002326(1+3*n)`
-/

namespace A216833.P4642301140344315514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 (1 + 3 * n)

end

end A216833.P4642301140344315514

/-! ## A216833.P5471688856966427508

`A055388(2+3*n)`
-/

namespace A216833.P5471688856966427508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055388 (2 + 3 * n)

end

end A216833.P5471688856966427508

/-! ## A216833.P18319040113327351211

`2*A003569(3*n+1)`
-/

namespace A216833.P18319040113327351211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003569 (3 * n + 1)

end

end A216833.P18319040113327351211

/-! ## A216833.P7298978508501443529

`2*A053447(3*n+1)`
-/

namespace A216833.P7298978508501443529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053447 (3 * n + 1)

end

end A216833.P7298978508501443529

/-! ## A216833.P9809688395334472986

`A007733(3+6*n)`
-/

namespace A216833.P9809688395334472986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (3 + 6 * n)

end

end A216833.P9809688395334472986

/-! ## A216833.P17142085947465797581

`A024222(3+6*n)`
-/

namespace A216833.P17142085947465797581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024222 (3 + 6 * n)

end

end A216833.P17142085947465797581

/-! ## A216833.P3714041896372086794

`A054703(6*n+3)`
-/

namespace A216833.P3714041896372086794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054703 (6 * n + 3)

end

end A216833.P3714041896372086794

/-! ## A216833.P15540451478767717940

`A371531(6*n+3)`
-/

namespace A216833.P15540451478767717940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371531 (6 * n + 3)

end

end A216833.P15540451478767717940

/-! ## A216833.P13791519923532912064

`2*A007735(3*(2*n+1))`
-/

namespace A216833.P13791519923532912064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007735 (3 * (2 * n + 1))

end

end A216833.P13791519923532912064

/-! ## A216833.P14649553620738797361

`lcm(2, A323712(2*n+1))`
-/

namespace A216833.P14649553620738797361
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A323712 (2 * n + 1))

end

end A216833.P14649553620738797361

/-!
# A216834: Number of weak snarks on 2n nodes.

The programs for A216834, there is no canonical definition to state claims against.
-/

/-! ## A216834.P10945538742294381080

`A036865(A107246(n)+2+n)`
-/

namespace A216834.P10945538742294381080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036865 (A107246 n + 2 + (n : ℤ)).toNat

end

end A216834.P10945538742294381080

/-! ## A216834.P14739346961723583106

`A085862(A108658(3*n+2)+5)`
-/

namespace A216834.P14739346961723583106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085862 (A108658 (3 * n + 2) + 5).toNat

end

end A216834.P14739346961723583106

/-! ## A216834.P3890403255176502300

`A334221(A320807(n)-A320806(n))`
-/

namespace A216834.P3890403255176502300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334221 (A320807 n - A320806 n).toNat

end

end A216834.P3890403255176502300

/-! ## A216834.P9147153059740192603

`A259361(A108949(n)^A347728(n))`
-/

namespace A216834.P9147153059740192603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (SequenceMachineLib.roundAway ((A108949 n : ℚ) ^ (A347728 n : ℤ))).toNat

end

end A216834.P9147153059740192603

/-! ## A216834.P8048460018562547310

`A047970(n)%A330334(A122367(n))`
-/

namespace A216834.P8048460018562547310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047970 n) (A330334 (A122367 n).toNat)

end

end A216834.P8048460018562547310

/-!
# A216835: Fibonacci + Goldbach (dual sequence to A216275). a(1)=5, a(2)=7 and for n>=3, a(n) = g(a(n-1) + a(n-2)), where for m>=3, g(2*m) is the maximal prime p < 2*m such that 2*m - p is prime.

The programs for A216835, there is no canonical definition to state claims against.
-/

/-! ## A216835.P14454381191697197553

`A216275(n+4)-a(n-1)` with `a(0)=5`
-/

namespace A216835.P14454381191697197553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A216275 (n + 4) - a (n - 1)

end

end A216835.P14454381191697197553

/-! ## A216835.P1611311071179044783

`A335285(a(n-1)+a(n-2))` with `a(0)=5, a(1)=7`
-/

namespace A216835.P1611311071179044783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 7] fun n a =>
  A335285 (a (n - 1) + a (n - 2)).toNat

end

end A216835.P1611311071179044783

/-! ## A216835.P7031639702079112671

`A139421(6*A157725(n))`
-/

namespace A216835.P7031639702079112671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139421 (6 * A157725 n).toNat

end

end A216835.P7031639702079112671

/-! ## A216835.P1168772721410358726

`A175088(3+A000045(n))-1`
-/

namespace A216835.P1168772721410358726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175088 (3 + A000045 n).toNat - 1

end

end A216835.P1168772721410358726

/-! ## A216835.P12922807377886042430

`A118751(A336477(n+1)+A000045(n))`
-/

namespace A216835.P12922807377886042430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118751 (A336477 (n + 1) + A000045 n).toNat

end

end A216835.P12922807377886042430

/-!
# A216836: Numbers n such that sum of decimal digits of n divides phi(n).

The programs for A216836, the canonical program `A216836.P6437354700397976852` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216836 has offset 1).

The definition of A216836 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2688 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216836.P6437354700397976852

`eq[0, A000010(n+1)%A007953(n+1)]+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A216836

/-- `eq[0, A000010(n+1)%A007953(n+1)]+1` -/
def P6437354700397976852.Spec : Prop :=
  ∀ n, (P6437354700397976852.a n : ℤ) = A216836 (n + 1)

theorem P6437354700397976852.correct : P6437354700397976852.Spec := by
  intro n
  simp only [A216836, Nat.add_sub_cancel]

end A216836

/-!
# A216837: Number of permutations p of {1,...,n} such that at most one element of {p(1),...,p(i-1)} is between p(i) and p(i+1) for all i from 1 to n-1.

The programs for A216837, there is no canonical definition to state claims against.
-/

/-! ## A216837.P2563477935463402139

`A356861(A351364(n+1))`
-/

namespace A216837.P2563477935463402139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356861 (A351364 (n + 1)).toNat

end

end A216837.P2563477935463402139

/-! ## A216837.P15463843335937151722

`A008620(xor(1-char[1], A149994(n)))`
-/

namespace A216837.P15463843335937151722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (Int.xor (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) (A149994 n)).toNat

end

end A216837.P15463843335937151722

/-! ## A216837.P3716349359859495855

`A262202(A000088(n))+A049124(n)`
-/

namespace A216837.P3716349359859495855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262202 (A000088 n).toNat + A049124 n

end

end A216837.P3716349359859495855

/-!
# A216838: Odd primes for which 2 is not a primitive root.

The programs for A216838, there is no canonical definition to state claims against.
-/

/-! ## A216838.P1876880289313042336

`A045319(lt[2, A001918(1+n)])`
-/

namespace A216838.P1876880289313042336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001918 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A216838.P1876880289313042336

/-! ## A216838.P13772828197981273849

`A045344(lt[2, A001918(n+1)])`
-/

namespace A216838.P13772828197981273849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A216838.P13772828197981273849

/-! ## A216838.P10747207439966922817

`A065091(lt[2, A001918(n+1)])`
-/

namespace A216838.P10747207439966922817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A216838.P10747207439966922817

/-! ## A216838.P4001603938485242592

`A000040(lt[2, A229709(n+1)]+1)`
-/

namespace A216838.P4001603938485242592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229709 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A216838.P4001603938485242592

/-! ## A216838.P1735707198461554542

`p?[A216848(n+1)]`
-/

namespace A216838.P1735707198461554542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216838.P1735707198461554542

/-! ## A216838.P3406610884691422586

`filter[A216848(n+1), A010051(#)]`
-/

namespace A216838.P3406610884691422586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A216838.P3406610884691422586

/-! ## A216838.P11743216048409605623

`filter[A216848(n+1), A323152(#)]`
-/

namespace A216838.P11743216048409605623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A216838.P11743216048409605623

/-! ## A216838.P7257935187053206547

`filter[A216848(n+1), A323153(#)]`
-/

namespace A216838.P7257935187053206547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A216838.P7257935187053206547

/-! ## A216838.P16061460048645231896

`filter[A216848(n+1), A340371(#)]`
-/

namespace A216838.P16061460048645231896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A216838.P16061460048645231896

/-! ## A216838.P3825250404522207050

`filter[A216848(n+1), A353670(#)]`
-/

namespace A216838.P3825250404522207050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A216838.P3825250404522207050

/-! ## A216838.P1455828301847533588

`filter[A216848(n+1), A365716(#)]`
-/

namespace A216838.P1455828301847533588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A216838.P1455828301847533588

/-! ## A216838.P3957661506360809834

`filter[A216848(n+1), A379969(#)]`
-/

namespace A216838.P3957661506360809834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A216838.P3957661506360809834

/-! ## A216838.P462592721872479961

`∩[A000040(n+1), A216848(n+1)]`
-/

namespace A216838.P462592721872479961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216838.P462592721872479961

/-! ## A216838.P6961008024309047989

`∩[A001751(n+1), A216848(n+1)]`
-/

namespace A216838.P6961008024309047989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216838.P6961008024309047989

/-! ## A216838.P13968284420486394825

`∩[A004139(n+1), A216848(n+1)]`
-/

namespace A216838.P13968284420486394825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216838.P13968284420486394825

/-! ## A216838.P2874816406127374873

`∩[A006005(n+1), A216848(n+1)]`
-/

namespace A216838.P2874816406127374873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216838.P2874816406127374873

/-! ## A216838.P9895322123137846570

`∩[A008578(n+1), A216848(n+1)]`
-/

namespace A216838.P9895322123137846570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216838.P9895322123137846570

/-! ## A216838.P7202490911309585667

`∩[A033946(n+1), A216848(n+1)]`
-/

namespace A216838.P7202490911309585667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216838.P7202490911309585667

/-! ## A216838.P17614697110652932121

`∩[A038550(n+1), A216848(n+1)]`
-/

namespace A216838.P17614697110652932121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038550 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216838.P17614697110652932121

/-! ## A216838.P4235549199615544560

`∩[A045319(n+1), A216848(n+1)]`
-/

namespace A216838.P4235549199615544560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216838.P4235549199615544560

/-!
# A216839: E.g.f.: Sum_{n>=0} log(1 + x*exp(n*x))^n / n!.

The programs for A216839, there is no canonical definition to state claims against.
-/

/-! ## A216839.P1308329979629463757

`n*(A077312(a(n-1))-1)` with `a(0)=1`
-/

namespace A216839.P1308329979629463757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * (A077312 (a (n - 1)).toNat - 1)

end

end A216839.P1308329979629463757

/-! ## A216839.P15936300986433432717

`n*A124223(a(n-1)²+1)` with `a(0)=1`
-/

namespace A216839.P15936300986433432717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A124223 (a (n - 1) ^ 2 + 1).toNat

end

end A216839.P15936300986433432717

/-!
# A216842: Degree of the smallest irreducible polynomial factor for the polynomial (x^(2n+1)+1)/(x+1) over GF(2).

The programs for A216842, there is no canonical definition to state claims against.
-/

/-! ## A216842.P16813003112861595604

`A024222(A020639(2*n+1)^A069293(n+1))`
-/

namespace A216842.P16813003112861595604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024222 (SequenceMachineLib.roundAway ((A020639 (2 * n + 1) : ℚ) ^ (A069293 (n + 1) : ℤ))).toNat

end

end A216842.P16813003112861595604

/-!
# A216844: 4k^2-8k+2 interleaved with 4k^2-4k+2 for k>=0.

The programs for A216844, the canonical program `A216844.P8371499077919303544` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216844 has offset 0).

The definition of A216844 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216844.P8371499077919303544

`ogf((2-2x-6x^2+10x^3)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216844

/-- `ogf((2-2x-6x^2+10x^3)/(1-2x+2x^3-x^4))` -/
def P8371499077919303544.Spec : Prop :=
  ∀ n, P8371499077919303544.a n = A216844 n

theorem P8371499077919303544.correct : P8371499077919303544.Spec := by
  intro n
  simp only [A216844]

end A216844

/-! ## A216844.P5291793669699034734

`1/2*(2*n*(n-4)-3*(-1)^n+7)`
-/

namespace A216844.P5291793669699034734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((2 * n : ℤ) * ((n : ℤ) - 4) - 3 * (-1) ^ n + 7 : ℚ)

end

end A216844.P5291793669699034734

namespace A216844

/-- `1/2*(2*n*(n-4)-3*(-1)^n+7)` -/
def P5291793669699034734.Spec : Prop :=
  ∀ n, P5291793669699034734.a n = (A216844 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5291793669699034734.correct : P5291793669699034734.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216844, Nat.add_sub_cancel, A216844.P5291793669699034734.a, A216844.P8371499077919303544.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216844

/-! ## A216844.P13927615706814872101

`5-or(3, n*(4-n))`
-/

namespace A216844.P13927615706814872101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - Int.lor 3 ((n : ℤ) * (4 - (n : ℤ)))

end

end A216844.P13927615706814872101

namespace A216844

/-- `5-or(3, n*(4-n))` -/
def P13927615706814872101.Spec : Prop :=
  ∀ n, P13927615706814872101.a n = A216844 n

end A216844

/-! ## A216844.P17035667359531733328

`n²-record[or(6, n-2)]`
-/

namespace A216844.P17035667359531733328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 6 ((n : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216844.P17035667359531733328

namespace A216844

/-- `n²-record[or(6, n-2)]` -/
def P17035667359531733328.Spec : Prop :=
  ∀ n, P17035667359531733328.a n = A216844 n

end A216844

/-! ## A216844.P5586427459057872214

`2-and(-4, (4-n)*n)`
-/

namespace A216844.P5586427459057872214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.land (-4) ((4 - (n : ℤ)) * (n : ℤ))

end

end A216844.P5586427459057872214

namespace A216844

/-- `2-and(-4, (4-n)*n)` -/
def P5586427459057872214.Spec : Prop :=
  ∀ n, P5586427459057872214.a n = A216844 n

end A216844

/-! ## A216844.P13978979309173400065

`or(3, (2-n)²-1)-1`
-/

namespace A216844.P13978979309173400065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 ((2 - (n : ℤ)) ^ 2 - 1) - 1

end

end A216844.P13978979309173400065

namespace A216844

/-- `or(3, (2-n)²-1)-1` -/
def P13978979309173400065.Spec : Prop :=
  ∀ n, P13978979309173400065.a n = A216844 n

end A216844

/-! ## A216844.P11474995822930196265

`-xor(-(2-n)², gcd(2, n))`
-/

namespace A216844.P11474995822930196265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (-((2 - (n : ℤ)) ^ 2)) (Nat.gcd 2 n : ℤ)

end

end A216844.P11474995822930196265

namespace A216844

/-- `-xor(-(2-n)², gcd(2, n))` -/
def P11474995822930196265.Spec : Prop :=
  ∀ n, P11474995822930196265.a n = A216844 n

end A216844

/-! ## A216844.P17003592413641545380

`n²+2-record[and(n, -7)]`
-/

namespace A216844.P17003592413641545380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (2 - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A216844.P17003592413641545380

namespace A216844

/-- `n²+2-record[and(n, -7)]` -/
def P17003592413641545380.Spec : Prop :=
  ∀ n, P17003592413641545380.a n = A216844 n

end A216844

/-! ## A216844.P3403011680253196679

`∑[a(n-2)+4]` with `a(0)=2, a(1)=0, a(2)=-4`
-/

namespace A216844.P3403011680253196679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0, -4] fun n f1 =>
  f1 (n - 2) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216844.P3403011680253196679

namespace A216844

/-- `∑[a(n-2)+4]` -/
def P3403011680253196679.Spec : Prop :=
  ∀ n, P3403011680253196679.a n = A216844 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3403011680253196679.correct : P3403011680253196679.Spec := by
  sequence_tactic Tactics.keepers_merged [A216844] [A216844.P3403011680253196679.f1, A216844.P3403011680253196679.a, A216844.P8371499077919303544.a] []

end A216844

/-! ## A216844.P9554991386093394387

`10-∑[a(n-2)-4]` with `a(0)=8, a(1)=0`
-/

namespace A216844.P9554991386093394387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8, 0] fun n f1 =>
  f1 (n - 2) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216844.P9554991386093394387

namespace A216844

/-- `10-∑[a(n-2)-4]` -/
def P9554991386093394387.Spec : Prop :=
  ∀ n, P9554991386093394387.a n = A216844 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9554991386093394387.correct : P9554991386093394387.Spec := by
  sequence_tactic Tactics.keepers_merged [A216844] [A216844.P9554991386093394387.f1, A216844.P9554991386093394387.a, A216844.P8371499077919303544.a] []

end A216844

/-! ## A216844.P13044296280456980555

`a(n-2)+4*(n-3)` with `a(0)=2, a(1)=2`
-/

namespace A216844.P13044296280456980555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 2) + 4 * ((n : ℤ) - 3)

end

end A216844.P13044296280456980555

namespace A216844

/-- `a(n-2)+4*(n-3)` -/
def P13044296280456980555.Spec : Prop :=
  ∀ n, P13044296280456980555.a n = A216844 n

/-- Found by the tactic `generating_function`. -/
theorem P13044296280456980555.correct : P13044296280456980555.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216844, Nat.add_sub_cancel, A216844.P13044296280456980555.a, A216844.P8371499077919303544.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216844

/-! ## A216844.P17117112054173880818

`floor(a(n-2)-4*(3-n))` with `a(0)=2, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A216844.P17117112054173880818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 2) - 4 * (3 - (n : ℤ))

end

end A216844.P17117112054173880818

namespace A216844

/-- `floor(a(n-2)-4*(3-n))` -/
def P17117112054173880818.Spec : Prop :=
  ∀ n, P17117112054173880818.a n = A216844 n

/-- Found by the tactic `generating_function`. -/
theorem P17117112054173880818.correct : P17117112054173880818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216844, Nat.add_sub_cancel, A216844.P17117112054173880818.a, A216844.P8371499077919303544.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216844

/-! ## A216844.P16295679548522342122

`4*(n-2)-(4-a(n-2))` with `a(0)=2, a(1)=2`
-/

namespace A216844.P16295679548522342122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  4 * ((n : ℤ) - 2) - (4 - a (n - 2))

end

end A216844.P16295679548522342122

namespace A216844

/-- `4*(n-2)-(4-a(n-2))` -/
def P16295679548522342122.Spec : Prop :=
  ∀ n, P16295679548522342122.a n = A216844 n

/-- Found by the tactic `generating_function`. -/
theorem P16295679548522342122.correct : P16295679548522342122.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216844, Nat.add_sub_cancel, A216844.P16295679548522342122.a, A216844.P8371499077919303544.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216844

/-! ## A216844.P550988506586502542

`2-(gcd(2*n, (2-n)²)-(2-n)²)`
-/

namespace A216844.P550988506586502542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((Int.gcd (2 * n : ℤ) ((2 - (n : ℤ)) ^ 2) : ℤ) - (2 - (n : ℤ)) ^ 2)

end

end A216844.P550988506586502542

namespace A216844

/-- `2-(gcd(2*n, (2-n)²)-(2-n)²)` -/
def P550988506586502542.Spec : Prop :=
  ∀ n, P550988506586502542.a n = A216844 n

end A216844

/-! ## A216844.P14379909769828773479

`(2-n)²-Δ[n+1-a(n-1)]` with `a(0)=0`
-/

namespace A216844.P14379909769828773479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n + 1 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (n : ℤ)) ^ 2 - (f1 (n + 1) - f1 n)

end

end A216844.P14379909769828773479

namespace A216844

/-- `(2-n)²-Δ[n+1-a(n-1)]` -/
def P14379909769828773479.Spec : Prop :=
  ∀ n, P14379909769828773479.a n = A216844 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14379909769828773479.correct : P14379909769828773479.Spec := by
  sequence_tactic Tactics.keepers_merged [A216844] [A216844.P14379909769828773479.f1, A216844.P14379909769828773479.a, A216844.P8371499077919303544.a] []

end A216844

/-! ## A216844.P12254152321549327127

`A216865(n)/4`
-/

namespace A216844.P12254152321549327127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216865 n : ℚ) / 4

end

end A216844.P12254152321549327127

namespace A216844

/-- `A216865(n)/4` -/
def P12254152321549327127.Spec : Prop :=
  ∀ n, P12254152321549327127.a n = (A216844 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12254152321549327127.correct : P12254152321549327127.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216844, Nat.add_sub_cancel, A216844.P12254152321549327127.a, A216844.P8371499077919303544.a, A216865, A216865.P1164825535192347302.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, -6, 10] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216844

/-! ## A216844.P9673965366949765842

`A216875(n)/5`
-/

namespace A216844.P9673965366949765842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216875 n : ℚ) / 5

end

end A216844.P9673965366949765842

namespace A216844

/-- `A216875(n)/5` -/
def P9673965366949765842.Spec : Prop :=
  ∀ n, P9673965366949765842.a n = (A216844 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9673965366949765842.correct : P9673965366949765842.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216844, Nat.add_sub_cancel, A216844.P9673965366949765842.a, A216844.P8371499077919303544.a, A216875, A216875.P11843200311745239715.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, -6, 10] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [10, -10, -30, 50] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216844

/-! ## A216844.P8572974619009380413

`A216875(n)-A216865(n)`
-/

namespace A216844.P8572974619009380413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216875 n - A216865 n

end

end A216844.P8572974619009380413

namespace A216844

/-- `A216875(n)-A216865(n)` -/
def P8572974619009380413.Spec : Prop :=
  ∀ n, P8572974619009380413.a n = A216844 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8572974619009380413.correct : P8572974619009380413.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216844, Nat.add_sub_cancel, A216844.P8572974619009380413.a, A216844.P8371499077919303544.a, A216865, A216865.P1164825535192347302.a, A216875, A216875.P11843200311745239715.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, -6, 10] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [10, -10, -30, 50] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216844

/-! ## A216844.P4476043319223012590

`A059100(n)-A047393(n+1)`
-/

namespace A216844.P4476043319223012590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059100 n - A047393 (n + 1)

end

end A216844.P4476043319223012590

namespace A216844

/-- `A059100(n)-A047393(n+1)` -/
def P4476043319223012590.Spec : Prop :=
  ∀ n, P4476043319223012590.a n = A216844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4476043319223012590.correct : P4476043319223012590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216844] [A216844.P4476043319223012590.a, A216844.P8371499077919303544.a] [A047393, A047393.P14045623607863787034.a, A059100, A059100.P4969484960020007252.a]

end A216844

/-! ## A216844.P16442677409790673742

`A027691(n)-A090773(n+1)`
-/

namespace A216844.P16442677409790673742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027691 n - A090773 (n + 1)

end

end A216844.P16442677409790673742

namespace A216844

/-- `A027691(n)-A090773(n+1)` -/
def P16442677409790673742.Spec : Prop :=
  ∀ n, P16442677409790673742.a n = A216844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16442677409790673742.correct : P16442677409790673742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216844] [A216844.P16442677409790673742.a, A216844.P8371499077919303544.a] [A027691, A027691.P12851822428690852864.a, A090773, A090773.P7859955218790376141.a]

end A216844

/-!
# A216845: Numbers n such that the polynomial 1 + x + x^2 + x^3 + x^4 + ... + x^(n-1) is reducible over GF(2).

The programs for A216845, there is no canonical definition to state claims against.
-/

/-! ## A216845.P9570692178658714420

`comp[A071642(1+n)]+1`
-/

namespace A216845.P9570692178658714420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071642 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A216845.P9570692178658714420

/-! ## A216845.P8151711620231826737

`comp[C(A204987(1+n), n)]`
-/

namespace A216845.P8151711620231826737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A204987 (1 + n)).toNat n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A216845.P8151711620231826737

/-! ## A216845.P3205713859172262998

`lt[A204987(abs(xor(n, -2))), n]`
-/

namespace A216845.P3205713859172262998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204987 |Int.xor (n : ℤ) (-2)|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216845.P3205713859172262998

/-! ## A216845.P802232493763428763

`lt[1, A277129(n+1)]+1`
-/

namespace A216845.P802232493763428763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277129 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A216845.P802232493763428763

/-! ## A216845.P11018894358722476933

`lt[2, A091248(n+1)]+1`
-/

namespace A216845.P11018894358722476933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091248 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A216845.P11018894358722476933

/-! ## A216845.P10387296202795966814

`lt[2, A220949(n+1)]+2`
-/

namespace A216845.P10387296202795966814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220949 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A216845.P10387296202795966814

/-! ## A216845.P10101158379917573951

`lt[3, A319350(n+1)]+1`
-/

namespace A216845.P10101158379917573951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319350 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A216845.P10101158379917573951

/-! ## A216845.P18354756813367322799

`lt[3, A319351(n+1)]+1`
-/

namespace A216845.P18354756813367322799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319351 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A216845.P18354756813367322799

/-! ## A216845.P17008875629062329592

`lt[A007733(n+1), n]+1`
-/

namespace A216845.P17008875629062329592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A216845.P17008875629062329592

/-! ## A216845.P16759965944084785727

`lt[A024222(n+1), n]+1`
-/

namespace A216845.P16759965944084785727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024222 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A216845.P16759965944084785727

/-!
# A216846: Union of the composite numbers and the primes for which 2 is a primitive root.

The programs for A216846, there is no canonical definition to state claims against.
-/

/-! ## A216846.P16629539931116409097

`comp[A216838(n+1)-3]+3`
-/

namespace A216846.P16629539931116409097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216838 (n + 1) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3

end

end A216846.P16629539931116409097

/-! ## A216846.P6740942544180769090

`∪[A001122(1+n), Δ[A053767(n)]]`
-/

namespace A216846.P6740942544180769090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001122 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216846.P6740942544180769090

/-! ## A216846.P11559337471618663462

`∪[A001122(n+1), A002808(n+1)]`
-/

namespace A216846.P11559337471618663462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001122 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216846.P11559337471618663462

/-! ## A216846.P9099397531978223442

`∪[A002808(n+1), A141231(n+1)]`
-/

namespace A216846.P9099397531978223442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216846.P9099397531978223442

/-! ## A216846.P10154900290344810664

`∪[A002808(n+1), A167791(n+1)]`
-/

namespace A216846.P10154900290344810664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167791 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216846.P10154900290344810664

/-! ## A216846.P868957845258666953

`eq[char[A216838(n+1)], A166926(n)]`
-/

namespace A216846.P868957845258666953
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216838 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166926 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A216846.P868957845258666953

/-!
# A216847: Integers n such that 6n - /+ 1 and 30n - /+ 1 are all primes.

The programs for A216847, there is no canonical definition to state claims against.
-/

/-! ## A216847.P14667237861914340774

`ceil(A174922(1+n)/6)`
-/

namespace A216847.P14667237861914340774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A174922 (1 + n) : ℚ) / 6⌉

end

end A216847.P14667237861914340774

/-! ## A216847.P14775189738042452422

`round(A174922(n+1)/6)`
-/

namespace A216847.P14775189738042452422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A174922 (n + 1) : ℚ) / 6)

end

end A216847.P14775189738042452422

/-! ## A216847.P3067756255921130320

`floor(p?[A341215(n+1)+2]/6)`
-/

namespace A216847.P3067756255921130320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341215 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 6⌋

end

end A216847.P3067756255921130320

/-! ## A216847.P12256483298529169990

`∩[A002822(n+1), A176114(n+1)]`
-/

namespace A216847.P12256483298529169990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176114 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216847.P12256483298529169990

/-! ## A216847.P14618825981984697699

`A353461(A174922(n+1))`
-/

namespace A216847.P14618825981984697699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353461 (A174922 (n + 1)).toNat

end

end A216847.P14618825981984697699

/-! ## A216847.P17110168227004673223

`filter[A176114(n+1), A100923(#)]`
-/

namespace A216847.P17110168227004673223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A100923 (f1 j).toNat = 1) n)

end

end A216847.P17110168227004673223

/-!
# A216848: Odd numbers for which 2 is not a primitive root.

The programs for A216848, there is no canonical definition to state claims against.
-/

/-! ## A216848.P11108603099543375220

`∪[A014659(n+1), A333855(n+1)]`
-/

namespace A216848.P11108603099543375220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014659 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333855 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216848.P11108603099543375220

/-! ## A216848.P2390208152816114068

`1+2*lt[1, A037226(n)]`
-/

namespace A216848.P2390208152816114068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A216848.P2390208152816114068

/-! ## A216848.P1078498500783167428

`2*lt[A002326(n), n+1]+1`
-/

namespace A216848.P1078498500783167428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A216848.P1078498500783167428

/-! ## A216848.P855342638072087863

`A005408(lt[1, A037226(n)])`
-/

namespace A216848.P855342638072087863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A216848.P855342638072087863

/-! ## A216848.P12291594826837814837

`A144396(lt[1, A037226(n)])`
-/

namespace A216848.P12291594826837814837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A216848.P12291594826837814837

/-! ## A216848.P3876664567446873977

`A130773(lt[1, A037226(n)])`
-/

namespace A216848.P3876664567446873977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A216848.P3876664567446873977

/-! ## A216848.P2979987908477646583

`A267873(lt[1, A037226(n)])`
-/

namespace A216848.P2979987908477646583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267873 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A216848.P2979987908477646583

/-! ## A216848.P14020883314221017781

`A004273(lt[1, A037226(n)]+1)`
-/

namespace A216848.P14020883314221017781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A216848.P14020883314221017781

/-! ## A216848.P1658367940427195164

`lt[1, A318622(n^(n%2))]`
-/

namespace A216848.P1658367940427195164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318622 (n ^ (n % 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A216848.P1658367940427195164

/-! ## A216848.P344975139477781698

`lt[A007733(n+1), (n+2)*(n+1)%2/2]+1`
-/

namespace A216848.P344975139477781698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 2) * ((n + 1) % 2) : ℕ) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A216848.P344975139477781698

/-! ## A216848.P17234432073389761008

`lt[1, A037226(A057979(n))]`
-/

namespace A216848.P17234432073389761008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 (A057979 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A216848.P17234432073389761008

/-! ## A216848.P16229941034527661534

`lt[1, A246702(A152271(n))]`
-/

namespace A216848.P16229941034527661534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246702 (A152271 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A216848.P16229941034527661534

/-!
# A216850: Number of distinct infinite sets of primes congruent to a subset of 1..n mod n.

The programs for A216850, the canonical program `A216850.P1387506290551560808` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216850 has offset 1).

The definition of A216850 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216850.P1387506290551560808

`(2^A000010(n+1)-1)*2^A001221(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A216850

/-- `(2^A000010(n+1)-1)*2^A001221(n+1)` -/
def P1387506290551560808.Spec : Prop :=
  ∀ n, P1387506290551560808.a n = (A216850 (n + 1) : ℚ)

end A216850

/-! ## A216850.P14243807484774658923

`A034444(n+1)*A100371(n+1)`
-/

namespace A216850.P14243807484774658923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1) * A100371 (n + 1)

end

end A216850.P14243807484774658923

namespace A216850

/-- `A034444(n+1)*A100371(n+1)` -/
def P14243807484774658923.Spec : Prop :=
  ∀ n, P14243807484774658923.a n = A216850 (n + 1)

end A216850

/-! ## A216850.P2755249239077229744

`A000005(∏{p}[n+1, #])*A100371(n+1)`
-/

namespace A216850.P2755249239077229744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ p ∈ Nat.primeFactors (f1 n), p) * A100371 (n + 1)

end

end A216850.P2755249239077229744

namespace A216850

/-- `A000005(∏{p}[n+1, #])*A100371(n+1)` -/
def P2755249239077229744.Spec : Prop :=
  ∀ n, P2755249239077229744.a n = A216850 (n + 1)

end A216850

/-! ## A216850.P151524661734942864

`A000225(A000010(n+1))*A034444(n+1)`
-/

namespace A216850.P151524661734942864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A000010 (n + 1)).toNat * A034444 (n + 1)

end

end A216850.P151524661734942864

namespace A216850

/-- `A000225(A000010(n+1))*A034444(n+1)` -/
def P151524661734942864.Spec : Prop :=
  ∀ n, P151524661734942864.a n = A216850 (n + 1)

end A216850

/-! ## A216850.P16892320860920720479

`A000005(A007947(n+1))*A100371(n+1)`
-/

namespace A216850.P16892320860920720479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A007947 (n + 1)).toNat * A100371 (n + 1)

end

end A216850.P16892320860920720479

namespace A216850

/-- `A000005(A007947(n+1))*A100371(n+1)` -/
def P16892320860920720479.Spec : Prop :=
  ∀ n, P16892320860920720479.a n = A216850 (n + 1)

end A216850

/-! ## A216850.P11199779611085189378

`2^A001221(n+1)*A000225(A000010(n+1))`
-/

namespace A216850.P11199779611085189378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001221 (n + 1) : ℤ) * (A000225 (A000010 (n + 1)).toNat : ℚ)

end

end A216850.P11199779611085189378

namespace A216850

/-- `2^A001221(n+1)*A000225(A000010(n+1))` -/
def P11199779611085189378.Spec : Prop :=
  ∀ n, P11199779611085189378.a n = (A216850 (n + 1) : ℚ)

end A216850

/-!
# A216851: a(n) = T^(floor(log(n)/log(2)))(n) (see comment).

The programs for A216851, there is no canonical definition to state claims against.
-/

/-! ## A216851.P14407259975642538915

`A285512(A000265(n+1)*A343783(n+1))+6%A000265(n+1)`
-/

namespace A216851.P14407259975642538915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285512 (A000265 (n + 1) * A343783 (n + 1)).toNat + Int.tmod 6 (A000265 (n + 1))

end

end A216851.P14407259975642538915

/-!
# A216852: 18k^2-36k+9 interleaved with 18k^2-18k+9 for k>=0.

The programs for A216852, the canonical program `A216852.P14048646891364453232` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216852 has offset 0).

The definition of A216852 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216852.P12174819167167027195

`ogf((9-9x-27x^2+45x^3)/(1-2x+2x^3-x^4))`
-/

namespace A216852.P12174819167167027195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -9, -27, 45] [1, -2, 0, 2, -1] n

end

end A216852.P12174819167167027195

namespace A216852

/-- `ogf((9-9x-27x^2+45x^3)/(1-2x+2x^3-x^4))` -/
def P12174819167167027195.Spec : Prop :=
  ∀ n, P12174819167167027195.a n = A216852 n

/-- Found by the tactic `generating_function`. -/
theorem P12174819167167027195.correct : P12174819167167027195.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216852, Nat.add_sub_cancel, A216852.P12174819167167027195.a, A216852.P14048646891364453232.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216852

/-! ## A216852.P10135891335699526728

`9/4*(2*n*(n-4)-3*(-1)^n+7)`
-/

namespace A216852.P10135891335699526728
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 : ℚ) / 4 * ((2 * n : ℤ) * ((n : ℤ) - 4) - 3 * (-1) ^ n + 7 : ℚ)

end

end A216852.P10135891335699526728

namespace A216852

/-- `9/4*(2*n*(n-4)-3*(-1)^n+7)` -/
def P10135891335699526728.Spec : Prop :=
  ∀ n, P10135891335699526728.a n = (A216852 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10135891335699526728.correct : P10135891335699526728.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A216852, Nat.add_sub_cancel, A216852.P10135891335699526728.a, A216852.P14048646891364453232.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A216852, Nat.add_sub_cancel, A216852.P10135891335699526728.a, A216852.P14048646891364453232.a, SequenceMachineLib.memo_apply] at h1 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h3 h4 ⊢
      rw [← h1, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A216852

/-! ## A216852.P14048646891364453232

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=9, a(1)=9, a(2)=-9, a(3)=9`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216852

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P14048646891364453232.Spec : Prop :=
  ∀ n, P14048646891364453232.a n = A216852 n

theorem P14048646891364453232.correct : P14048646891364453232.Spec := by
  intro n
  simp only [A216852]

end A216852

/-! ## A216852.P14977791403562183785

`18*A216844(n)/4`
-/

namespace A216852.P14977791403562183785
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (18 * A216844 n : ℚ) / 4

end

end A216852.P14977791403562183785

namespace A216852

/-- `18*A216844(n)/4` -/
def P14977791403562183785.Spec : Prop :=
  ∀ n, P14977791403562183785.a n = (A216852 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14977791403562183785.correct : P14977791403562183785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216852] [A216852.P14977791403562183785.a, A216852.P14048646891364453232.a] [A216844, A216844.P8371499077919303544.a]

end A216852

/-! ## A216852.P12328146682012482108

`A216865(n)+A216844(n)/2`
-/

namespace A216852.P12328146682012482108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216865 n : ℚ) + (A216844 n : ℚ) / 2

end

end A216852.P12328146682012482108

namespace A216852

/-- `A216865(n)+A216844(n)/2` -/
def P12328146682012482108.Spec : Prop :=
  ∀ n, P12328146682012482108.a n = (A216852 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12328146682012482108.correct : P12328146682012482108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216852] [A216852.P12328146682012482108.a, A216852.P14048646891364453232.a] [A216844, A216844.P8371499077919303544.a, A216865, A216865.P1164825535192347302.a]

end A216852

/-! ## A216852.P14768085475696983715

`(A216875(n)+A216865(n))/2`
-/

namespace A216852.P14768085475696983715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216875 n + A216865 n : ℚ) / 2

end

end A216852.P14768085475696983715

namespace A216852

/-- `(A216875(n)+A216865(n))/2` -/
def P14768085475696983715.Spec : Prop :=
  ∀ n, P14768085475696983715.a n = (A216852 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14768085475696983715.correct : P14768085475696983715.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216852] [A216852.P14768085475696983715.a, A216852.P14048646891364453232.a] [A216865, A216865.P1164825535192347302.a, A216875, A216875.P11843200311745239715.a]

end A216852

/-! ## A216852.P8290425715623790061

`A216875(n)-A216844(n)/2`
-/

namespace A216852.P8290425715623790061
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216875 n : ℚ) - (A216844 n : ℚ) / 2

end

end A216852.P8290425715623790061

namespace A216852

/-- `A216875(n)-A216844(n)/2` -/
def P8290425715623790061.Spec : Prop :=
  ∀ n, P8290425715623790061.a n = (A216852 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8290425715623790061.correct : P8290425715623790061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216852] [A216852.P8290425715623790061.a, A216852.P14048646891364453232.a] [A216844, A216844.P8371499077919303544.a, A216875, A216875.P11843200311745239715.a]

end A216852

/-!
# A216853: 18k^2-12k-7 interleaved with 18k^2+6k+5 for k>=0.

The programs for A216853, the canonical program `A216853.P514247000462513621` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216853 has offset 0).

The definition of A216853 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216853.P514247000462513621

`ogf((-7+19x-11x^2+17x^3)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216853

/-- `ogf((-7+19x-11x^2+17x^3)/(1-2x+2x^3-x^4))` -/
def P514247000462513621.Spec : Prop :=
  ∀ n, P514247000462513621.a n = A216853 n

theorem P514247000462513621.correct : P514247000462513621.Spec := by
  intro n
  simp only [A216853]

end A216853

/-! ## A216853.P2100050736032612985

`(6*n*(3*n-4)-27*(-1)^n-1)/4`
-/

namespace A216853.P2100050736032612985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * n : ℤ) * ((3 * n : ℤ) - 4) - 27 * (-1) ^ n - 1 : ℚ) / 4

end

end A216853.P2100050736032612985

namespace A216853

/-- `(6*n*(3*n-4)-27*(-1)^n-1)/4` -/
def P2100050736032612985.Spec : Prop :=
  ∀ n, P2100050736032612985.a n = (A216853 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2100050736032612985.correct : P2100050736032612985.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216853, Nat.add_sub_cancel, A216853.P2100050736032612985.a, A216853.P514247000462513621.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216853

/-! ## A216853.P14593420988996948078

`or(1, ∑[or(1, n+1)])+4*(n*(n-2)+3-(2-n%2)²)-4`
-/

namespace A216853.P14593420988996948078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) + (4 * ((n : ℤ) * ((n : ℤ) - 2) + 3 - (2 - ((n % 2 : ℕ) : ℤ)) ^ 2) - 4)

end

end A216853.P14593420988996948078

namespace A216853

/-- `or(1, ∑[or(1, n+1)])+4*(n*(n-2)+3-(2-n%2)²)-4` -/
def P14593420988996948078.Spec : Prop :=
  ∀ n, P14593420988996948078.a n = A216853 n

end A216853

/-! ## A216853.P5187817193424410840

`∑[9*n+10]-A158803(n+1)`
-/

namespace A216853.P5187817193424410840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A158803 (n + 1)

end

end A216853.P5187817193424410840

namespace A216853

/-- `∑[9*n+10]-A158803(n+1)` -/
def P5187817193424410840.Spec : Prop :=
  ∀ n, P5187817193424410840.a n = A216853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5187817193424410840.correct : P5187817193424410840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216853] [A216853.P5187817193424410840.f1, A216853.P5187817193424410840.a, A216853.P514247000462513621.a] [A158803, A158803.P1606808208767845752.a]

end A216853

/-! ## A216853.P18080842031221720871

`A178218(n+1)+A216871(n)-4`
-/

namespace A216853.P18080842031221720871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178218 (n + 1) + (A216871 n - 4)

end

end A216853.P18080842031221720871

namespace A216853

/-- `A178218(n+1)+A216871(n)-4` -/
def P18080842031221720871.Spec : Prop :=
  ∀ n, P18080842031221720871.a n = A216853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18080842031221720871.correct : P18080842031221720871.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216853] [A216853.P18080842031221720871.a, A216853.P514247000462513621.a] [A178218, A178218.P2479660066446482160.a, A216871, A216871.P6683535733891252522.a]

end A216853

/-! ## A216853.P3480811156338884005

`A167499(3*n+1)-A008585(A168418(n+1))`
-/

namespace A216853.P3480811156338884005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167499 (3 * n + 1) - A008585 (A168418 (n + 1)).toNat

end

end A216853.P3480811156338884005

namespace A216853

/-- `A167499(3*n+1)-A008585(A168418(n+1))` -/
def P3480811156338884005.Spec : Prop :=
  ∀ n, P3480811156338884005.a n = A216853 n

end A216853

/-! ## A216853.P1659949249795391515

`A016777(A143689(n))-A017185(A028242(n))`
-/

namespace A216853.P1659949249795391515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A143689 n).toNat - A017185 (A028242 n).toNat

end

end A216853.P1659949249795391515

namespace A216853

/-- `A016777(A143689(n))-A017185(A028242(n))` -/
def P1659949249795391515.Spec : Prop :=
  ∀ n, P1659949249795391515.a n = A216853 n

end A216853

/-!
# A216857: Number of connected functions from {1,2,...,n} into a subset of {1,2,...,n} that have a fixed point summed over all subsets.

The programs for A216857, the canonical program `A216857.P1428074570645566387` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216857 has offset 0).

The definition of A216857 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216857.P1428074570645566387

`∑{#}[n-1, C(n, #+1)*(#+1)^(n-1)]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216857

/-- `∑{#}[n-1, C(n, #+1)*(#+1)^(n-1)]` -/
def P1428074570645566387.Spec : Prop :=
  ∀ n, P1428074570645566387.a n = (A216857 n : ℚ)

end A216857

/-! ## A216857.P5110161888467331304

`∑{#}[n-1, (n-#)^(n-1)*C(n, #)]`
-/

namespace A216857.P5110161888467331304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ) : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.choose n k : ℚ)

end

end A216857.P5110161888467331304

namespace A216857

/-- `∑{#}[n-1, (n-#)^(n-1)*C(n, #)]` -/
def P5110161888467331304.Spec : Prop :=
  ∀ n, P5110161888467331304.a n = (A216857 n : ℚ)

end A216857

/-! ## A216857.P785100387161111030

`A349562(abs(1-n))*n`
-/

namespace A216857.P785100387161111030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349562 |1 - (n : ℤ)|.toNat * (n : ℤ)

end

end A216857.P785100387161111030

namespace A216857

/-- `A349562(abs(1-n))*n` -/
def P785100387161111030.Spec : Prop :=
  ∀ n, P785100387161111030.a n = A216857 n

end A216857

/-! ## A216857.P16272930286570018154

`n*A349562(A028310(n)-1)`
-/

namespace A216857.P16272930286570018154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A349562 (A028310 n - 1).toNat

end

end A216857.P16272930286570018154

namespace A216857

/-- `n*A349562(A028310(n)-1)` -/
def P16272930286570018154.Spec : Prop :=
  ∀ n, P16272930286570018154.a n = A216857 n

end A216857

/-! ## A216857.P9031317867096558639

`Δ[A011782(n)]*A100526(A028310(n))`
-/

namespace A216857.P9031317867096558639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A100526 (A028310 n).toNat

end

end A216857.P9031317867096558639

namespace A216857

/-- `Δ[A011782(n)]*A100526(A028310(n))` -/
def P9031317867096558639.Spec : Prop :=
  ∀ n, P9031317867096558639.a n = A216857 n

end A216857

/-! ## A216857.P14819601697961747344

`A011782(A181440(n+1))*A088789(n)`
-/

namespace A216857.P14819601697961747344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A181440 (n + 1)).toNat * A088789 n

end

end A216857.P14819601697961747344

namespace A216857

/-- `A011782(A181440(n+1))*A088789(n)` -/
def P14819601697961747344.Spec : Prop :=
  ∀ n, P14819601697961747344.a n = A216857 n

end A216857

/-! ## A216857.P17285084285138888153

`A038049(round(acot(n)+n))%A074932(n+1)`
-/

namespace A216857.P17285084285138888153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038049 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat) (A074932 (n + 1))

end

end A216857.P17285084285138888153

namespace A216857

/-- `A038049(round(acot(n)+n))%A074932(n+1)` -/
def P17285084285138888153.Spec : Prop :=
  ∀ n, P17285084285138888153.a n = A216857 n

end A216857

/-! ## A216857.P4326187985905609995

`A038049(A233583(n+1))%A074932(n+1)`
-/

namespace A216857.P4326187985905609995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038049 (A233583 (n + 1)).toNat) (A074932 (n + 1))

end

end A216857.P4326187985905609995

namespace A216857

/-- `A038049(A233583(n+1))%A074932(n+1)` -/
def P4326187985905609995.Spec : Prop :=
  ∀ n, P4326187985905609995.a n = A216857 n

end A216857

/-!
# A216858: Number of connected functions from {1,2,...,n} into a subset of {1,2,...,n} summed over all subsets.

The programs for A216858, there is no canonical definition to state claims against.
-/

/-! ## A216858.P15501743449015753793

`A302478(n^n+n)-1`
-/

namespace A216858.P15501743449015753793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302478 (n ^ n + n) - 1

end

end A216858.P15501743449015753793

/-!
# A216859: G.f.: Sum_{n>=0} n!^2 * x^n / Product_{k=1..2*n} (1 + k*x).

The programs for A216859, there is no canonical definition to state claims against.
-/

/-! ## A216859.P6575722845083039002

`A196846(A062177(n))`
-/

namespace A216859.P6575722845083039002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196846 (A062177 n).toNat

end

end A216859.P6575722845083039002

/-!
# A216860: G.f.: Sum_{n>=0} n!^2 * x^n / Product_{k=1..n} (1 + k*x)^2.

The programs for A216860, there is no canonical definition to state claims against.
-/

/-! ## A216860.P744594081011277507

`or(A005250(A341360(n)), A218798(n))`
-/

namespace A216860.P744594081011277507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A005250 (A341360 n).toNat) (A218798 n)

end

end A216860.P744594081011277507

/-! ## A216860.P8029228296691809026

`or(A218798(n), A337684(A308329(n)))`
-/

namespace A216860.P8029228296691809026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A218798 n) (A337684 (A308329 n).toNat)

end

end A216860.P8029228296691809026

/-!
# A216861: a(n) = 13*a(n-1) - 65*a(n-2) + 156*a(n-3) - 182*a(n-4) + 91*a(n-5) - 13*a(n-6), with initial terms 0, -2, -9, -44, -215, -1001.

The programs for A216861, the canonical program `A216861.P7083330452901745771` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216861 has offset 1).

The definition of A216861 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216861.P7083330452901745771

`ogf((-2x+17x^2-57x^3+84x^4-26x^5)/(1-13x+65x^2-156x^3+182x^4-91x^5+13x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216861

/-- `ogf((-2x+17x^2-57x^3+84x^4-26x^5)/(1-13x+65x^2-156x^3+182x^4-91x^5+13x^6))` -/
def P7083330452901745771.Spec : Prop :=
  ∀ n, P7083330452901745771.a n = A216861 (n + 1)

theorem P7083330452901745771.correct : P7083330452901745771.Spec := by
  intro n
  simp only [A216861, Nat.add_sub_cancel]

end A216861

/-!
# A216862: Primes p such that x^5 = 20 has a solution mod p.

The programs for A216862, there is no canonical definition to state claims against.
-/

/-! ## A216862.P6577371771494538455

`p?[abs(A263025(abs((n+3)²-1)+1)-n)]`
-/

namespace A216862.P6577371771494538455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A263025 (|((n + 3) ^ 2 : ℤ) - 1| + 1).toNat - (n : ℤ))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216862.P6577371771494538455

/-! ## A216862.P12680743816454468107

`A074828(A040982(n+1)*A040990(n+2))`
-/

namespace A216862.P12680743816454468107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 (A040982 (n + 1) * A040990 (n + 2)).toNat

end

end A216862.P12680743816454468107

/-! ## A216862.P8530315257505656233

`A074828(A040159(n+1)*A040990(n+2))`
-/

namespace A216862.P8530315257505656233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 (A040159 (n + 1) * A040990 (n + 2)).toNat

end

end A216862.P8530315257505656233

/-! ## A216862.P528730402691154247

`p?[A304816(n)-A178815(n+1)]`
-/

namespace A216862.P528730402691154247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304816 n - A178815 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216862.P528730402691154247

/-! ## A216862.P4381948242946717810

`∩[A040990(n+1), A183106(n+1)]`
-/

namespace A216862.P4381948242946717810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216862.P4381948242946717810

/-!
# A216864: Number of squares that divide the product of divisors of n.

The programs for A216864, the canonical program `A216864.P16380076787172319000` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216864 has offset 1).

The definition of A216864 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216864.P16380076787172319000

`A046951(A007955(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A216864

/-- `A046951(A007955(n+1))` -/
def P16380076787172319000.Spec : Prop :=
  ∀ n, P16380076787172319000.a n = A216864 (n + 1)

theorem P16380076787172319000.correct : P16380076787172319000.Spec := by
  intro n
  simp only [A216864, Nat.add_sub_cancel]

end A216864

/-! ## A216864.P15328208277546371652

`∏{e}[n+1, A008621(#*A000005(n+1))]`
-/

namespace A216864.P15328208277546371652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A008621 ((Nat.factorization (f1 n) p : ℤ) * A000005 (n + 1)).toNat

end

end A216864.P15328208277546371652

namespace A216864

/-- `∏{e}[n+1, A008621(#*A000005(n+1))]` -/
def P15328208277546371652.Spec : Prop :=
  ∀ n, P15328208277546371652.a n = A216864 (n + 1)

end A216864

/-! ## A216864.P14139077639373772706

`∏{e}[∏{d}[n+1, #], A008619(#)]`
-/

namespace A216864.P14139077639373772706
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A008619 (Nat.factorization (f1 n) p)

end

end A216864.P14139077639373772706

namespace A216864

/-- `∏{e}[∏{d}[n+1, #], A008619(#)]` -/
def P14139077639373772706.Spec : Prop :=
  ∀ n, P14139077639373772706.a n = A216864 (n + 1)

end A216864

/-! ## A216864.P4373234365965575299

`∏{e}[∏{d}[n+1, #], A092038(#)]`
-/

namespace A216864.P4373234365965575299
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A092038 (Nat.factorization (f1 n) p)

end

end A216864.P4373234365965575299

namespace A216864

/-- `∏{e}[∏{d}[n+1, #], A092038(#)]` -/
def P4373234365965575299.Spec : Prop :=
  ∀ n, P4373234365965575299.a n = A216864 (n + 1)

end A216864

/-! ## A216864.P6330499473049308917

`∏{e}[∏{d}[n+1, #], A324473(#)]`
-/

namespace A216864.P6330499473049308917
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A324473 (Nat.factorization (f1 n) p)

end

end A216864.P6330499473049308917

namespace A216864

/-- `∏{e}[∏{d}[n+1, #], A324473(#)]` -/
def P6330499473049308917.Spec : Prop :=
  ∀ n, P6330499473049308917.a n = A216864 (n + 1)

end A216864

/-!
# A216865: 16k^2-32k+8 interleaved with 16k^2-16k+8 for k>=0.

The programs for A216865, the canonical program `A216865.P1164825535192347302` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216865 has offset 0).

The definition of A216865 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216865.P8560060769196544323

`ogf((8-8x-24x^2+40x^3)/(1-2x+2x^3-x^4))`
-/

namespace A216865.P8560060769196544323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -8, -24, 40] [1, -2, 0, 2, -1] n

end

end A216865.P8560060769196544323

namespace A216865

/-- `ogf((8-8x-24x^2+40x^3)/(1-2x+2x^3-x^4))` -/
def P8560060769196544323.Spec : Prop :=
  ∀ n, P8560060769196544323.a n = A216865 n

/-- Found by the tactic `generating_function`. -/
theorem P8560060769196544323.correct : P8560060769196544323.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216865, Nat.add_sub_cancel, A216865.P8560060769196544323.a, A216865.P1164825535192347302.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216865

/-! ## A216865.P1164825535192347302

`2*(2*n*(n-4)-3*(-1)^n+7)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216865

/-- `2*(2*n*(n-4)-3*(-1)^n+7)` -/
def P1164825535192347302.Spec : Prop :=
  ∀ n, P1164825535192347302.a n = A216865 n

theorem P1164825535192347302.correct : P1164825535192347302.Spec := by
  intro n
  simp only [A216865]

end A216865

/-! ## A216865.P18149607200859987670

`4*A216875(n)/5`
-/

namespace A216865.P18149607200859987670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A216875 n : ℚ) / 5

end

end A216865.P18149607200859987670

namespace A216865

/-- `4*A216875(n)/5` -/
def P18149607200859987670.Spec : Prop :=
  ∀ n, P18149607200859987670.a n = (A216865 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18149607200859987670.correct : P18149607200859987670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216865] [A216865.P18149607200859987670.a, A216865.P1164825535192347302.a] [A216875, A216875.P11843200311745239715.a]

end A216865

/-! ## A216865.P10805569990581773814

`A216844(n)/(1/2)²`
-/

namespace A216865.P10805569990581773814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216844 n : ℚ) / ((1 : ℚ) / 2) ^ 2

end

end A216865.P10805569990581773814

namespace A216865

/-- `A216844(n)/(1/2)²` -/
def P10805569990581773814.Spec : Prop :=
  ∀ n, P10805569990581773814.a n = (A216865 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10805569990581773814.correct : P10805569990581773814.Spec := by
  sequence_tactic Tactics.window7_closers_references [A216865] [A216865.P10805569990581773814.a, A216865.P1164825535192347302.a] [A216844, A216844.P8371499077919303544.a]

end A216865

/-! ## A216865.P17334880902258775224

`A216875(n)-A216844(n)`
-/

namespace A216865.P17334880902258775224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216875 n - A216844 n

end

end A216865.P17334880902258775224

namespace A216865

/-- `A216875(n)-A216844(n)` -/
def P17334880902258775224.Spec : Prop :=
  ∀ n, P17334880902258775224.a n = A216865 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17334880902258775224.correct : P17334880902258775224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216865] [A216865.P17334880902258775224.a, A216865.P1164825535192347302.a] [A216844, A216844.P8371499077919303544.a, A216875, A216875.P11843200311745239715.a]

end A216865

/-! ## A216865.P7432086877941046284

`2*A216852(n)-A216875(n)`
-/

namespace A216865.P7432086877941046284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A216852 n - A216875 n

end

end A216865.P7432086877941046284

namespace A216865

/-- `2*A216852(n)-A216875(n)` -/
def P7432086877941046284.Spec : Prop :=
  ∀ n, P7432086877941046284.a n = A216865 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7432086877941046284.correct : P7432086877941046284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216865] [A216865.P7432086877941046284.a, A216865.P1164825535192347302.a] [A216852, A216852.P14048646891364453232.a, A216875, A216875.P11843200311745239715.a]

end A216865

/-! ## A216865.P3109069987685318891

`2*A017113(A004652(n))-A008598(n)`
-/

namespace A216865.P3109069987685318891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A017113 (A004652 n).toNat - A008598 n

end

end A216865.P3109069987685318891

namespace A216865

/-- `2*A017113(A004652(n))-A008598(n)` -/
def P3109069987685318891.Spec : Prop :=
  ∀ n, P3109069987685318891.a n = A216865 n

end A216865

/-! ## A216865.P452883527349315686

`A047473(A087475(n))-A047473(A047473(n+1))`
-/

namespace A216865.P452883527349315686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047473 (A087475 n).toNat - A047473 (A047473 (n + 1)).toNat

end

end A216865.P452883527349315686

namespace A216865

/-- `A047473(A087475(n))-A047473(A047473(n+1))` -/
def P452883527349315686.Spec : Prop :=
  ∀ n, P452883527349315686.a n = A216865 n

end A216865

/-! ## A216865.P16645725321375957052

`A047608(A114949(n))-A047608(A047608(n+1))`
-/

namespace A216865.P16645725321375957052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047608 (A114949 n).toNat - A047608 (A047608 (n + 1)).toNat

end

end A216865.P16645725321375957052

namespace A216865

/-- `A047608(A114949(n))-A047608(A047608(n+1))` -/
def P16645725321375957052.Spec : Prop :=
  ∀ n, P16645725321375957052.a n = A216865 n

end A216865

/-! ## A216865.P9635798369617069312

`A047436(A117619(n))-A047436(A047436(n+1))`
-/

namespace A216865.P9635798369617069312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047436 (A117619 n).toNat - A047436 (A047436 (n + 1)).toNat

end

end A216865.P9635798369617069312

namespace A216865

/-- `A047436(A117619(n))-A047436(A047436(n+1))` -/
def P9635798369617069312.Spec : Prop :=
  ∀ n, P9635798369617069312.a n = A216865 n

end A216865

/-! ## A216865.P9388936331192574914

`A047457(A117951(n))-A047457(A047457(n+1))`
-/

namespace A216865.P9388936331192574914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047457 (A117951 n).toNat - A047457 (A047457 (n + 1)).toNat

end

end A216865.P9388936331192574914

namespace A216865

/-- `A047457(A117951(n))-A047457(A047457(n+1))` -/
def P9388936331192574914.Spec : Prop :=
  ∀ n, P9388936331192574914.a n = A216865 n

end A216865

/-! ## A216865.P3839719663930167557

`A047468(A117950(n))-A047468(A047468(n+1))`
-/

namespace A216865.P3839719663930167557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047468 (A117950 n).toNat - A047468 (A047468 (n + 1)).toNat

end

end A216865.P3839719663930167557

namespace A216865

/-- `A047468(A117950(n))-A047468(A047468(n+1))` -/
def P3839719663930167557.Spec : Prop :=
  ∀ n, P3839719663930167557.a n = A216865 n

end A216865

/-! ## A216865.P1917450824848143394

`A047589(A189833(n))-A047589(A047589(n+1))`
-/

namespace A216865.P1917450824848143394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047589 (A189833 n).toNat - A047589 (A047589 (n + 1)).toNat

end

end A216865.P1917450824848143394

namespace A216865

/-- `A047589(A189833(n))-A047589(A047589(n+1))` -/
def P1917450824848143394.Spec : Prop :=
  ∀ n, P1917450824848143394.a n = A216865 n

end A216865

/-!
# A216868: Nicolas's sequence whose positivity is equivalent to the Riemann hypothesis.

The programs for A216868, there is no canonical definition to state claims against.
-/

/-! ## A216868.P5327937526503270498

`A088468(A349291(n))+1`
-/

namespace A216868.P5327937526503270498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088468 (A349291 n).toNat + 1

end

end A216868.P5327937526503270498

/-!
# A216871: 16k^2-16k-4 interleaved with 16k^2+4 for k>=0.

The programs for A216871, the canonical program `A216871.P6683535733891252522` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216871 has offset 0).

The definition of A216871 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216871.P10398896771476666016

`ogf((-4+12x-12x^2+20x^3)/(1-2x+2x^3-x^4))`
-/

namespace A216871.P10398896771476666016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-4, 12, -12, 20] [1, -2, 0, 2, -1] n

end

end A216871.P10398896771476666016

namespace A216871

/-- `ogf((-4+12x-12x^2+20x^3)/(1-2x+2x^3-x^4))` -/
def P10398896771476666016.Spec : Prop :=
  ∀ n, P10398896771476666016.a n = A216871 n

/-- Found by the tactic `generating_function`. -/
theorem P10398896771476666016.correct : P10398896771476666016.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216871, Nat.add_sub_cancel, A216871.P10398896771476666016.a, A216871.P6683535733891252522.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216871

/-! ## A216871.P6683535733891252522

`2*(2*n*(n-2)-3*(-1)^n+1)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216871

/-- `2*(2*n*(n-2)-3*(-1)^n+1)` -/
def P6683535733891252522.Spec : Prop :=
  ∀ n, P6683535733891252522.a n = A216871 n

theorem P6683535733891252522.correct : P6683535733891252522.Spec := by
  intro n
  simp only [A216871]

end A216871

/-! ## A216871.P247708650478674995

`4*A216876(n)/5`
-/

namespace A216871.P247708650478674995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A216876 n : ℚ) / 5

end

end A216871.P247708650478674995

namespace A216871

/-- `4*A216876(n)/5` -/
def P247708650478674995.Spec : Prop :=
  ∀ n, P247708650478674995.a n = (A216871 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P247708650478674995.correct : P247708650478674995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216871] [A216871.P247708650478674995.a, A216871.P6683535733891252522.a] [A216876, A216876.P10627032134044255838.a]

end A216871

/-! ## A216871.P9347225160971749183

`A033996(n)-A017569(A052928(n))`
-/

namespace A216871.P9347225160971749183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033996 n - A017569 (A052928 n).toNat

end

end A216871.P9347225160971749183

namespace A216871

/-- `A033996(n)-A017569(A052928(n))` -/
def P9347225160971749183.Spec : Prop :=
  ∀ n, P9347225160971749183.a n = A216871 n

end A216871

/-! ## A216871.P4343042831456631284

`A033996(n)-A259755(A109613(n))`
-/

namespace A216871.P4343042831456631284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033996 n - A259755 (A109613 n).toNat

end

end A216871.P4343042831456631284

namespace A216871

/-- `A033996(n)-A259755(A109613(n))` -/
def P4343042831456631284.Spec : Prop :=
  ∀ n, P4343042831456631284.a n = A216871 n

end A216871

/-! ## A216871.P15076820990200444639

`A214405(n+1)+A216865(n+1)-A214393(n)`
-/

namespace A216871.P15076820990200444639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214405 (n + 1) + (A216865 (n + 1) - A214393 n)

end

end A216871.P15076820990200444639

namespace A216871

/-- `A214405(n+1)+A216865(n+1)-A214393(n)` -/
def P15076820990200444639.Spec : Prop :=
  ∀ n, P15076820990200444639.a n = A216871 n

/-- Found by the tactic `unfold_references`. -/
theorem P15076820990200444639.correct : P15076820990200444639.Spec := by
  intro n
  simp only [A216871, Nat.add_sub_cancel, A216871.P15076820990200444639.a, A216871.P6683535733891252522.a, A214393, A214393.P6929107440291149389.a, A214405, A214405.P14539094166080315683.a, A216865, A216865.P1164825535192347302.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A216871

/-! ## A216871.P13412714353401826232

`2*A216844(2*n)-A216865(n+1)`
-/

namespace A216871.P13412714353401826232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A216844 (2 * n) - A216865 (n + 1)

end

end A216871.P13412714353401826232

namespace A216871

/-- `2*A216844(2*n)-A216865(n+1)` -/
def P13412714353401826232.Spec : Prop :=
  ∀ n, P13412714353401826232.a n = A216871 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13412714353401826232.correct : P13412714353401826232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216871] [A216871.P13412714353401826232.a, A216871.P6683535733891252522.a] [A216844, A216844.P8371499077919303544.a, A216865, A216865.P1164825535192347302.a]

end A216871

/-! ## A216871.P18284192967927490413

`A216865(2*n)/2-A216865(n+1)`
-/

namespace A216871.P18284192967927490413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216865 (2 * n) : ℚ) / 2 - (A216865 (n + 1) : ℚ)

end

end A216871.P18284192967927490413

namespace A216871

/-- `A216865(2*n)/2-A216865(n+1)` -/
def P18284192967927490413.Spec : Prop :=
  ∀ n, P18284192967927490413.a n = (A216871 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18284192967927490413.correct : P18284192967927490413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216871] [A216871.P18284192967927490413.a, A216871.P6683535733891252522.a] [A216865, A216865.P1164825535192347302.a]

end A216871

/-! ## A216871.P3819775351997716941

`A008598(A004652(n))-A017113(n)`
-/

namespace A216871.P3819775351997716941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008598 (A004652 n).toNat - A017113 n

end

end A216871.P3819775351997716941

namespace A216871

/-- `A008598(A004652(n))-A017113(n)` -/
def P3819775351997716941.Spec : Prop :=
  ∀ n, P3819775351997716941.a n = A216871 n

end A216871

/-! ## A216871.P5594153073900010677

`A016825(A142717(n+2))-A016825(8*n+6)`
-/

namespace A216871.P5594153073900010677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (A142717 (n + 2)).toNat - A016825 (8 * n + 6)

end

end A216871.P5594153073900010677

namespace A216871

/-- `A016825(A142717(n+2))-A016825(8*n+6)` -/
def P5594153073900010677.Spec : Prop :=
  ∀ n, P5594153073900010677.a n = A216871 n

end A216871

/-! ## A216871.P11647232074958350947

`A216865(A216844(n)+n)/A216844(n)`
-/

namespace A216871.P11647232074958350947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216865 (A216844 n + (n : ℤ)).toNat : ℚ) / (A216844 n : ℚ)

end

end A216871.P11647232074958350947

namespace A216871

/-- `A216865(A216844(n)+n)/A216844(n)` -/
def P11647232074958350947.Spec : Prop :=
  ∀ n, P11647232074958350947.a n = (A216871 n : ℚ)

end A216871

/-!
# A216873: Numbers n such that 2^n in decimal has at least 9 of the digits 0-9 appearing a prime number of times.

The programs for A216873, there is no canonical definition to state claims against.
-/

/-! ## A216873.P17237913809599296010

`A216872(lt[0, A127323(n)])`
-/

namespace A216873.P17237913809599296010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127323 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216872 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A216873.P17237913809599296010

/-!
# A216875: 20k^2-40k+10 interleaved with 20k^2-20k+10 for k>=0.

The programs for A216875, the canonical program `A216875.P11843200311745239715` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216875 has offset 0).

The definition of A216875 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216875.P11843200311745239715

`ogf((10-10x-30x^2+50x^3)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216875

/-- `ogf((10-10x-30x^2+50x^3)/(1-2x+2x^3-x^4))` -/
def P11843200311745239715.Spec : Prop :=
  ∀ n, P11843200311745239715.a n = A216875 n

theorem P11843200311745239715.correct : P11843200311745239715.Spec := by
  intro n
  simp only [A216875]

end A216875

/-! ## A216875.P14149961566183449616

`5/2*(2*n*(n-4)-3*(-1)^n+7)`
-/

namespace A216875.P14149961566183449616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 2 * ((2 * n : ℤ) * ((n : ℤ) - 4) - 3 * (-1) ^ n + 7 : ℚ)

end

end A216875.P14149961566183449616

namespace A216875

/-- `5/2*(2*n*(n-4)-3*(-1)^n+7)` -/
def P14149961566183449616.Spec : Prop :=
  ∀ n, P14149961566183449616.a n = (A216875 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14149961566183449616.correct : P14149961566183449616.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216875, Nat.add_sub_cancel, A216875.P14149961566183449616.a, A216875.P11843200311745239715.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216875

/-! ## A216875.P3679833448115953313

`5*(or(3, (2-n)²-1)-1)`
-/

namespace A216875.P3679833448115953313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (Int.lor 3 ((2 - (n : ℤ)) ^ 2 - 1) - 1)

end

end A216875.P3679833448115953313

namespace A216875

/-- `5*(or(3, (2-n)²-1)-1)` -/
def P3679833448115953313.Spec : Prop :=
  ∀ n, P3679833448115953313.a n = A216875 n

end A216875

/-! ## A216875.P11273464383669857386

`5*A216865(n)/4`
-/

namespace A216875.P11273464383669857386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * A216865 n : ℚ) / 4

end

end A216875.P11273464383669857386

namespace A216875

/-- `5*A216865(n)/4` -/
def P11273464383669857386.Spec : Prop :=
  ∀ n, P11273464383669857386.a n = (A216875 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11273464383669857386.correct : P11273464383669857386.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216875, Nat.add_sub_cancel, A216875.P11273464383669857386.a, A216875.P11843200311745239715.a, A216865, A216865.P1164825535192347302.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [10, -10, -30, 50] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216875

/-! ## A216875.P10922772004216478358

`A216844(n)/(1/2)²+or(3, (2-n)²-1)-1`
-/

namespace A216875.P10922772004216478358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216844 n : ℚ) / ((1 : ℚ) / 2) ^ 2 + (Int.lor 3 ((2 - (n : ℤ)) ^ 2 - 1) - 1 : ℚ)

end

end A216875.P10922772004216478358

namespace A216875

/-- `A216844(n)/(1/2)²+or(3, (2-n)²-1)-1` -/
def P10922772004216478358.Spec : Prop :=
  ∀ n, P10922772004216478358.a n = (A216875 n : ℚ)

end A216875

/-! ## A216875.P5809023263657610080

`A216865(n)+A216844(n)`
-/

namespace A216875.P5809023263657610080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216865 n + A216844 n

end

end A216875.P5809023263657610080

namespace A216875

/-- `A216865(n)+A216844(n)` -/
def P5809023263657610080.Spec : Prop :=
  ∀ n, P5809023263657610080.a n = A216875 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5809023263657610080.correct : P5809023263657610080.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216875, Nat.add_sub_cancel, A216875.P5809023263657610080.a, A216875.P11843200311745239715.a, A216844, A216844.P8371499077919303544.a, A216865, A216865.P1164825535192347302.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [10, -10, -30, 50] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -2, -6, 10] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216875

/-! ## A216875.P9967381331108344202

`2*A216852(n)-A216865(n)`
-/

namespace A216875.P9967381331108344202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A216852 n - A216865 n

end

end A216875.P9967381331108344202

namespace A216875

/-- `2*A216852(n)-A216865(n)` -/
def P9967381331108344202.Spec : Prop :=
  ∀ n, P9967381331108344202.a n = A216875 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9967381331108344202.correct : P9967381331108344202.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216875, Nat.add_sub_cancel, A216875.P9967381331108344202.a, A216875.P11843200311745239715.a, A216852, A216852.P14048646891364453232.a, A216865, A216865.P1164825535192347302.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [10, -10, -30, 50] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216875

/-! ## A216875.P14431592843411310860

`2*A017329(A004652(n))-A008602(n)`
-/

namespace A216875.P14431592843411310860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A017329 (A004652 n).toNat - A008602 n

end

end A216875.P14431592843411310860

namespace A216875

/-- `2*A017329(A004652(n))-A008602(n)` -/
def P14431592843411310860.Spec : Prop :=
  ∀ n, P14431592843411310860.a n = A216875 n

end A216875

/-! ## A216875.P1104183804616811289

`A090773(A027691(n))-A090773(A090773(n+1))`
-/

namespace A216875.P1104183804616811289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090773 (A027691 n).toNat - A090773 (A090773 (n + 1)).toNat

end

end A216875.P1104183804616811289

namespace A216875

/-- `A090773(A027691(n))-A090773(A090773(n+1))` -/
def P1104183804616811289.Spec : Prop :=
  ∀ n, P1104183804616811289.a n = A216875 n

end A216875

/-!
# A216876: 20k^2-20k-5 interleaved with 20k^2+5 for k=>0.

The programs for A216876, the canonical program `A216876.P10627032134044255838` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216876 has offset 0).

The definition of A216876 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216876.P10627032134044255838

`ogf((-5+15x-15x^2+25x^3)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216876

/-- `ogf((-5+15x-15x^2+25x^3)/(1-2x+2x^3-x^4))` -/
def P10627032134044255838.Spec : Prop :=
  ∀ n, P10627032134044255838.a n = A216876 n

theorem P10627032134044255838.correct : P10627032134044255838.Spec := by
  intro n
  simp only [A216876]

end A216876

/-! ## A216876.P6049328508055341821

`5/2*(2*n*(n-2)-3*(-1)^n+1)`
-/

namespace A216876.P6049328508055341821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 2 * ((2 * n : ℤ) * ((n : ℤ) - 2) - 3 * (-1) ^ n + 1 : ℚ)

end

end A216876.P6049328508055341821

namespace A216876

/-- `5/2*(2*n*(n-2)-3*(-1)^n+1)` -/
def P6049328508055341821.Spec : Prop :=
  ∀ n, P6049328508055341821.a n = (A216876 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6049328508055341821.correct : P6049328508055341821.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216876, Nat.add_sub_cancel, A216876.P6049328508055341821.a, A216876.P10627032134044255838.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216876

/-! ## A216876.P6421649298113219681

`5*A216871(n)/4`
-/

namespace A216876.P6421649298113219681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * A216871 n : ℚ) / 4

end

end A216876.P6421649298113219681

namespace A216876

/-- `5*A216871(n)/4` -/
def P6421649298113219681.Spec : Prop :=
  ∀ n, P6421649298113219681.a n = (A216876 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6421649298113219681.correct : P6421649298113219681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216876, Nat.add_sub_cancel, A216876.P6421649298113219681.a, A216876.P10627032134044255838.a, A216871, A216871.P6683535733891252522.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-5, 15, -15, 25] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216876

/-! ## A216876.P11692015838299019349

`A216875(2*n)/2-A216875(n+1)`
-/

namespace A216876.P11692015838299019349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216875 (2 * n) : ℚ) / 2 - (A216875 (n + 1) : ℚ)

end

end A216876.P11692015838299019349

namespace A216876

/-- `A216875(2*n)/2-A216875(n+1)` -/
def P11692015838299019349.Spec : Prop :=
  ∀ n, P11692015838299019349.a n = (A216876 n : ℚ)

end A216876

/-! ## A216876.P6345616198063337218

`A008602(A004652(n))-A017329(n)`
-/

namespace A216876.P6345616198063337218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008602 (A004652 n).toNat - A017329 n

end

end A216876.P6345616198063337218

namespace A216876

/-- `A008602(A004652(n))-A017329(n)` -/
def P6345616198063337218.Spec : Prop :=
  ∀ n, P6345616198063337218.a n = A216876 n

end A216876

/-! ## A216876.P1686937077346363882

`A216875(A216844(n)+n)/A216844(n)`
-/

namespace A216876.P1686937077346363882
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216875 (A216844 n + (n : ℤ)).toNat : ℚ) / (A216844 n : ℚ)

end

end A216876.P1686937077346363882

namespace A216876

/-- `A216875(A216844(n)+n)/A216844(n)` -/
def P1686937077346363882.Spec : Prop :=
  ∀ n, P1686937077346363882.a n = (A216876 n : ℚ)

end A216876

/-!
# A216877: Number of ordered integers (x,y) satisfying x^(2/3) + y^(2/3) <= n^(2/3).

The programs for A216877, there is no canonical definition to state claims against.
-/

/-! ## A216877.P12723473267764644948

`eq[A244145(n+1), A387120(n+1)]`
-/

namespace A216877.P12723473267764644948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387120 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216877.P12723473267764644948

/-! ## A216877.P1690297045988459582

`eq[A245192(n+1), A387120(n+1)]`
-/

namespace A216877.P1690297045988459582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245192 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387120 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216877.P1690297045988459582

/-! ## A216877.P181121957324068722

`eq[A305831(n+1), A387120(n+1)]`
-/

namespace A216877.P181121957324068722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305831 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387120 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216877.P181121957324068722

/-! ## A216877.P10970953773783816039

`eq[A305832(n+1), A387120(n+1)]`
-/

namespace A216877.P10970953773783816039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387120 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216877.P10970953773783816039

/-!
# A216878: G.f. satisfies: A(x) = 1 / Product_{n>=1} (1 + x^n*A(x)) * (1 + x^n/A(x)) * (1-x^n).

The programs for A216878, there is no canonical definition to state claims against.
-/

/-! ## A216878.P369421174293497851

`(-1)^n*A046155(A107591(n))-A105307(A174006(n+2))`
-/

namespace A216878.P369421174293497851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A046155 (A107591 n).toNat - A105307 (A174006 (n + 2)).toNat

end

end A216878.P369421174293497851

/-!
# A216879: G.f. satisfies: A(x) = sqrt( theta_3(x*A(x)) / theta_4(x*A(x)) ).

The programs for A216879, there is no canonical definition to state claims against.
-/

/-! ## A216879.P15781643400924860922

`A098380(A101892(n+1))`
-/

namespace A216879.P15781643400924860922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098380 (A101892 (n + 1)).toNat

end

end A216879.P15781643400924860922

/-!
# A216880: Numbers of the form 3p - 2 where p and 6p + 1 are prime.

The programs for A216880, there is no canonical definition to state claims against.
-/

/-! ## A216880.P9101118542219884152

`3*A007693(1+n)-2`
-/

namespace A216880.P9101118542219884152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A007693 (1 + n) - 2

end

end A216880.P9101118542219884152

/-! ## A216880.P10097357910058301664

`(A051644(1+n)-5)/2`
-/

namespace A216880.P10097357910058301664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051644 (1 + n) - 5 : ℚ) / 2

end

end A216880.P10097357910058301664

/-! ## A216880.P16719005585863023314

`(p?[6*A000040(n+1)+1]-5)/2`
-/

namespace A216880.P16719005585863023314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A000040 (n + 1) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 5 : ℚ) / 2

end

end A216880.P16719005585863023314

/-! ## A216880.P16626045467831464707

`3*p?[A024899(n+1)]-2`
-/

namespace A216880.P16626045467831464707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A216880.P16626045467831464707

/-! ## A216880.P1675378672256968141

`A062380(A007693(n+1))`
-/

namespace A216880.P1675378672256968141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062380 (A007693 (n + 1)).toNat

end

end A216880.P1675378672256968141

/-! ## A216880.P18200509662270745204

`A016777(A007693(n+1)-1)`
-/

namespace A216880.P18200509662270745204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A007693 (n + 1) - 1).toNat

end

end A216880.P18200509662270745204

/-! ## A216880.P2069579010329910587

`A016789(p?[A024899(n+1)])-4`
-/

namespace A216880.P2069579010329910587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat - 4

end

end A216880.P2069579010329910587

/-! ## A216880.P14061885345121491204

`(p?[A016921(A000040(n+1))]-5)/2`
-/

namespace A216880.P14061885345121491204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 (A000040 (n + 1)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 5 : ℚ) / 2

end

end A216880.P14061885345121491204

/-! ## A216880.P8886845399023004767

`(record[A006530(A178662(n+1))]-5)/2`
-/

namespace A216880.P8886845399023004767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A178662 (n + 1)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 5 : ℚ) / 2

end

end A216880.P8886845399023004767

/-!
# A216882: Primes p such that x^7 = 5 has a solution mod p.

The programs for A216882, there is no canonical definition to state claims against.
-/

/-! ## A216882.P5428726301168012661

`A000040(lt[A353955(n+1), A353985(n+2)])`
-/

namespace A216882.P5428726301168012661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353985 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A216882.P5428726301168012661

/-! ## A216882.P641134234335025579

`A000040(∑[(A381433(2*n+5)%3)!])`
-/

namespace A216882.P641134234335025579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.tmod (A381433 (2 * n + 5)) 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A216882.P641134234335025579

/-! ## A216882.P3415209549239493563

`∪[A042966(n+1)%A181114(n+1), A040975(n+1)]`
-/

namespace A216882.P3415209549239493563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A042966 (n + 1)) (A181114 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040975 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216882.P3415209549239493563

/-!
# A216883: Primes p such that x^31 = 2 has a solution mod p.

The programs for A216883, there is no canonical definition to state claims against.
-/

/-! ## A216883.P1274901739190448848

`eq[A003415(n), A214570(A324500(2*n+3))]`
-/

namespace A216883.P1274901739190448848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214570 (A324500 (2 * n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216883.P1274901739190448848

/-! ## A216883.P14323252558091806715

`lt[A000040(A061034(2*n+3)), A055671(n)]`
-/

namespace A216883.P14323252558091806715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A061034 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216883.P14323252558091806715

/-! ## A216883.P17625866603465357575

`eq[A001222(n+1), A113010(A061142(2*n+5))]+1`
-/

namespace A216883.P17625866603465357575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113010 (A061142 (2 * n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A216883.P17625866603465357575

/-! ## A216883.P17555650987969432638

`eq[A032741(n), A146865(A032741(n+4))]`
-/

namespace A216883.P17555650987969432638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146865 (A032741 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216883.P17555650987969432638

/-! ## A216883.P6622321170897537716

`record[A151799(n+3)%A220072(n+4)]`
-/

namespace A216883.P6622321170897537716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A151799 (n + 3)) (A220072 (n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216883.P6622321170897537716

/-! ## A216883.P11184331435696458158

`lt[A166133(n+1), A255338(A055671(n))]`
-/

namespace A216883.P11184331435696458158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166133 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255338 (A055671 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216883.P11184331435696458158

/-! ## A216883.P15114994471959495497

`record[A335285(2*(n+1))%A338419(3*n+2)]`
-/

namespace A216883.P15114994471959495497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335285 (2 * (n + 1))) (A338419 (3 * n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216883.P15114994471959495497

/-! ## A216883.P535806950042939250

`A006530(Δ[A007504(n)]*A179269(n))`
-/

namespace A216883.P535806950042939250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((f1 (n + 1) - f1 n) * A179269 n).toNat

end

end A216883.P535806950042939250

/-!
# A216884: Primes p such that x^61 = 2 has a solution mod p.

The programs for A216884, the canonical program `A216884.P17864295657923968855` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216884 has offset 1).

The definition of A216884 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216884.P22525553634814879

`eq[A003415(n), A304042(A009994(n+1))]`
-/

namespace A216884.P22525553634814879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304042 (A009994 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216884.P22525553634814879

namespace A216884

/-- `eq[A003415(n), A304042(A009994(n+1))]` -/
def P22525553634814879.Spec : Prop :=
  ∀ n, (P22525553634814879.a n : ℤ) = A216884 (n + 1)

end A216884

/-! ## A216884.P17864295657923968855

`A000040(A323048(n+1)+char[A323048(n+1)])`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216884

/-- `A000040(A323048(n+1)+char[A323048(n+1)])` -/
def P17864295657923968855.Spec : Prop :=
  ∀ n, P17864295657923968855.a n = A216884 (n + 1)

theorem P17864295657923968855.correct : P17864295657923968855.Spec := by
  intro n
  simp only [A216884, Nat.add_sub_cancel]

end A216884

/-! ## A216884.P5682065420512667374

`lt[28^A065413(n+1), A004011(A055671(n))]`
-/

namespace A216884.P5682065420512667374
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (28 : ℚ) ^ (A065413 (n + 1) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004011 (A055671 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A216884.P5682065420512667374

namespace A216884

/-- `lt[28^A065413(n+1), A004011(A055671(n))]` -/
def P5682065420512667374.Spec : Prop :=
  ∀ n, (P5682065420512667374.a n : ℤ) = A216884 (n + 1)

end A216884

/-!
# A216885: Primes p such that x^47 = 2 has a solution mod p.

The programs for A216885, there is no canonical definition to state claims against.
-/

/-! ## A216885.P17565826099841177341

`eq[A040081(n+1), A121373(A314794(3*(n+1)))]`
-/

namespace A216885.P17565826099841177341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A314794 (3 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216885.P17565826099841177341

/-! ## A216885.P11048296738148302665

`eq[A014963(A153355(2*n+5)), A018783(n)]`
-/

namespace A216885.P11048296738148302665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A153355 (2 * n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216885.P11048296738148302665

/-! ## A216885.P9486586394485042338

`eq[A074206(n), A267922(A007091(n))]`
-/

namespace A216885.P9486586394485042338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267922 (A007091 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216885.P9486586394485042338

/-! ## A216885.P11184182276560144417

`eq[A003415(n), A325133(A084549(3*n+1))]`
-/

namespace A216885.P11184182276560144417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325133 (A084549 (3 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216885.P11184182276560144417

/-! ## A216885.P18440071920976927081

`eq[A018783(n), A071332(A239061(3*(n+1)))]`
-/

namespace A216885.P18440071920976927081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071332 (A239061 (3 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216885.P18440071920976927081

/-! ## A216885.P3750908494958985342

`lt[A328771(n+3), A032741(A055671(n))]`
-/

namespace A216885.P3750908494958985342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328771 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A055671 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216885.P3750908494958985342

/-! ## A216885.P17289324213064418955

`A006530(A000040(n+1)*A325353(n))`
-/

namespace A216885.P17289324213064418955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000040 (n + 1) * A325353 n).toNat

end

end A216885.P17289324213064418955

/-!
# A216887: Primes p such that x^67 = 2 has a solution mod p.

The programs for A216887, the canonical program `A216887.P7016313047720049362` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216887 has offset 1).

The definition of A216887 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216887.P13165065443699067015

`eq[A003415(n), A270419(A210719(n+1))]`
-/

namespace A216887.P13165065443699067015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270419 (A210719 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216887.P13165065443699067015

namespace A216887

/-- `eq[A003415(n), A270419(A210719(n+1))]` -/
def P13165065443699067015.Spec : Prop :=
  ∀ n, (P13165065443699067015.a n : ℤ) = A216887 (n + 1)

end A216887

/-! ## A216887.P821378150234618190

`eq[A003415(n), A347131(A069104(n+5))]`
-/

namespace A216887.P821378150234618190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347131 (A069104 (n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216887.P821378150234618190

namespace A216887

/-- `eq[A003415(n), A347131(A069104(n+5))]` -/
def P821378150234618190.Spec : Prop :=
  ∀ n, (P821378150234618190.a n : ℤ) = A216887 (n + 1)

end A216887

/-! ## A216887.P7016313047720049362

`eq[A003415(A050376(2*(n+2))), A003415(n)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A216887

/-- `eq[A003415(A050376(2*(n+2))), A003415(n)]` -/
def P7016313047720049362.Spec : Prop :=
  ∀ n, (P7016313047720049362.a n : ℤ) = A216887 (n + 1)

theorem P7016313047720049362.correct : P7016313047720049362.Spec := by
  intro n
  simp only [A216887, Nat.add_sub_cancel]

end A216887

/-! ## A216887.P17842200186875975963

`eq[A071178(A050376(2*(n+2))), A074206(n)]`
-/

namespace A216887.P17842200186875975963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071178 (A050376 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216887.P17842200186875975963

namespace A216887

/-- `eq[A071178(A050376(2*(n+2))), A074206(n)]` -/
def P17842200186875975963.Spec : Prop :=
  ∀ n, (P17842200186875975963.a n : ℤ) = A216887 (n + 1)

end A216887

/-! ## A216887.P3767006843498557739

`eq[A078898(A050376(2*(n+2))), A078898(n)]`
-/

namespace A216887.P3767006843498557739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A050376 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216887.P3767006843498557739

namespace A216887

/-- `eq[A078898(A050376(2*(n+2))), A078898(n)]` -/
def P3767006843498557739.Spec : Prop :=
  ∀ n, (P3767006843498557739.a n : ℤ) = A216887 (n + 1)

end A216887

/-! ## A216887.P13826785256853495044

`record[A080891(A325319(n+4))²*A162753(n)]`
-/

namespace A216887.P13826785256853495044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080891 (A325319 (n + 4)).toNat ^ 2 * A162753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216887.P13826785256853495044

namespace A216887

/-- `record[A080891(A325319(n+4))²*A162753(n)]` -/
def P13826785256853495044.Spec : Prop :=
  ∀ n, P13826785256853495044.a n = A216887 (n + 1)

end A216887

/-! ## A216887.P1062942727223057306

`A000040(A085736(n+4)-3)`
-/

namespace A216887.P1062942727223057306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A085736 (n + 4) - 3).toNat

end

end A216887.P1062942727223057306

namespace A216887

/-- `A000040(A085736(n+4)-3)` -/
def P1062942727223057306.Spec : Prop :=
  ∀ n, P1062942727223057306.a n = A216887 (n + 1)

end A216887

/-! ## A216887.P14925524301327757735

`lt[A243854(n+2), A000267(A055671(n))]`
-/

namespace A216887.P14925524301327757735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243854 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A055671 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216887.P14925524301327757735

namespace A216887

/-- `lt[A243854(n+2), A000267(A055671(n))]` -/
def P14925524301327757735.Spec : Prop :=
  ∀ n, (P14925524301327757735.a n : ℤ) = A216887 (n + 1)

end A216887

/-! ## A216887.P2935606135364045004

`A000040(n+1)+2*A249832(A193845(n))`
-/

namespace A216887.P2935606135364045004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2 * A249832 (A193845 n).toNat

end

end A216887.P2935606135364045004

namespace A216887

/-- `A000040(n+1)+2*A249832(A193845(n))` -/
def P2935606135364045004.Spec : Prop :=
  ∀ n, P2935606135364045004.a n = A216887 (n + 1)

end A216887

/-!
# A216888: Numbers k such that 6*3^k + 1 is prime.

The programs for A216888, there is no canonical definition to state claims against.
-/

/-! ## A216888.P15647854553075801158

`A003306(n+2)-1`
-/

namespace A216888.P15647854553075801158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003306 (n + 2) - 1

end

end A216888.P15647854553075801158

/-! ## A216888.P419903966256274558

`∑[Δ[A003306(n+1)]%∑[2^n]]`
-/

namespace A216888.P419903966256274558
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003306 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216888.P419903966256274558

/-! ## A216888.P9685740622808641773

`eq[2, A239676(n+1)]`
-/

namespace A216888.P9685740622808641773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216888.P9685740622808641773

/-! ## A216888.P16386619239456316659

`A023443(A003306(n+2))`
-/

namespace A216888.P16386619239456316659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A003306 (n + 2)).toNat

end

end A216888.P16386619239456316659

/-! ## A216888.P17521422972359650934

`eq[2, A295639(n+1)]`
-/

namespace A216888.P17521422972359650934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295639 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216888.P17521422972359650934

/-!
# A216889: Numbers k such that 12*3^k + 1 is prime.

The programs for A216889, there is no canonical definition to state claims against.
-/

/-! ## A216889.P11750754576890993865

`A005537(n+2)-1`
-/

namespace A216889.P11750754576890993865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005537 (n + 2) - 1

end

end A216889.P11750754576890993865

/-! ## A216889.P11583366044167664364

`∑[Δ[A005537(n+1)]%(4^n)]`
-/

namespace A216889.P11583366044167664364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005537 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216889.P11583366044167664364

/-! ## A216889.P11969186769541603489

`∑[Δ[A005537(n+1)]*A178334(n)]`
-/

namespace A216889.P11969186769541603489
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005537 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A178334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216889.P11969186769541603489

/-! ## A216889.P392755869226011345

`A326055(A005537(n+2))`
-/

namespace A216889.P392755869226011345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326055 (A005537 (n + 2)).toNat

end

end A216889.P392755869226011345

/-! ## A216889.P6427578905585610739

`A010848(A005537(n+2))`
-/

namespace A216889.P6427578905585610739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010848 (A005537 (n + 2)).toNat

end

end A216889.P6427578905585610739

/-!
# A216890: Numbers n such that 14*3^n + 1 is prime.

The programs for A216890, there is no canonical definition to state claims against.
-/

/-! ## A216890.P2921769963208267036

`∑[A319338(A303801(n+1)+2)]`
-/

namespace A216890.P2921769963208267036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319338 (A303801 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216890.P2921769963208267036

/-!
# A216892: Number of unspecified amplitude coefficients in an n-particle supersymmetric Yang-Mills Lagrangian (with maximum helicity violation, 4 charges) on the three-loop level.

The programs for A216892, there is no canonical definition to state claims against.
-/

/-! ## A216892.P17994454075643488933

`A289182(n+1)+A289182(A299275(n))`
-/

namespace A216892.P17994454075643488933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289182 (n + 1) + A289182 (A299275 n).toNat

end

end A216892.P17994454075643488933

/-! ## A216892.P3101540261549518507

`A005895(2*(n+2))-A240508(A240508(n+3))`
-/

namespace A216892.P3101540261549518507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005895 (2 * (n + 2)) - A240508 (A240508 (n + 3)).toNat

end

end A216892.P3101540261549518507

/-!
# A216893: Fibonacci numbers whose sum of prime divisors equals two times a Fibonacci number.

The programs for A216893, there is no canonical definition to state claims against.
-/

/-! ## A216893.P3577887779134806794

`A000045(A324690(n+2)+A324679(n))`
-/

namespace A216893.P3577887779134806794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A324690 (n + 2) + A324679 n).toNat

end

end A216893.P3577887779134806794

/-! ## A216893.P184385033887181386

`A327917(A008044(n))`
-/

namespace A216893.P184385033887181386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327917 (A008044 n).toNat

end

end A216893.P184385033887181386

/-!
# A216894: n - (sum of prime factors of n) is a positive square.

The programs for A216894, there is no canonical definition to state claims against.
-/

/-! ## A216894.P13992450957453100281

`eq[2, A000122(n+1-A008472(n+1))]+1`
-/

namespace A216894.P13992450957453100281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 ((n + 1 : ℤ) - A008472 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A216894.P13992450957453100281

/-!
# A216898: a(n) = smallest number k such that both k - n^2 and k + n^2 are primes.

The programs for A216898, there is no canonical definition to state claims against.
-/

/-! ## A216898.P17159710215758409147

`A087711(n²)`
-/

namespace A216898.P17159710215758409147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087711 (n ^ 2)

end

end A216898.P17159710215758409147

/-! ## A216898.P3344923837948550086

`n²+A020483(n²)`
-/

namespace A216898.P3344923837948550086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + A020483 (n ^ 2)

end

end A216898.P3344923837948550086

/-! ## A216898.P3996052018856139148

`A020484(n²)-n²`
-/

namespace A216898.P3996052018856139148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020484 (n ^ 2) - (n ^ 2 : ℤ)

end

end A216898.P3996052018856139148

/-! ## A216898.P15804110134662764211

`n-(n*(n+1)-A020484(A000290(n)))`
-/

namespace A216898.P15804110134662764211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((n * (n + 1) : ℤ) - A020484 (A000290 n).toNat)

end

end A216898.P15804110134662764211

/-! ## A216898.P15595226049036461510

`A020483(A000290(n))+A000290(n)`
-/

namespace A216898.P15595226049036461510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020483 (A000290 n).toNat + A000290 n

end

end A216898.P15595226049036461510

