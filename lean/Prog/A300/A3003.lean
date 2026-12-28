import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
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
import SequenceMachineLib.Triangle
import Tactics.generating_function

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A300300: Number of ways to choose a multiset of strict partitions, or odd partitions, of odd numbers, whose weights sum to n.

The programs for A300300, there is no canonical definition to state claims against.
-/

/-! ## A300300.P7570725917373322669

`A120882(A374762(n))`
-/

namespace A300300.P7570725917373322669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120882 (A374762 n).toNat

end

end A300300.P7570725917373322669

/-! ## A300300.P13435917476448880789

`A338006(A206268(n))`
-/

namespace A300300.P13435917476448880789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338006 (A206268 n).toNat

end

end A300300.P13435917476448880789

/-! ## A300300.P4913608897592659330

`Δ[A000196(xor(3, A137531(n)))]`
-/

namespace A300300.P4913608897592659330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (Int.xor 3 (A137531 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A300300.P4913608897592659330

/-!
# A300301: Number of ways to choose a partition, with odd parts, of each part of a partition of n into odd parts.

The programs for A300301, there is no canonical definition to state claims against.
-/

/-! ## A300301.P15072511566749353181

`A380649(A265506(n))`
-/

namespace A300301.P15072511566749353181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380649 (A265506 n).toNat

end

end A300301.P15072511566749353181

/-! ## A300301.P8622919210163995734

`A338466(A366317(n))`
-/

namespace A300301.P8622919210163995734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338466 (A366317 n).toNat

end

end A300301.P8622919210163995734

/-! ## A300301.P3303067881891030422

`A345388(A229887(n))+A265506(n)`
-/

namespace A300301.P3303067881891030422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345388 (A229887 n).toNat + A265506 n

end

end A300301.P3303067881891030422

/-! ## A300301.P1898903383100543234

`A139338(A304990(n))`
-/

namespace A300301.P1898903383100543234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139338 (A304990 n).toNat

end

end A300301.P1898903383100543234

/-!
# A300302: Square array T(n, k) (n >= 1, k >= 1) read by antidiagonals upwards: T(n, k) is the k-th positive number whose binary representation contains the binary representation of n as a substring.

The programs for A300302, there is no canonical definition to state claims against.
-/

/-! ## A300302.P14693816584348424938

`A232615(A036561(n))+A193592(n)`
-/

namespace A300302.P14693816584348424938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232615 (A036561 n).toNat + A193592 n

end

end A300302.P14693816584348424938

/-! ## A300302.P3460817686456687538

`A051162(A038722(n+1)%A139205(n+1))`
-/

namespace A300302.P3460817686456687538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 (Int.tmod (A038722 (n + 1)) (A139205 (n + 1))).toNat

end

end A300302.P3460817686456687538

/-! ## A300302.P15018929299873484976

`A193592(n)+A001221(A036484(n))`
-/

namespace A300302.P15018929299873484976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n + A001221 (A036484 n).toNat

end

end A300302.P15018929299873484976

/-! ## A300302.P8666450331964299017

`A001222(A120458(n)*A182944(n+1))`
-/

namespace A300302.P8666450331964299017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A120458 n * A182944 (n + 1)).toNat

end

end A300302.P8666450331964299017

/-!
# A300303: Squares that are not of the form x^2 + x*y + y^2, where x and y are positive integers.

The programs for A300303, there is no canonical definition to state claims against.
-/

/-! ## A300303.P16750433308689417333

`eq[0, A374099(n)]²`
-/

namespace A300303.P16750433308689417333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374099 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A300303.P16750433308689417333

/-! ## A300303.P8850195910170988801

`filter[n², A088534(#)]`
-/

namespace A300303.P8850195910170988801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A088534 (f1 j) = 1) n)

end

end A300303.P8850195910170988801

/-! ## A300303.P5309183443551211577

`comp[A050931(1+n)]²`
-/

namespace A300303.P5309183443551211577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050931 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n ^ 2

end

end A300303.P5309183443551211577

/-! ## A300303.P15911284928579085675

`comp[A195867(1+n)]²`
-/

namespace A300303.P15911284928579085675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195867 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n ^ 2

end

end A300303.P15911284928579085675

/-! ## A300303.P7536790572459337774

`comp[A246918(n+5)]²`
-/

namespace A300303.P7536790572459337774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246918 (n + 5)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n ^ 2

end

end A300303.P7536790572459337774

/-! ## A300303.P4509144395555141462

`eq[1, A088534(n²)]²`
-/

namespace A300303.P4509144395555141462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088534 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A300303.P4509144395555141462

/-! ## A300303.P14791446271282139873

`∩[A198772(n+1), n²]`
-/

namespace A300303.P14791446271282139873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198772 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A300303.P14791446271282139873

/-! ## A300303.P2781096622492029303

`∪[A230780(n+1), n²²]²`
-/

namespace A300303.P2781096622492029303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230780 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n ^ 2

end

end A300303.P2781096622492029303

/-! ## A300303.P15878647328374375303

`comp[lt[1, A115069(n+1)]+1]²`
-/

namespace A300303.P15878647328374375303
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115069 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n ^ 2

end

end A300303.P15878647328374375303

/-! ## A300303.P12842465812655292725

`comp[lt[1, A170824(n+1)]+1]²`
-/

namespace A300303.P12842465812655292725
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170824 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n ^ 2

end

end A300303.P12842465812655292725

/-!
# A300305: Expected rounded number of draws until two persons simultaneously drawing cards with replacement from two decks of cards with m and n cards, respectively, both obtain complete collections, written as triangle T(m,n), 1 <= n <= m.

The programs for A300305, there is no canonical definition to state claims against.
-/

/-! ## A300305.P16013340899924940835

`A130253(A002062(n)*A059779(n))`
-/

namespace A300305.P16013340899924940835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130253 (A002062 n * A059779 n).toNat

end

end A300305.P16013340899924940835

/-! ## A300305.P348320753663370914

`∑[A003137(A047486(A048584(n)))]`
-/

namespace A300305.P348320753663370914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A047486 (A048584 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300305.P348320753663370914

/-! ## A300305.P3427414886655077288

`A091497(lt[A091453(n), A091467(2*(n+1))])`
-/

namespace A300305.P3427414886655077288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091453 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091467 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091497 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A300305.P3427414886655077288

/-! ## A300305.P229840272602376296

`∑[A204179(A078740(n+1))+A147781(n+1)]`
-/

namespace A300305.P229840272602376296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204179 (A078740 (n + 1)).toNat + A147781 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300305.P229840272602376296

/-! ## A300305.P2298150725386003982

`row(A357018(3*n+1)+A162247(3*n+2))`
-/

namespace A300305.P2298150725386003982
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A357018 (3 * n + 1) + A162247 (3 * n + 2)).toNat

end

end A300305.P2298150725386003982

/-!
# A300306: Expected rounded number of draws until two persons simultaneously drawing cards with replacement from two separate decks of n cards, both obtain complete collections.

The programs for A300306, there is no canonical definition to state claims against.
-/

/-! ## A300306.P2925315223733269476

`floor(∑[log(A312608(2*n+1))])`
-/

namespace A300306.P2925315223733269476
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A312608 (2 * n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A300306.P2925315223733269476

/-! ## A300306.P4011078126939016768

`round(∑[log(A184921(2*n+1))])`
-/

namespace A300306.P4011078126939016768
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A184921 (2 * n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A300306.P4011078126939016768

/-! ## A300306.P6838079005926607709

`ceil(∑[log(A269372(1+n*3))])`
-/

namespace A300306.P6838079005926607709
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A269372 (1 + n * 3) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A300306.P6838079005926607709

/-! ## A300306.P8882856404596558925

`round(∑[log(A286666(4*n+2))])`
-/

namespace A300306.P8882856404596558925
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A286666 (4 * n + 2) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A300306.P8882856404596558925

/-! ## A300306.P9412412597280935344

`ceil(log(Δ[A129505(n+1)]))`
-/

namespace A300306.P9412412597280935344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (f1 (n + 1) - f1 n : ℝ)⌉

end

end A300306.P9412412597280935344

/-!
# A300307: Number of solutions to 1 +- 3 +- 6 +- ... +- n*(n+1)/2 == 0 mod n.

The programs for A300307, there is no canonical definition to state claims against.
-/

/-! ## A300307.P16550536286801922581

`A300324(∑[n]+1)/2`
-/

namespace A300307.P16550536286801922581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300324 (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℚ) / 2

end

end A300307.P16550536286801922581

/-!
# A300308: Number of n X n 0..1 arrays with every element equal to 0, 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300308, there is no canonical definition to state claims against.
-/

/-! ## A300308.P1463472722451182144

`A300314(∑[4*n]+1)`
-/

namespace A300308.P1463472722451182144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300314 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A300308.P1463472722451182144

/-! ## A300308.P11793379902135838818

`record[A300314(A330613(n+1))]`
-/

namespace A300308.P11793379902135838818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300314 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300308.P11793379902135838818

/-! ## A300308.P8426200949167429953

`record[A003982(n)*A300314(n+1)]`
-/

namespace A300308.P8426200949167429953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A300314 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300308.P8426200949167429953

/-! ## A300308.P15532289174370352237

`record[A010052(2*n+1)*A300314(n+1)]`
-/

namespace A300308.P15532289174370352237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (2 * n + 1) * A300314 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300308.P15532289174370352237

/-!
# A300309: Number of nX3 0..1 arrays with every element equal to 0, 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300309, there is no canonical definition to state claims against.
-/

/-! ## A300309.P5002128421272291081

`A300314(∑[n+2]+4)`
-/

namespace A300309.P5002128421272291081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300314 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A300309.P5002128421272291081

/-!
# A300310: Number of nX4 0..1 arrays with every element equal to 0, 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300310, there is no canonical definition to state claims against.
-/

/-! ## A300310.P3774937060798270086

`A300314(∑[n+3]+7)`
-/

namespace A300310.P3774937060798270086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300314 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A300310.P3774937060798270086

/-!
# A300311: Number of nX5 0..1 arrays with every element equal to 0, 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300311, there is no canonical definition to state claims against.
-/

/-! ## A300311.P7235952101969226915

`A300314(A374005(n+1))`
-/

namespace A300311.P7235952101969226915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300314 (A374005 (n + 1)).toNat

end

end A300311.P7235952101969226915

/-!
# A300312: Number of nX6 0..1 arrays with every element equal to 0, 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300312, there is no canonical definition to state claims against.
-/

/-! ## A300312.P17759434282202607622

`A300314(A374007(n+1))`
-/

namespace A300312.P17759434282202607622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300314 (A374007 (n + 1)).toNat

end

end A300312.P17759434282202607622

/-!
# A300313: Number of nX7 0..1 arrays with every element equal to 0, 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300313, there is no canonical definition to state claims against.
-/

/-! ## A300313.P5755561692132593837

`A300314(A374008(n+1))`
-/

namespace A300313.P5755561692132593837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300314 (A374008 (n + 1)).toNat

end

end A300313.P5755561692132593837

/-!
# A300314: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300314, there is no canonical definition to state claims against.
-/

/-! ## A300314.P6253907950947623283

`A299682(n+1)+A025469(A240321(n+1))`
-/

namespace A300314.P6253907950947623283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299682 (n + 1) + A025469 (A240321 (n + 1)).toNat

end

end A300314.P6253907950947623283

/-! ## A300314.P1666914590893869545

`A299682(n+1)+A003982(A256748(n+1))`
-/

namespace A300314.P1666914590893869545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299682 (n + 1) + A003982 (A256748 (n + 1)).toNat

end

end A300314.P1666914590893869545

/-! ## A300314.P14324408098586198207

`A299682(n+1)+A102683(A072345(n))`
-/

namespace A300314.P14324408098586198207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299682 (n + 1) + A102683 (A072345 n).toNat

end

end A300314.P14324408098586198207

/-! ## A300314.P5406695948778526555

`A299682(n+1)+A262693(A123382(n))`
-/

namespace A300314.P5406695948778526555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299682 (n + 1) + A262693 (A123382 n).toNat

end

end A300314.P5406695948778526555

/-! ## A300314.P10460306215466045444

`A299682(n+1)+A185284(A128084(n))`
-/

namespace A300314.P10460306215466045444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299682 (n + 1) + A185284 (A128084 n).toNat

end

end A300314.P10460306215466045444

/-!
# A300315: Number of n X n 0..1 arrays with every element equal to 0, 1, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300315, there is no canonical definition to state claims against.
-/

/-! ## A300315.P1968728682721501710

`A300321(∑[4*n]+1)`
-/

namespace A300315.P1968728682721501710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300321 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A300315.P1968728682721501710

/-! ## A300315.P2295306506169951394

`record[gcd(A114327(n), A300321(n+1))]`
-/

namespace A300315.P2295306506169951394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A300321 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300315.P2295306506169951394

/-! ## A300315.P11786845235704618225

`record[and(A185917(n+1), A300321(n+1))]`
-/

namespace A300315.P11786845235704618225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A185917 (n + 1)) (A300321 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300315.P11786845235704618225

/-!
# A300316: Number of nX3 0..1 arrays with every element equal to 0, 1, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300316, there is no canonical definition to state claims against.
-/

/-! ## A300316.P3191931337572237906

`A300321(∑[n+2]+4)`
-/

namespace A300316.P3191931337572237906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300321 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A300316.P3191931337572237906

/-!
# A300317: Number of nX4 0..1 arrays with every element equal to 0, 1, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300317, there is no canonical definition to state claims against.
-/

/-! ## A300317.P16726776336340897632

`A300321(A374004(n+1))`
-/

namespace A300317.P16726776336340897632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300321 (A374004 (n + 1)).toNat

end

end A300317.P16726776336340897632

/-! ## A300317.P13402076554209876566

`A300321(A141214(n+1))`
-/

namespace A300317.P13402076554209876566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300321 (A141214 (n + 1)).toNat

end

end A300317.P13402076554209876566

/-!
# A300318: Number of nX5 0..1 arrays with every element equal to 0, 1, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300318, there is no canonical definition to state claims against.
-/

/-! ## A300318.P13303765099308712279

`A300321(A374005(n+1))`
-/

namespace A300318.P13303765099308712279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300321 (A374005 (n + 1)).toNat

end

end A300318.P13303765099308712279

/-!
# A300319: Number of n X 6 0..1 arrays with every element equal to 0, 1, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300319, there is no canonical definition to state claims against.
-/

/-! ## A300319.P4351276171614428791

`A300321(A374007(n+1))`
-/

namespace A300319.P4351276171614428791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300321 (A374007 (n + 1)).toNat

end

end A300319.P4351276171614428791

/-!
# A300320: Number of nX7 0..1 arrays with every element equal to 0, 1, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300320, there is no canonical definition to state claims against.
-/

/-! ## A300320.P18276866808313422286

`A300321(A374008(n+1))`
-/

namespace A300320.P18276866808313422286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300321 (A374008 (n + 1)).toNat

end

end A300320.P18276866808313422286

/-!
# A300321: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 1, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300321, there is no canonical definition to state claims against.
-/

/-! ## A300321.P16664885274849256631

`A299689(n+1)+A007660(A273712(n))`
-/

namespace A300321.P16664885274849256631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299689 (n + 1) + A007660 (A273712 n).toNat

end

end A300321.P16664885274849256631

/-! ## A300321.P8938127044747922476

`A299689(n+1)+A001222(A273712(n)!)`
-/

namespace A300321.P8938127044747922476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299689 (n + 1) + A001222 (Nat.factorial (A273712 n).toNat)

end

end A300321.P8938127044747922476

/-! ## A300321.P17863779395089359487

`A298154(A273712(n)!+n)`
-/

namespace A300321.P17863779395089359487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298154 (Nat.factorial (A273712 n).toNat + n)

end

end A300321.P17863779395089359487

/-! ## A300321.P12673690909258149756

`A298230(A273712(n)!+n)`
-/

namespace A300321.P12673690909258149756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298230 (Nat.factorial (A273712 n).toNat + n)

end

end A300321.P12673690909258149756

/-! ## A300321.P16035044301855026002

`A299052(A273712(n)!+n)`
-/

namespace A300321.P16035044301855026002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299052 (Nat.factorial (A273712 n).toNat + n)

end

end A300321.P16035044301855026002

/-!
# A300322: Number T(n,k) of Dyck paths of semilength n such that 2*k is the difference between the area under the right half of the path and the area under the left half of the path; triangle T(n,k), n>=0, -floor(n*(n-1)/6) <= k <= floor(n*(n-1)/6), read by rows.

The programs for A300322, there is no canonical definition to state claims against.
-/

/-! ## A300322.P8259832082824149389

`A239707(A187618(n)+A136480(2*n))`
-/

namespace A300322.P8259832082824149389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239707 (A187618 n + A136480 (2 * n)).toNat

end

end A300322.P8259832082824149389

/-! ## A300322.P8808504681120835146

`A000120(C(A128008(n+1), A359363(n)))`
-/

namespace A300322.P8808504681120835146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.choose (A128008 (n + 1)).toNat (A359363 n).toNat)

end

end A300322.P8808504681120835146

/-! ## A300322.P12358749348138232233

`A054989(A201461(n)+A057934(n+1))`
-/

namespace A300322.P12358749348138232233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054989 (A201461 n + A057934 (n + 1)).toNat

end

end A300322.P12358749348138232233

/-! ## A300322.P5396717181792277773

`A135010(A014551(n)*A270559(n+2))`
-/

namespace A300322.P5396717181792277773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (A014551 n * A270559 (n + 2)).toNat

end

end A300322.P5396717181792277773

/-!
# A300323: Number of Dyck paths of semilength n such that the area under the right half of the path equals the area under the left half of the path.

The programs for A300323, there is no canonical definition to state claims against.
-/

/-! ## A300323.P16229854052392971614

`A100196(∑[A007472(n)])`
-/

namespace A300323.P16229854052392971614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007472 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A300323.P16229854052392971614

/-! ## A300323.P270701379289783413

`A243283(A115276(n)+n)`
-/

namespace A300323.P270701379289783413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243283 (A115276 n + (n : ℤ)).toNat

end

end A300323.P270701379289783413

/-! ## A300323.P11392432400936075037

`A001462(A278989(n)+A001250(n))`
-/

namespace A300323.P11392432400936075037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A278989 n + A001250 n).toNat

end

end A300323.P11392432400936075037

/-! ## A300323.P2585978824327731851

`A003237(n)+A000571(A029965(n+1))`
-/

namespace A300323.P2585978824327731851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003237 n + A000571 (A029965 (n + 1)).toNat

end

end A300323.P2585978824327731851

/-!
# A300324: Triangle read by rows: row n gives the number of solutions to +-1 +- 3 +- 6 +- ... +- n*(n+1)/2 == k (mod n).

The programs for A300324, there is no canonical definition to state claims against.
-/

/-! ## A300324.P15916972168808700503

`and(A141429(n+1), A325821(A344789(3*n+5)))`
-/

namespace A300324.P15916972168808700503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A141429 (n + 1)) (A325821 (A344789 (3 * n + 5)).toNat)

end

end A300324.P15916972168808700503

/-! ## A300324.P17327584250905371501

`and(A260085(n+1), A292564(A052921(n)))`
-/

namespace A300324.P17327584250905371501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A260085 (n + 1)) (A292564 (A052921 n).toNat)

end

end A300324.P17327584250905371501

/-!
# A300325: Nonaliquot nontotient numbers.

The programs for A300325, there is no canonical definition to state claims against.
-/

/-! ## A300325.P1047980706887349972

`filter[A005114(1+n), A355451(#)]`
-/

namespace A300325.P1047980706887349972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355451 (f1 j).toNat = 1) n)

end

end A300325.P1047980706887349972

/-! ## A300325.P6969653851040627820

`∩[A005114(n+1), A005277(n+1)]`
-/

namespace A300325.P6969653851040627820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A300325.P6969653851040627820

/-! ## A300325.P4282215161347645670

`∩[A062545(A079695(n+1)-2)+1, A005114(n+1)]`
-/

namespace A300325.P4282215161347645670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062545 (A079695 (n + 1) - 2).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A300325.P4282215161347645670

/-! ## A300325.P16790253120241705236

`∩[A005114(n+1), A007617(n+3)]`
-/

namespace A300325.P16790253120241705236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007617 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A300325.P16790253120241705236

/-! ## A300325.P8266599727814251929

`filter[comp[A078923(n+1)], A355451(#)]`
-/

namespace A300325.P8266599727814251929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078923 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355451 (f1 j) = 1) n)

end

end A300325.P8266599727814251929

/-! ## A300325.P16280410341249383961

`eq[A070015(n), A307853(n+1)]`
-/

namespace A300325.P16280410341249383961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070015 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307853 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A300325.P16280410341249383961

/-! ## A300325.P2300064909438331890

`filter[eq[0, A070015(n)], A355451(#)]`
-/

namespace A300325.P2300064909438331890
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070015 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355451 (f1 j) = 1) n)

end

end A300325.P2300064909438331890

/-!
# A300326: Sum of the largest possible permutations that can be written without repetition of digits in each base from binary to n+1.

The programs for A300326, there is no canonical definition to state claims against.
-/

/-! ## A300326.P14900236817439475740

`∑[∑{#}[n, #*(n+1)^#]]`
-/

namespace A300326.P14900236817439475740
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), k * (n + 1) ^ k

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300326.P14900236817439475740

/-! ## A300326.P16241017948036938776

`∑[A062813(1+n)]`
-/

namespace A300326.P16241017948036938776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062813 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300326.P16241017948036938776

/-! ## A300326.P15255347673175869834

`A062813(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A300326.P15255347673175869834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A062813 (n + 1) + a (n - 1)

end

end A300326.P15255347673175869834

/-! ## A300326.P5555053194377033978

`∑[record[A062813(A020986(n))]]`
-/

namespace A300326.P5555053194377033978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062813 (A020986 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300326.P5555053194377033978

/-! ## A300326.P18007029204147488056

`∑[record[A062813(A065648(n))]]`
-/

namespace A300326.P18007029204147488056
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062813 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300326.P18007029204147488056

/-! ## A300326.P4302779455714848911

`∑[record[A062813(A152271(n))]]`
-/

namespace A300326.P4302779455714848911
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062813 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300326.P4302779455714848911

/-! ## A300326.P13959579989390396752

`∑[record[A062813(A193592(n))]]`
-/

namespace A300326.P13959579989390396752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062813 (A193592 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300326.P13959579989390396752

/-! ## A300326.P17957098095158718064

`∑[A062806(n+1)]-A062815(n+1)`
-/

namespace A300326.P17957098095158718064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062806 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A062815 (n + 1)

end

end A300326.P17957098095158718064

/-!
# A300329: Number of solutions to +-1 +- 2 +- 3 +- ... +- n == n-1 (mod n).

The programs for A300329, there is no canonical definition to state claims against.
-/

/-! ## A300329.P4713190955596658390

`A300328(∑[1+n])`
-/

namespace A300329.P4713190955596658390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300328 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A300329.P4713190955596658390

/-!
# A300330: a(n) is the product over all prime powers p^e where p^e is the highest power of p dividing n and p-1 does not divide n.

The programs for A300330, there is no canonical definition to state claims against.
-/

/-! ## A300330.P3564227516277133135

`(1+n)/A193267(1+n)`
-/

namespace A300330.P3564227516277133135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A193267 (1 + n) : ℚ)

end

end A300330.P3564227516277133135

/-! ## A300330.P3785096349663818130

`(1+n)/gcd(1+n, A075180(n))`
-/

namespace A300330.P3785096349663818130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (Int.gcd (1 + n : ℤ) (A075180 n) : ℚ)

end

end A300330.P3785096349663818130

/-! ## A300330.P12944858658963568088

`2*(n+1)/gcd(2*(n+1), A079612(n+1))`
-/

namespace A300330.P12944858658963568088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℚ) / (Int.gcd (2 * (n + 1) : ℤ) (A079612 (n + 1)) : ℚ)

end

end A300330.P12944858658963568088

/-! ## A300330.P7146144616557421191

`(n+1)*A027642(n+1)/A075180(n)`
-/

namespace A300330.P7146144616557421191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A027642 (n + 1) : ℚ) / (A075180 n : ℚ))

end

end A300330.P7146144616557421191

/-! ## A300330.P2395097121764012405

`(n+1)*A027760(n+1)/A185633(n+1)`
-/

namespace A300330.P2395097121764012405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A027760 (n + 1) : ℚ) / (A185633 (n + 1) : ℚ))

end

end A300330.P2395097121764012405

/-! ## A300330.P11393573901365565891

`lcm(n+1, A079612(n+1))/A079612(n+1)`
-/

namespace A300330.P11393573901365565891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A079612 (n + 1)) : ℚ) / (A079612 (n + 1) : ℚ)

end

end A300330.P11393573901365565891

/-! ## A300330.P243206687305604770

`A164869(n+1)/A075180(n)`
-/

namespace A300330.P243206687305604770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164869 (n + 1) : ℚ) / (A075180 n : ℚ)

end

end A300330.P243206687305604770

/-! ## A300330.P1244021867528810574

`A027760(n+1)/A001898(n+1)*A001898(n)`
-/

namespace A300330.P1244021867528810574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027760 (n + 1) : ℚ) / (A001898 (n + 1) : ℚ) * (A001898 n : ℚ)

end

end A300330.P1244021867528810574

/-! ## A300330.P16186308210491707170

`A141056(n+1)/A001898(n+1)*A001898(n)`
-/

namespace A300330.P16186308210491707170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141056 (n + 1) : ℚ) / (A001898 (n + 1) : ℚ) * (A001898 n : ℚ)

end

end A300330.P16186308210491707170

/-! ## A300330.P4008856748498865078

`gcd(n+1, A027641(n+1))`
-/

namespace A300330.P4008856748498865078
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A027641 (n + 1))

end

end A300330.P4008856748498865078

/-!
# A300331: Integers represented by a cyclotomic binary form Phi{k}(x,y) with positive integers x and y where max(x, y) >= 2 and the index k is not prime.

The programs for A300331, there is no canonical definition to state claims against.
-/

/-! ## A300331.P16561403323424050872

`∩[A296095(n+1), comp[A300332(n+1)]]`
-/

namespace A300331.P16561403323424050872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296095 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300332 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A300331.P16561403323424050872

/-! ## A300331.P16744055802458800281

`A337215(n+1)-A063667(A124497(n))`
-/

namespace A300331.P16744055802458800281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337215 (n + 1) - A063667 (A124497 n).toNat

end

end A300331.P16744055802458800281

/-! ## A300331.P794106548786148836

`A337215(n+1)-A063667(A187829(n+1)+n)`
-/

namespace A300331.P794106548786148836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337215 (n + 1) - A063667 (A187829 (n + 1) + (n : ℤ)).toNat

end

end A300331.P794106548786148836

/-! ## A300331.P17282692415145851211

`A337215(A187829(n+1))-A063667(A065262(n+1))`
-/

namespace A300331.P17282692415145851211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337215 (A187829 (n + 1)).toNat - A063667 (A065262 (n + 1)).toNat

end

end A300331.P17282692415145851211

/-! ## A300331.P12219453219863631833

`A001481(n+5)-A060175(A151514(n+1))`
-/

namespace A300331.P12219453219863631833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 5) - A060175 (A151514 (n + 1)).toNat

end

end A300331.P12219453219863631833

/-!
# A300332: Integers of the form Sum_{j in 0:p-1} x^j*y^(p-j-1) where x and y are positive integers with max(x, y) >= 2 and p is some prime.

The programs for A300332, there is no canonical definition to state claims against.
-/

/-! ## A300332.P3115963253988470839

`lt[0, A300333(n+1)]+1`
-/

namespace A300332.P3115963253988470839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300333 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A300332.P3115963253988470839

/-! ## A300332.P10021296689850630933

`lt[0, A300333(A028310(n))]`
-/

namespace A300332.P10021296689850630933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300333 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A300332.P10021296689850630933

/-! ## A300332.P11292401286360908554

`A020725(lt[0, A300333(n+1)])`
-/

namespace A300332.P11292401286360908554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300333 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A300332.P11292401286360908554

/-! ## A300332.P13632365540895703732

`lt[1, A300333(A123108(2*n))]`
-/

namespace A300332.P13632365540895703732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300333 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A300332.P13632365540895703732

/-! ## A300332.P14370272264194762249

`lt[1, A300333(A233583(n+1))]`
-/

namespace A300332.P14370272264194762249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300333 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A300332.P14370272264194762249

/-!
# A300334: Primes of a056240-type 2.

The programs for A300334, there is no canonical definition to state claims against.
-/

/-! ## A300334.P17021789156923679712

`A289993(A187829(n+1)+A185274(n))`
-/

namespace A300334.P17021789156923679712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289993 (A187829 (n + 1) + A185274 n).toNat

end

end A300334.P17021789156923679712

/-! ## A300334.P3938892764734939485

`A289993(A077168(n))`
-/

namespace A300334.P3938892764734939485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289993 (A077168 n).toNat

end

end A300334.P3938892764734939485

/-! ## A300334.P13136592865323146597

`A051664(A289993(n+1))`
-/

namespace A300334.P13136592865323146597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051664 (A289993 (n + 1)).toNat

end

end A300334.P13136592865323146597

/-!
# A300335: Number of ordered set partitions of {1,...,n} with weakly increasing block-sums.

The programs for A300335, there is no canonical definition to state claims against.
-/

/-! ## A300335.P9275188567737512050

`A060715(A179865(n+1)+A045499(n))`
-/

namespace A300335.P9275188567737512050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060715 (A179865 (n + 1) + A045499 n).toNat

end

end A300335.P9275188567737512050

/-! ## A300335.P12635130850824410284

`A090930(A148481(n))`
-/

namespace A300335.P12635130850824410284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090930 (A148481 n).toNat

end

end A300335.P12635130850824410284

/-! ## A300335.P8971116580990789286

`A100196(∑[A256124(n)])`
-/

namespace A300335.P8971116580990789286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A300335.P8971116580990789286

/-!
# A300336: Number of n X n 0..1 arrays with every element equal to 0, 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300336, there is no canonical definition to state claims against.
-/

/-! ## A300336.P1452293340404527407

`A300342(∑[4*n]+1)`
-/

namespace A300336.P1452293340404527407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300342 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A300336.P1452293340404527407

/-! ## A300336.P4711532463559320158

`record[A300342(A152271(n²))]`
-/

namespace A300336.P4711532463559320158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300342 (A152271 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300336.P4711532463559320158

/-! ## A300336.P13032839016000459736

`record[A003982(n)*A300342(n+1)]`
-/

namespace A300336.P13032839016000459736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A300342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300336.P13032839016000459736

/-! ## A300336.P1799295474838057270

`record[gcd(A114327(n), A300342(n+1))]`
-/

namespace A300336.P1799295474838057270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A300342 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300336.P1799295474838057270

/-! ## A300336.P16143497201818525218

`record[A203994(n+1)*A300342(n+1)]`
-/

namespace A300336.P16143497201818525218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203994 (n + 1) * A300342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300336.P16143497201818525218

/-!
# A300337: Number of nX3 0..1 arrays with every element equal to 0, 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300337, there is no canonical definition to state claims against.
-/

/-! ## A300337.P17249975255279767186

`A300342(∑[n+2]+4)`
-/

namespace A300337.P17249975255279767186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300342 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A300337.P17249975255279767186

/-!
# A300338: Number of nX4 0..1 arrays with every element equal to 0, 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300338, there is no canonical definition to state claims against.
-/

/-! ## A300338.P16326956111559623821

`A300342(A374004(n+1))`
-/

namespace A300338.P16326956111559623821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300342 (A374004 (n + 1)).toNat

end

end A300338.P16326956111559623821

/-! ## A300338.P15583844877879707850

`A300342(A141214(n+1))`
-/

namespace A300338.P15583844877879707850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300342 (A141214 (n + 1)).toNat

end

end A300338.P15583844877879707850

/-!
# A300339: Number of nX5 0..1 arrays with every element equal to 0, 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300339, there is no canonical definition to state claims against.
-/

/-! ## A300339.P3575463665271400011

`A300342(A374005(n+1))`
-/

namespace A300339.P3575463665271400011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300342 (A374005 (n + 1)).toNat

end

end A300339.P3575463665271400011

/-!
# A300340: Number of nX6 0..1 arrays with every element equal to 0, 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300340, there is no canonical definition to state claims against.
-/

/-! ## A300340.P10356524824679446431

`A300342(C(n+7, 2)-n)`
-/

namespace A300340.P10356524824679446431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300342 (Nat.choose (n + 7) 2 - n)

end

end A300340.P10356524824679446431

/-!
# A300341: Number of nX7 0..1 arrays with every element equal to 0, 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300341, there is no canonical definition to state claims against.
-/

/-! ## A300341.P10966185523832214906

`A300342(A374008(n+1))`
-/

namespace A300341.P10966185523832214906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300342 (A374008 (n + 1)).toNat

end

end A300341.P10966185523832214906

/-!
# A300342: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A300342, there is no canonical definition to state claims against.
-/

/-! ## A300342.P1488733970384017779

`A299721(n+1)+A014707(A022171(n))`
-/

namespace A300342.P1488733970384017779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299721 (n + 1) + A014707 (A022171 n).toNat

end

end A300342.P1488733970384017779

/-! ## A300342.P17155224368753718415

`A299721(n+1)+A025465(A022345(n))`
-/

namespace A300342.P17155224368753718415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299721 (n + 1) + A025465 (A022345 n).toNat

end

end A300342.P17155224368753718415

/-! ## A300342.P7174375438540448146

`A299721(n+1)+A079978(A344493(n))`
-/

namespace A300342.P7174375438540448146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299721 (n + 1) + A079978 (A344493 n).toNat

end

end A300342.P7174375438540448146

/-! ## A300342.P11081975866269178776

`A353495(A156303(n))+A299721(n+1)`
-/

namespace A300342.P11081975866269178776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353495 (A156303 n).toNat + A299721 (n + 1)

end

end A300342.P11081975866269178776

/-! ## A300342.P3052633750181952502

`A299721(n+1)+A025469(A235413(n+1))`
-/

namespace A300342.P3052633750181952502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299721 (n + 1) + A025469 (A235413 (n + 1)).toNat

end

end A300342.P3052633750181952502

/-!
# A300343: Number of n X n 0..1 arrays with every element equal to 1 or 2 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300343, there is no canonical definition to state claims against.
-/

/-! ## A300343.P13844192196493361849

`A300350(∑[4*n]+1)`
-/

namespace A300343.P13844192196493361849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300350 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A300343.P13844192196493361849

/-!
# A300344: Number of n X 2 0..1 arrays with every element equal to 1 or 2 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300344, the canonical program `A300344.P328044221799417559` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A300344 has offset 1).

The definition of A300344 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 256 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A300344.P12511193366544108218

`ogf((1+x+2x^2+2x^3+2x^4)/(1-x-2x^2-3x^3-2x^4-x^5))`
-/

namespace A300344.P12511193366544108218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 2, 2] [1, -1, -2, -3, -2, -1] n

end

end A300344.P12511193366544108218

namespace A300344

/-- `ogf((1+x+2x^2+2x^3+2x^4)/(1-x-2x^2-3x^3-2x^4-x^5))` -/
def P12511193366544108218.Spec : Prop :=
  ∀ n, P12511193366544108218.a n = A300344 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12511193366544108218.correct : P12511193366544108218.Spec := by
  sequence_tactic Tactics.generating_function [A300344] [A300344.P12511193366544108218.a, A300344.P328044221799417559.a] [] {numerator := [1, 1, 2, 2, 2], denominator := [1, -1, -2, -3, -2, -1], expansion := "program", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A300344

/-! ## A300344.P328044221799417559

`a(n-1)+2*a(n-2)+3*a(n-3)+2*a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=15, a(4)=37`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A300344

/-- `a(n-1)+2*a(n-2)+3*a(n-3)+2*a(n-4)+a(n-5)` -/
def P328044221799417559.Spec : Prop :=
  ∀ n, (P328044221799417559.a n : ℤ) = A300344 (n + 1)

theorem P328044221799417559.correct : P328044221799417559.Spec := by
  intro n
  simp only [A300344, Nat.add_sub_cancel]

end A300344

/-! ## A300344.P12269513589737955724

`Δ[Δ[Δ[A013983(2*n)]]]`
-/

namespace A300344.P12269513589737955724
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013983 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A300344.P12269513589737955724

namespace A300344

/-- `Δ[Δ[Δ[A013983(2*n)]]]` -/
def P12269513589737955724.Spec : Prop :=
  ∀ n, P12269513589737955724.a n = A300344 (n + 1)

end A300344

/-! ## A300344.P4728806898477131688

`Δ[Δ[A060961(2*(n+1))-A060961(2*n+1)]]`
-/

namespace A300344.P4728806898477131688
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060961 (2 * (n + 1)) - A060961 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A300344.P4728806898477131688

namespace A300344

/-- `Δ[Δ[A060961(2*(n+1))-A060961(2*n+1)]]` -/
def P4728806898477131688.Spec : Prop :=
  ∀ n, P4728806898477131688.a n = A300344 (n + 1)

end A300344

/-! ## A300344.P395489754552070299

`record[A300350(n+2)]`
-/

namespace A300344.P395489754552070299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300350 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300344.P395489754552070299

namespace A300344

/-- `record[A300350(n+2)]` -/
def P395489754552070299.Spec : Prop :=
  ∀ n, P395489754552070299.a n = A300344 (n + 1)

end A300344

/-!
# A300345: Number of nX3 0..1 arrays with every element equal to 1 or 2 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300345, there is no canonical definition to state claims against.
-/

/-! ## A300345.P7648457267987799674

`A300350(∑[n+2]+4)`
-/

namespace A300345.P7648457267987799674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300350 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A300345.P7648457267987799674

/-! ## A300345.P11713289849988644523

`A385095(A084173(n))`
-/

namespace A300345.P11713289849988644523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385095 (A084173 n).toNat

end

end A300345.P11713289849988644523

/-!
# A300346: Number of nX4 0..1 arrays with every element equal to 1 or 2 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300346, there is no canonical definition to state claims against.
-/

/-! ## A300346.P13768767621471025697

`A300350(∑[n+3]+7)`
-/

namespace A300346.P13768767621471025697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300350 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A300346.P13768767621471025697

/-! ## A300346.P16770051247910147848

`record[A300350(n+5)/A209149(n+1)]`
-/

namespace A300346.P16770051247910147848
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300350 (n + 5) : ℚ) / (A209149 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300346.P16770051247910147848

/-! ## A300346.P17486867019257981427

`record[A300350(A141214(val(n+1, 2)+1))]`
-/

namespace A300346.P17486867019257981427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300350 (A141214 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300346.P17486867019257981427

/-!
# A300347: Number of nX5 0..1 arrays with every element equal to 1 or 2 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300347, there is no canonical definition to state claims against.
-/

/-! ## A300347.P6910238253070844244

`A300350(∑[n+4]+11)`
-/

namespace A300347.P6910238253070844244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300350 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A300347.P6910238253070844244

/-!
# A300348: Number of nX6 0..1 arrays with every element equal to 1 or 2 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300348, there is no canonical definition to state claims against.
-/

/-! ## A300348.P10374403447159949882

`A300350(∑[n+5]+16)`
-/

namespace A300348.P10374403447159949882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300350 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A300348.P10374403447159949882

/-!
# A300349: Number of n X 7 0..1 arrays with every element equal to 1 or 2 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300349, there is no canonical definition to state claims against.
-/

/-! ## A300349.P6561230888536826577

`A300350(A374008(n+1))`
-/

namespace A300349.P6561230888536826577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300350 (A374008 (n + 1)).toNat

end

end A300349.P6561230888536826577

/-!
# A300350: T(n,k)=Number of nXk 0..1 arrays with every element equal to 1 or 2 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300350, there is no canonical definition to state claims against.
-/

/-! ## A300350.P16343092105860057117

`A301361(n+1)-A167688(C(n, ceil(n/2)+2)+1)`
-/

namespace A300350.P16343092105860057117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301361 (n + 1) - A167688 (Nat.choose n (⌈(n : ℚ) / 2⌉ + 2).toNat + 1)

end

end A300350.P16343092105860057117

/-! ## A300350.P12630156123617658636

`A300435(n+1)+A088194(A294950(n))`
-/

namespace A300350.P12630156123617658636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300435 (n + 1) + A088194 (A294950 n).toNat

end

end A300350.P12630156123617658636

/-! ## A300350.P2397970272302083766

`A300639(n+1)+A088194(A294950(n))`
-/

namespace A300350.P2397970272302083766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300639 (n + 1) + A088194 (A294950 n).toNat

end

end A300350.P2397970272302083766

/-! ## A300350.P9340508005024474713

`A300769(n+1)+A088194(A294950(n))`
-/

namespace A300350.P9340508005024474713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300769 (n + 1) + A088194 (A294950 n).toNat

end

end A300350.P9340508005024474713

/-! ## A300350.P13679768318253262293

`A301361(n+1)+A088194(A294950(n))`
-/

namespace A300350.P13679768318253262293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301361 (n + 1) + A088194 (A294950 n).toNat

end

end A300350.P13679768318253262293

/-!
# A300352: Number of strict trees of weight n with distinct leaves.

The programs for A300352, there is no canonical definition to state claims against.
-/

/-! ## A300352.P10110104845070260631

`floor(root(A244851(n+1), 7))`
-/

namespace A300352.P10110104845070260631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A244851 (n + 1) : ℝ) ^ (1 / (7 : ℝ))⌋

end

end A300352.P10110104845070260631

/-! ## A300352.P9822472569675453930

`A178786(∑[∏[A051852(n+1)]])`
-/

namespace A300352.P9822472569675453930
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051852 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178786 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A300352.P9822472569675453930

/-! ## A300352.P12628240883096441703

`A000196(∑[a(n-1)*A051852(n+1)])` with `a(0)=1, a(1)=1`
-/

namespace A300352.P12628240883096441703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) * A051852 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A300352.P12628240883096441703

/-! ## A300352.P16690554029132157078

`A218074(n)+A060369(A095062(n+1))`
-/

namespace A300352.P16690554029132157078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218074 n + A060369 (A095062 (n + 1)).toNat

end

end A300352.P16690554029132157078

/-!
# A300355: Number of enriched p-trees of weight n with odd leaves.

The programs for A300355, there is no canonical definition to state claims against.
-/

/-! ## A300355.P266132004335348515

`∑[A229950(A141523(n))]`
-/

namespace A300355.P266132004335348515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229950 (A141523 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A300355.P266132004335348515

/-! ## A300355.P3659653580892596588

`A277488(A149853(n+1))`
-/

namespace A300355.P3659653580892596588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277488 (A149853 (n + 1)).toNat

end

end A300355.P3659653580892596588

/-! ## A300355.P2500551470278865208

`A106432(∑[A107383(n)²])`
-/

namespace A300355.P2500551470278865208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107383 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A300355.P2500551470278865208

/-! ## A300355.P8570474455639908947

`A293137(A000142(n))-A176866(2*(n+2))`
-/

namespace A300355.P8570474455639908947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293137 (A000142 n).toNat - A176866 (2 * (n + 2))

end

end A300355.P8570474455639908947

/-!
# A300357: a(n) is the smallest number whose number of divisors is the n-th odd square.

The programs for A300357, there is no canonical definition to state claims against.
-/

/-! ## A300357.P16700925027657030225

`A061707(Δ[n²])`
-/

namespace A300357.P16700925027657030225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061707 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A300357.P16700925027657030225

/-! ## A300357.P5208005431284986967

`A061708(1+n)²`
-/

namespace A300357.P5208005431284986967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061708 (1 + n) ^ 2

end

end A300357.P5208005431284986967

/-! ## A300357.P16400690514766598809

`A061708(n+1)^2`
-/

namespace A300357.P16400690514766598809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061708 (n + 1) ^ 2

end

end A300357.P16400690514766598809

/-! ## A300357.P7293873488873814542

`A061708(n+1)*A061708(A000027(n+1))`
-/

namespace A300357.P7293873488873814542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061708 (n + 1) * A061708 (A000027 (n + 1)).toNat

end

end A300357.P7293873488873814542

/-!
# A300359: Primes of a056240-type 3.

The programs for A300359, there is no canonical definition to state claims against.
-/

/-! ## A300359.P3501592170665439962

`A065091(eq[3, A299912(n+1)])`
-/

namespace A300359.P3501592170665439962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299912 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A300359.P3501592170665439962

/-!
# A300361: a(n) = 2^A000325(n).

The programs for A300361, the canonical program `A300361.P5125295162513310737` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A300361 has offset 0).

The definition of A300361 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A300361.P5125295162513310737

`2^(2^n-n)`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A300361

/-- `2^(2^n-n)` -/
def P5125295162513310737.Spec : Prop :=
  ∀ n, P5125295162513310737.a n = (A300361 n : ℚ)

end A300361

/-! ## A300361.P12928023267859846889

`2^A000325(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A300361.P12928023267859846889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000325 n : ℤ)

end

end A300361.P12928023267859846889

namespace A300361

/-- `2^A000325(n)` -/
def P12928023267859846889.Spec : Prop :=
  ∀ n, P12928023267859846889.a n = (A300361 n : ℚ)

end A300361

/-! ## A300361.P422217700514159631

`∏[2*a(n-1)²]` with `a(0)=2, a(1)=1`
-/

namespace A300361.P422217700514159631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  2 * f1 (n - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A300361.P422217700514159631

namespace A300361

/-- `∏[2*a(n-1)²]` -/
def P422217700514159631.Spec : Prop :=
  ∀ n, (P422217700514159631.a n : ℤ) = A300361 n

end A300361

/-! ## A300361.P10596387621280521065

`∏[2*a(n-1)*a(n-1)]` with `a(0)=2, a(1)=1`
-/

namespace A300361.P10596387621280521065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  2 * f1 (n - 1) * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A300361.P10596387621280521065

namespace A300361

/-- `∏[2*a(n-1)*a(n-1)]` -/
def P10596387621280521065.Spec : Prop :=
  ∀ n, (P10596387621280521065.a n : ℤ) = A300361 n

end A300361

/-! ## A300361.P13850721060451948661

`2*A016031(n+1)`
-/

namespace A300361.P13850721060451948661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016031 (n + 1)

end

end A300361.P13850721060451948661

namespace A300361

/-- `2*A016031(n+1)` -/
def P13850721060451948661.Spec : Prop :=
  ∀ n, P13850721060451948661.a n = A300361 n

end A300361

/-!
# A300366: Number of n X n 0..1 arrays with every element equal to 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300366, there is no canonical definition to state claims against.
-/

/-! ## A300366.P11380683621244284378

`A300372(∑[4*n]+1)`
-/

namespace A300366.P11380683621244284378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300372 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A300366.P11380683621244284378

/-!
# A300367: Number of nX3 0..1 arrays with every element equal to 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300367, there is no canonical definition to state claims against.
-/

/-! ## A300367.P5237153384791292971

`A300372(∑[2+n]+4)`
-/

namespace A300367.P5237153384791292971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300372 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A300367.P5237153384791292971

/-!
# A300368: Number of nX4 0..1 arrays with every element equal to 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300368, there is no canonical definition to state claims against.
-/

/-! ## A300368.P13873135480659664847

`A300372(∑[n+3]+7)`
-/

namespace A300368.P13873135480659664847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300372 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A300368.P13873135480659664847

/-!
# A300369: Number of nX5 0..1 arrays with every element equal to 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300369, there is no canonical definition to state claims against.
-/

/-! ## A300369.P7703712435869330771

`A300372(A374005(n+1))`
-/

namespace A300369.P7703712435869330771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300372 (A374005 (n + 1)).toNat

end

end A300369.P7703712435869330771

/-!
# A300370: Number of nX6 0..1 arrays with every element equal to 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300370, there is no canonical definition to state claims against.
-/

/-! ## A300370.P5213825240559829867

`A300372(A374007(n+1))`
-/

namespace A300370.P5213825240559829867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300372 (A374007 (n + 1)).toNat

end

end A300370.P5213825240559829867

/-!
# A300371: Number of nX7 0..1 arrays with every element equal to 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300371, there is no canonical definition to state claims against.
-/

/-! ## A300371.P5552506516391826993

`A300372(A374008(n+1))`
-/

namespace A300371.P5552506516391826993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300372 (A374008 (n + 1)).toNat

end

end A300371.P5552506516391826993

/-!
# A300372: T(n,k)=Number of nXk 0..1 arrays with every element equal to 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300372, there is no canonical definition to state claims against.
-/

/-! ## A300372.P4945207838632116847

`A134023(xor(3, A168292(n)))`
-/

namespace A300372.P4945207838632116847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134023 (Int.xor 3 (A168292 n)).toNat

end

end A300372.P4945207838632116847

/-! ## A300372.P3432749564278530251

`A187283(n+1)%A003506(A007318(n))`
-/

namespace A300372.P3432749564278530251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A187283 (n + 1)) (A003506 (A007318 n).toNat)

end

end A300372.P3432749564278530251

/-! ## A300372.P1965619252921669128

`A032799(gcd(A009963(n), A252157(n+1)))`
-/

namespace A300372.P1965619252921669128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032799 (Int.gcd (A009963 n) (A252157 (n + 1)))

end

end A300372.P1965619252921669128

/-! ## A300372.P537806524954886487

`A194400(2*n+5)%A000120(A174450(n))`
-/

namespace A300372.P537806524954886487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A194400 (2 * n + 5)) (A000120 (A174450 n).toNat)

end

end A300372.P537806524954886487

/-! ## A300372.P3360954843622513464

`A165414(A008300(n)+1)`
-/

namespace A300372.P3360954843622513464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165414 (A008300 n + 1).toNat

end

end A300372.P3360954843622513464

/-!
# A300373: Number of n X n 0..1 arrays with every element equal to 0, 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300373, there is no canonical definition to state claims against.
-/

/-! ## A300373.P18055146854015853247

`A300380(∑[4*n]+1)`
-/

namespace A300373.P18055146854015853247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A300373.P18055146854015853247

/-! ## A300373.P12185802206848102756

`record[A300380(∑[A266981(n)])]`
-/

namespace A300373.P12185802206848102756
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266981 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300373.P12185802206848102756

/-! ## A300373.P15667867674350118497

`record[A300380(A226725(n+1)+1)]`
-/

namespace A300373.P15667867674350118497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (A226725 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300373.P15667867674350118497

/-! ## A300373.P226981458312200308

`record[A003982(n)*A300380(n+1)]`
-/

namespace A300373.P226981458312200308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A300380 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300373.P226981458312200308

/-!
# A300374: Number of nX2 0..1 arrays with every element equal to 0, 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300374, the canonical program `A300374.P9766366193239129148` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A300374 has offset 1).

The definition of A300374 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 291 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A300374.P9766366193239129148

`4*a(n-2)+2*a(n-3)+a(n-5)-3*a(n-6)+a(n-7)` with `a(0)=1, a(1)=3, a(2)=2, a(3)=10, a(4)=13, a(5)=42, a(6)=74`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A300374

/-- `4*a(n-2)+2*a(n-3)+a(n-5)-3*a(n-6)+a(n-7)` -/
def P9766366193239129148.Spec : Prop :=
  ∀ n, P9766366193239129148.a n = A300374 (n + 1)

theorem P9766366193239129148.correct : P9766366193239129148.Spec := by
  intro n
  simp only [A300374, Nat.add_sub_cancel]

end A300374

/-! ## A300374.P9042474453837586506

`A300605(∑[n+1]+2)`
-/

namespace A300374.P9042474453837586506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300605 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A300374.P9042474453837586506

namespace A300374

/-- `A300605(∑[n+1]+2)` -/
def P9042474453837586506.Spec : Prop :=
  ∀ n, P9042474453837586506.a n = A300374 (n + 1)

end A300374

/-! ## A300374.P17656192694796386172

`A300682(∑[n+1]+2)`
-/

namespace A300374.P17656192694796386172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300682 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A300374.P17656192694796386172

namespace A300374

/-- `A300682(∑[n+1]+2)` -/
def P17656192694796386172.Spec : Prop :=
  ∀ n, P17656192694796386172.a n = A300374 (n + 1)

end A300374

/-! ## A300374.P18360773383353047105

`A300380(∑[n+1]+2)`
-/

namespace A300374.P18360773383353047105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A300374.P18360773383353047105

namespace A300374

/-- `A300380(∑[n+1]+2)` -/
def P18360773383353047105.Spec : Prop :=
  ∀ n, P18360773383353047105.a n = A300374 (n + 1)

end A300374

/-! ## A300374.P12805178969945036156

`A301330(∑[n+1]+2)`
-/

namespace A300374.P12805178969945036156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301330 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A300374.P12805178969945036156

namespace A300374

/-- `A301330(∑[n+1]+2)` -/
def P12805178969945036156.Spec : Prop :=
  ∀ n, P12805178969945036156.a n = A300374 (n + 1)

end A300374

/-!
# A300375: Number of nX3 0..1 arrays with every element equal to 0, 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300375, there is no canonical definition to state claims against.
-/

/-! ## A300375.P2160070697185323119

`A300677(1+n)-char[2]`
-/

namespace A300375.P2160070697185323119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300677 (1 + n) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A300375.P2160070697185323119

/-! ## A300375.P7545215705638835868

`xor(A185012(n), A300677(n+1))`
-/

namespace A300375.P7545215705638835868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185012 n) (A300677 (n + 1))

end

end A300375.P7545215705638835868

/-! ## A300375.P11935509151945279620

`xor(A209229(C(n, 2)), A300677(n+1))`
-/

namespace A300375.P11935509151945279620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A209229 (Nat.choose n 2)) (A300677 (n + 1))

end

end A300375.P11935509151945279620

/-! ## A300375.P17848038859238026689

`xor(A209229(n²+12), A300677(n+1))`
-/

namespace A300375.P17848038859238026689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A209229 (n ^ 2 + 12)) (A300677 (n + 1))

end

end A300375.P17848038859238026689

/-! ## A300375.P9576678163466284268

`xor(A055672(A342272(n)), A300677(n+1))`
-/

namespace A300375.P9576678163466284268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A055672 (A342272 n).toNat) (A300677 (n + 1))

end

end A300375.P9576678163466284268

/-!
# A300376: Number of nX4 0..1 arrays with every element equal to 0, 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300376, there is no canonical definition to state claims against.
-/

/-! ## A300376.P1441663494130627331

`A300380(∑[n+3]+7)`
-/

namespace A300376.P1441663494130627331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A300376.P1441663494130627331

/-! ## A300376.P520497315493302742

`record[A300380(A019304(n))]`
-/

namespace A300376.P520497315493302742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (A019304 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300376.P520497315493302742

/-! ## A300376.P2039413812358213205

`record[gcd(A182888(n+2), A300380(n+1))]`
-/

namespace A300376.P2039413812358213205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A182888 (n + 2)) (A300380 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A300376.P2039413812358213205

/-!
# A300377: Number of nX5 0..1 arrays with every element equal to 0, 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300377, there is no canonical definition to state claims against.
-/

/-! ## A300377.P13145042068097428710

`A300380(A167499(n+3))`
-/

namespace A300377.P13145042068097428710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (A167499 (n + 3)).toNat

end

end A300377.P13145042068097428710

/-! ## A300377.P4761038780895202829

`A300380(A374005(n+1))`
-/

namespace A300377.P4761038780895202829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (A374005 (n + 1)).toNat

end

end A300377.P4761038780895202829

/-!
# A300378: Number of nX6 0..1 arrays with every element equal to 0, 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300378, there is no canonical definition to state claims against.
-/

/-! ## A300378.P9624843215935176558

`A300380(A166136(n+4))`
-/

namespace A300378.P9624843215935176558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (A166136 (n + 4)).toNat

end

end A300378.P9624843215935176558

/-! ## A300378.P10927198067924203594

`A300380(A374007(n+1))`
-/

namespace A300378.P10927198067924203594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (A374007 (n + 1)).toNat

end

end A300378.P10927198067924203594

/-!
# A300379: Number of nX7 0..1 arrays with every element equal to 0, 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300379, there is no canonical definition to state claims against.
-/

/-! ## A300379.P12452539256766511718

`A300380(A167487(n+5))`
-/

namespace A300379.P12452539256766511718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (A167487 (n + 5)).toNat

end

end A300379.P12452539256766511718

/-! ## A300379.P12219379699730855750

`A300380(A374008(n+1))`
-/

namespace A300379.P12219379699730855750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300380 (A374008 (n + 1)).toNat

end

end A300379.P12219379699730855750

/-!
# A300380: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 2 or 3 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero.

The programs for A300380, there is no canonical definition to state claims against.
-/

/-! ## A300380.P8370847174264114880

`A300682(n+1)-A014646(A271456(n))`
-/

namespace A300380.P8370847174264114880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300682 (n + 1) - A014646 (A271456 n).toNat

end

end A300380.P8370847174264114880

/-! ## A300380.P2650784344160835605

`A300682(n+1)+A014063(A008300(n))`
-/

namespace A300380.P2650784344160835605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300682 (n + 1) + A014063 (A008300 n).toNat

end

end A300380.P2650784344160835605

/-! ## A300380.P7695629116961575863

`A300682(n+1)-A025469(A296548(n))`
-/

namespace A300380.P7695629116961575863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300682 (n + 1) - A025469 (A296548 n).toNat

end

end A300380.P7695629116961575863

/-! ## A300380.P2789765455581887169

`A300682(n+1)+A014324(A199256(n+1))`
-/

namespace A300380.P2789765455581887169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300682 (n + 1) + A014324 (A199256 (n + 1)).toNat

end

end A300380.P2789765455581887169

/-!
# A300383: In the ranked poset of integer partitions ordered by refinement, a(n) is the size of the lower ideal generated by the partition with Heinz number n.

The programs for A300383, there is no canonical definition to state claims against.
-/

/-! ## A300383.P500298812310737357

`A243055(A331732(2*(n+1)))+A001055(A331732(2*(n+1)))`
-/

namespace A300383.P500298812310737357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243055 (A331732 (2 * (n + 1))).toNat + A001055 (A331732 (2 * (n + 1))).toNat

end

end A300383.P500298812310737357

/-! ## A300383.P13690118816293633574

`A243288(2^A318995(n+1))`
-/

namespace A300383.P13690118816293633574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243288 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A318995 (n + 1) : ℤ))).toNat

end

end A300383.P13690118816293633574

/-! ## A300383.P8687223394367495022

`A299200(n+1)-A052400(A299200(n+1))`
-/

namespace A300383.P8687223394367495022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299200 (n + 1) - A052400 (A299200 (n + 1)).toNat

end

end A300383.P8687223394367495022

/-! ## A300383.P16665299497956491152

`A105560(A181811(n+1))`
-/

namespace A300383.P16665299497956491152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105560 (A181811 (n + 1)).toNat

end

end A300383.P16665299497956491152

/-! ## A300383.P16361229476889888975

`A064989(A276086(A034386(A064989(n+1))))`
-/

namespace A300383.P16361229476889888975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A276086 (A034386 (A064989 (n + 1)).toNat).toNat).toNat

end

end A300383.P16361229476889888975

/-!
# A300384: In the ranked poset of integer partitions ordered by refinement, number of maximal chains from the local minimum to the partition with Heinz number n.

The programs for A300384, there is no canonical definition to state claims against.
-/

/-! ## A300384.P17464013019870002535

`A300385(A241909(n+1))%A306316(n+1)`
-/

namespace A300384.P17464013019870002535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A300385 (A241909 (n + 1)).toNat) (A306316 (n + 1))

end

end A300384.P17464013019870002535

/-! ## A300384.P14219201314850232570

`A300385(A241909(n+1))+A220164(n+1)%((-1)^floor(n/2))`
-/

namespace A300384.P14219201314850232570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300385 (A241909 (n + 1)).toNat + Int.tmod (A220164 (n + 1)) (SequenceMachineLib.roundAway ((-1 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)))

end

end A300384.P14219201314850232570

/-! ## A300384.P18184234816326023921

`A300385(A241909(n+1))^A000188(A273366(n))`
-/

namespace A300384.P18184234816326023921
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300385 (A241909 (n + 1)).toNat : ℚ) ^ (A000188 (A273366 n).toNat : ℤ)

end

end A300384.P18184234816326023921

/-! ## A300384.P11548892721383508530

`A300385(A241909(n+1))%A031338(A306343(n))`
-/

namespace A300384.P11548892721383508530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A300385 (A241909 (n + 1)).toNat) (A031338 (A306343 n).toNat)

end

end A300384.P11548892721383508530

/-! ## A300384.P4103013992756978433

`A300385(A241909(n+1)%A185223(2*n+1))`
-/

namespace A300384.P4103013992756978433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300385 (Int.tmod (A241909 (n + 1)) (A185223 (2 * n + 1))).toNat

end

end A300384.P4103013992756978433

/-!
# A300385: In the ranked poset of integer partitions ordered by refinement, number of maximal chains from the partition with Heinz number n to the local maximum.

The programs for A300385, there is no canonical definition to state claims against.
-/

/-! ## A300385.P8678931657752106100

`A320105(A064614(n+1))%A117991(n+1)`
-/

namespace A300385.P8678931657752106100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320105 (A064614 (n + 1)).toNat) (A117991 (n + 1))

end

end A300385.P8678931657752106100

/-! ## A300385.P8606420032405971955

`A320105(A064614(n+1))-A000007(A117991(n+1)-1)`
-/

namespace A300385.P8606420032405971955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320105 (A064614 (n + 1)).toNat - A000007 (A117991 (n + 1) - 1).toNat

end

end A300385.P8606420032405971955

/-! ## A300385.P8129923684186633270

`A320105(A064614(n+1))%A224214(n)`
-/

namespace A300385.P8129923684186633270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320105 (A064614 (n + 1)).toNat) (A224214 n)

end

end A300385.P8129923684186633270

/-! ## A300385.P2562577112830555740

`A353853(A330665(n+1)%A267180(n+1))`
-/

namespace A300385.P2562577112830555740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353853 (Int.tmod (A330665 (n + 1)) (A267180 (n + 1))).toNat

end

end A300385.P2562577112830555740

/-! ## A300385.P16334817815379061618

`and(A362920(n), A375120(n+1))`
-/

namespace A300385.P16334817815379061618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A362920 n) (A375120 (n + 1))

end

end A300385.P16334817815379061618

/-!
# A300393: Least squarefree number with n prime factors whose average is an integer.

The programs for A300393, there is no canonical definition to state claims against.
-/

/-! ## A300393.P9439762722500335187

`A007947(C(A345051(n+1), A008732(n)))`
-/

namespace A300393.P9439762722500335187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (Nat.choose (A345051 (n + 1)).toNat (A008732 n).toNat)

end

end A300393.P9439762722500335187

/-!
# A300396: Number of ways to write n^2 as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers and z <= w such that 2*x or y is a power of 4 (including 4^0 = 1) and x + 63*y = 2^(2k+1) for some k = 0,1,2,....

The programs for A300396, there is no canonical definition to state claims against.
-/

/-! ## A300396.P14271995901073195573

`and(A198275(n), A300360(n+1))`
-/

namespace A300396.P14271995901073195573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198275 n) (A300360 (n + 1))

end

end A300396.P14271995901073195573

/-! ## A300396.P10689174289596076740

`and(A171389(n), A300360(n+1))`
-/

namespace A300396.P10689174289596076740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171389 n) (A300360 (n + 1))

end

end A300396.P10689174289596076740

/-! ## A300396.P11838563682452945102

`and(A198276(n), A300360(n+1))`
-/

namespace A300396.P11838563682452945102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198276 n) (A300360 (n + 1))

end

end A300396.P11838563682452945102

/-! ## A300396.P7556717251565195306

`and(A291557(n), A300360(n+1))`
-/

namespace A300396.P7556717251565195306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A291557 n) (A300360 (n + 1))

end

end A300396.P7556717251565195306

/-! ## A300396.P10750043552560279675

`and(A171390(n+1), A300360(n+1))`
-/

namespace A300396.P10750043552560279675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171390 (n + 1)) (A300360 (n + 1))

end

end A300396.P10750043552560279675

/-! ## A300396.P7246119978408996417

`and(A118883(n+1), A300360(n+1))`
-/

namespace A300396.P7246119978408996417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A118883 (n + 1)) (A300360 (n + 1))

end

end A300396.P7246119978408996417

/-! ## A300396.P3882211739074202949

`A300360(n+1)%A001792(n)`
-/

namespace A300396.P3882211739074202949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A300360 (n + 1)) (A001792 n)

end

end A300396.P3882211739074202949

/-! ## A300396.P13156877656794773041

`and(A127581(n), A300360(n+1))`
-/

namespace A300396.P13156877656794773041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127581 n) (A300360 (n + 1))

end

end A300396.P13156877656794773041

/-! ## A300396.P5966666353922244909

`and(A127582(n), A300360(n+1))`
-/

namespace A300396.P5966666353922244909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127582 n) (A300360 (n + 1))

end

end A300396.P5966666353922244909

/-! ## A300396.P13915345885498513526

`and(A201914(n), A300360(n+1))`
-/

namespace A300396.P13915345885498513526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A201914 n) (A300360 (n + 1))

end

end A300396.P13915345885498513526

/-! ## A300396.P7819459652894425005

`and(A300360(n+1), A375155(n+1))`
-/

namespace A300396.P7819459652894425005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A300360 (n + 1)) (A375155 (n + 1))

end

end A300396.P7819459652894425005

/-! ## A300396.P17905148359279072909

`and(A087323(n), A300360(n+1))`
-/

namespace A300396.P17905148359279072909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A087323 n) (A300360 (n + 1))

end

end A300396.P17905148359279072909

/-! ## A300396.P8417709881349699244

`and(A099035(n+1), A300360(n+1))`
-/

namespace A300396.P8417709881349699244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A099035 (n + 1)) (A300360 (n + 1))

end

end A300396.P8417709881349699244

/-! ## A300396.P10173229197420893246

`and(A003261(n+1), A300360(n+1))`
-/

namespace A300396.P10173229197420893246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003261 (n + 1)) (A300360 (n + 1))

end

end A300396.P10173229197420893246

/-! ## A300396.P2794741459649221203

`and(A163383(n+1), A300360(n+1))`
-/

namespace A300396.P2794741459649221203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A163383 (n + 1)) (A300360 (n + 1))

end

end A300396.P2794741459649221203

/-! ## A300396.P6898119300799035274

`and(A135972(n+1), A300360(n+1))`
-/

namespace A300396.P6898119300799035274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A135972 (n + 1)) (A300360 (n + 1))

end

end A300396.P6898119300799035274

/-! ## A300396.P16913009797316874951

`and(A278477(n+1), A300360(n+1))`
-/

namespace A300396.P16913009797316874951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A278477 (n + 1)) (A300360 (n + 1))

end

end A300396.P16913009797316874951

/-! ## A300396.P16142579986178700400

`and(A063396(n), A300360(n+1))`
-/

namespace A300396.P16142579986178700400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A063396 n) (A300360 (n + 1))

end

end A300396.P16142579986178700400

/-! ## A300396.P11155015452086138388

`and(A055580(n), A300360(n+1))`
-/

namespace A300396.P11155015452086138388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A055580 n) (A300360 (n + 1))

end

end A300396.P11155015452086138388

/-! ## A300396.P14759494423023666501

`and(A107392(n), A300360(n+1))`
-/

namespace A300396.P14759494423023666501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107392 n) (A300360 (n + 1))

end

end A300396.P14759494423023666501

