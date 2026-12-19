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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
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
# A184300: Number of strings of numbers x(i=1..n) in 0..6 with sum i^3*x(i)^2 equal to n^3*36.

The programs for A184300, there is no canonical definition to state claims against.
-/

/-! ## A184300.P9661115062222497483

`A184303(A052905(n+3))`
-/

namespace A184300.P9661115062222497483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (A052905 (n + 3)).toNat

end

end A184300.P9661115062222497483

/-!
# A184301: Number of strings of numbers x(i=1..n) in 0..7 with sum i^3*x(i)^2 equal to n^3*49.

The programs for A184301, there is no canonical definition to state claims against.
-/

/-! ## A184301.P18322672245683920994

`A184303(C(n+7, 2)+1+n)`
-/

namespace A184301.P18322672245683920994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (Nat.choose (n + 7) 2 + 1 + n)

end

end A184301.P18322672245683920994

/-!
# A184302: Number of strings of numbers x(i=1..n) in 0..8 with sum i^3*x(i)^2 equal to n^3*64.

The programs for A184302, there is no canonical definition to state claims against.
-/

/-! ## A184302.P18203262945255581274

`A184303(eq[5, A219347(n)])`
-/

namespace A184302.P18203262945255581274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A184302.P18203262945255581274

/-! ## A184302.P2205446382368152392

`A367402(A383490(n))`
-/

namespace A184302.P2205446382368152392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367402 (A383490 n).toNat

end

end A184302.P2205446382368152392

/-!
# A184303: T(n,k)=Number of strings of numbers x(i=1..n) in 0..k with sum i^3*x(i)^2 equal to n^3*k^2.

The programs for A184303, there is no canonical definition to state claims against.
-/

/-! ## A184303.P15568187327410195063

`A272901(A314887(n))`
-/

namespace A184303.P15568187327410195063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272901 (A314887 n).toNat

end

end A184303.P15568187327410195063

/-! ## A184303.P4113059799163453446

`A083895(A000837(n))%2+1`
-/

namespace A184303.P4113059799163453446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083895 (A000837 n).toNat) 2 + 1

end

end A184303.P4113059799163453446

/-! ## A184303.P11689422374224945344

`A036043(A036043(A000041(A036043(A000041(n)))))`
-/

namespace A184303.P11689422374224945344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036043 (A036043 (A000041 (A036043 (A000041 n).toNat).toNat).toNat).toNat

end

end A184303.P11689422374224945344

/-! ## A184303.P11763837356544456542

`A303362(A134954(A285573(A329632(A329632(n)))))`
-/

namespace A184303.P11763837356544456542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303362 (A134954 (A285573 (A329632 (A329632 n).toNat).toNat).toNat).toNat

end

end A184303.P11763837356544456542

/-! ## A184303.P17312074667823859725

`A163379(A117433(n+1))`
-/

namespace A184303.P17312074667823859725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163379 (A117433 (n + 1)).toNat

end

end A184303.P17312074667823859725

/-!
# A184304: Number of strings of numbers x(i=1..3) in 0..n with sum i^3*x(i)^2 equal to 27*n^2.

The programs for A184304, there is no canonical definition to state claims against.
-/

/-! ## A184304.P15023004281222653452

`A184303(∑[n+2]+4)`
-/

namespace A184304.P15023004281222653452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A184304.P15023004281222653452

/-!
# A184305: Number of strings of numbers x(i=1..4) in 0..n with sum i^3*x(i)^2 equal to 64*n^2.

The programs for A184305, there is no canonical definition to state claims against.
-/

/-! ## A184305.P1333565414150546302

`A184303(∑[n+3]+7)`
-/

namespace A184305.P1333565414150546302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A184305.P1333565414150546302

/-!
# A184306: Number of strings of numbers x(i=1..5) in 0..n with sum i^3*x(i)^2 equal to 125*n^2.

The programs for A184306, there is no canonical definition to state claims against.
-/

/-! ## A184306.P7230710979065009914

`A184303(∑[n+4]+11)`
-/

namespace A184306.P7230710979065009914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A184306.P7230710979065009914

/-!
# A184307: Number of strings of numbers x(i=1..6) in 0..n with sum i^3*x(i)^2 equal to 216*n^2.

The programs for A184307, there is no canonical definition to state claims against.
-/

/-! ## A184307.P11493068934248726257

`A184303(A166136(n+4))`
-/

namespace A184307.P11493068934248726257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (A166136 (n + 4)).toNat

end

end A184307.P11493068934248726257

/-!
# A184308: Number of strings of numbers x(i=1..7) in 0..n with sum i^3*x(i)^2 equal to 343*n^2.

The programs for A184308, there is no canonical definition to state claims against.
-/

/-! ## A184308.P7924741863582444268

`A184303(A056119(n)+28)`
-/

namespace A184308.P7924741863582444268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (A056119 n + 28).toNat

end

end A184308.P7924741863582444268

/-!
# A184309: Number of strings of numbers x(i=1..8) in 0..n with sum i^3*x(i)^2 equal to 512*n^2.

The programs for A184309, there is no canonical definition to state claims against.
-/

/-! ## A184309.P2792071629920894303

`A184303(C(n+8, 2)+8)`
-/

namespace A184309.P2792071629920894303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184303 (Nat.choose (n + 8) 2 + 8)

end

end A184309.P2792071629920894303

/-!
# A184310: Number of strings of numbers x(i=1..n) in 0..n with sum i^2*x(i)^3 equal to n^5.

The programs for A184310, there is no canonical definition to state claims against.
-/

/-! ## A184310.P15725131189878036136

`A184318(∑[4*n]+1)`
-/

namespace A184310.P15725131189878036136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A184310.P15725131189878036136

/-! ## A184310.P16844627546306547064

`∏{d}[A001844(n), A184318(#)]`
-/

namespace A184310.P16844627546306547064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A184318 d

end

end A184310.P16844627546306547064

/-!
# A184311: Number of strings of numbers x(i=1..n) in 0..2 with sum i^2*x(i)^3 equal to n^2*8.

The programs for A184311, there is no canonical definition to state claims against.
-/

/-! ## A184311.P7299717030928854214

`A184318(∑[2+n])`
-/

namespace A184311.P7299717030928854214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A184311.P7299717030928854214

/-!
# A184312: Number of strings of numbers x(i=1..n) in 0..3 with sum i^2*x(i)^3 equal to n^2*27.

The programs for A184312, there is no canonical definition to state claims against.
-/

/-! ## A184312.P2766592185453976370

`A184318(∑[3+n]+1)`
-/

namespace A184312.P2766592185453976370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A184312.P2766592185453976370

/-!
# A184313: Number of strings of numbers x(i=1..n) in 0..4 with Sum_{i=1..n} i^2*x(i)^3 = n^2*64.

The programs for A184313, there is no canonical definition to state claims against.
-/

/-! ## A184313.P10531394242203976738

`A184318(∑[3+n])`
-/

namespace A184313.P10531394242203976738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A184313.P10531394242203976738

/-!
# A184314: Number of strings of numbers x(i=1..n) in 0..5 with sum i^2*x(i)^3 equal to n^2*125.

The programs for A184314, there is no canonical definition to state claims against.
-/

/-! ## A184314.P1473106886433241853

`A184318(∑[n+5]+6)`
-/

namespace A184314.P1473106886433241853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A184314.P1473106886433241853

/-!
# A184315: Number of strings of numbers x(i=1..n) in 0..6 with sum i^2*x(i)^3 equal to n^2*216.

The programs for A184315, there is no canonical definition to state claims against.
-/

/-! ## A184315.P15917357378171618243

`A184318(A052905(n+3))`
-/

namespace A184315.P15917357378171618243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (A052905 (n + 3)).toNat

end

end A184315.P15917357378171618243

/-!
# A184316: Number of strings of numbers x(i=1..n) in 0..7 with sum i^2*x(i)^3 equal to n^2*343.

The programs for A184316, there is no canonical definition to state claims against.
-/

/-! ## A184316.P2067342366914859

`A184318(C(n+7, 2)+1+n)`
-/

namespace A184316.P2067342366914859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (Nat.choose (n + 7) 2 + 1 + n)

end

end A184316.P2067342366914859

/-!
# A184317: Number of strings of numbers x(i=1..n) in 0..8 with sum i^2*x(i)^3 equal to n^2*512.

The programs for A184317, there is no canonical definition to state claims against.
-/

/-! ## A184317.P16820177908663942958

`A184318(eq[5, A219347(n)])`
-/

namespace A184317.P16820177908663942958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A184317.P16820177908663942958

/-! ## A184317.P17848139915051894805

`A123359(A165528(n))`
-/

namespace A184317.P17848139915051894805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123359 (A165528 n).toNat

end

end A184317.P17848139915051894805

/-! ## A184317.P9547229877998391408

`A325554(A077055(n))`
-/

namespace A184317.P9547229877998391408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325554 (A077055 n).toNat

end

end A184317.P9547229877998391408

/-!
# A184318: T(n,k) = number of strings of numbers x(i=1..n) in 0..k with sum i^2*x(i)^3 equal to n^2*k^3.

The programs for A184318, there is no canonical definition to state claims against.
-/

/-! ## A184318.P11551607373901112985

`gcd(2, A238888(A128325(n)))`
-/

namespace A184318.P11551607373901112985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A238888 (A128325 n).toNat)

end

end A184318.P11551607373901112985

/-! ## A184318.P14431229565396672100

`gcd(A065110(n+1), A374209(n+1))`
-/

namespace A184318.P14431229565396672100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A065110 (n + 1)) (A374209 (n + 1))

end

end A184318.P14431229565396672100

/-! ## A184318.P15438144009003525853

`A317245(A159936(n+1)%A065110(n+1))`
-/

namespace A184318.P15438144009003525853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317245 (Int.tmod (A159936 (n + 1)) (A065110 (n + 1))).toNat

end

end A184318.P15438144009003525853

/-! ## A184318.P5358507435163204242

`A001221(A113775(1+T(n-1,k)+col(n)))` with `a(0)=1`
-/

namespace A184318.P5358507435163204242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001221 (A113775 (1 + (SequenceMachineLib.triUp a n + (SequenceMachineLib.triCol n : ℤ))).toNat).toNat

end

end A184318.P5358507435163204242

/-! ## A184318.P11031681035490803788

`A119002(A126736(1+T(n-1,k)+col(n)))` with `a(0)=1`
-/

namespace A184318.P11031681035490803788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A119002 (A126736 (1 + (SequenceMachineLib.triUp a n + (SequenceMachineLib.triCol n : ℤ))).toNat).toNat

end

end A184318.P11031681035490803788

/-!
# A184319: Number of strings of numbers x(i=1..4) in 0..n with sum i^2*x(i)^3 equal to 16*n^3.

The programs for A184319, there is no canonical definition to state claims against.
-/

/-! ## A184319.P4502871341854849888

`A124778(A224212(n))+n%2`
-/

namespace A184319.P4502871341854849888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A224212 n).toNat + ((n % 2 : ℕ) : ℤ)

end

end A184319.P4502871341854849888

/-! ## A184319.P12254327939682765715

`A124778(A224212(n))+A000035(n)`
-/

namespace A184319.P12254327939682765715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A224212 n).toNat + A000035 n

end

end A184319.P12254327939682765715

/-! ## A184319.P11990162384689681597

`A135481(n²)+A124778(A224212(n))`
-/

namespace A184319.P11990162384689681597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135481 (n ^ 2) + A124778 (A224212 n).toNat

end

end A184319.P11990162384689681597

/-! ## A184319.P12531000734497403267

`A124778(A224212(n))+log2(A000034(n))`
-/

namespace A184319.P12531000734497403267
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A124778 (A224212 n).toNat : ℝ) + Real.logb 2 (A000034 n : ℝ)

end

end A184319.P12531000734497403267

/-! ## A184319.P16676657956112032787

`A124778(A224212(n))+∑[A062157(n)]`
-/

namespace A184319.P16676657956112032787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A224212 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A184319.P16676657956112032787

/-!
# A184320: Number of strings of numbers x(i=1..5) in 0..n with sum i^2*x(i)^3 equal to 25*n^3.

The programs for A184320, there is no canonical definition to state claims against.
-/

/-! ## A184320.P9144516616153851608

`A184318(A167499(n+3))`
-/

namespace A184320.P9144516616153851608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (A167499 (n + 3)).toNat

end

end A184320.P9144516616153851608

/-!
# A184321: Number of strings of numbers x(i=1..6) in 0..n with sum i^2*x(i)^3 equal to 36*n^3.

The programs for A184321, there is no canonical definition to state claims against.
-/

/-! ## A184321.P1049634296605723115

`A184318(A166136(n+4))`
-/

namespace A184321.P1049634296605723115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (A166136 (n + 4)).toNat

end

end A184321.P1049634296605723115

/-!
# A184322: Number of strings of numbers x(i=1..7) in 0..n with sum i^2*x(i)^3 equal to 49*n^3.

The programs for A184322, there is no canonical definition to state claims against.
-/

/-! ## A184322.P11917499507282946368

`A184318(A167487(n+5))`
-/

namespace A184322.P11917499507282946368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (A167487 (n + 5)).toNat

end

end A184322.P11917499507282946368

/-!
# A184323: Number of strings of numbers x(i=1..8) in 0..n with sum i^2*x(i)^3 equal to 64*n^3.

The programs for A184323, there is no canonical definition to state claims against.
-/

/-! ## A184323.P1337348609571802456

`A184318(A167499(n+6)+3)`
-/

namespace A184323.P1337348609571802456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184318 (A167499 (n + 6) + 3).toNat

end

end A184323.P1337348609571802456

/-!
# A184324: The number of disconnected k-regular simple graphs on 2k+4 vertices.

The programs for A184324, there is no canonical definition to state claims against.
-/

/-! ## A184324.P4622454017653453176

`A008483(n+3)+char[2*(n+1)]`
-/

namespace A184324.P4622454017653453176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (n + 3) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A184324.P4622454017653453176

/-! ## A184324.P12093425132248777320

`A026796(n+6)+char[2*(n+1)]`
-/

namespace A184324.P12093425132248777320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026796 (n + 6) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A184324.P12093425132248777320

/-! ## A184324.P14943079355055043260

`A165652(3+n)+A040001(n)`
-/

namespace A184324.P14943079355055043260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165652 (3 + n) + A040001 n

end

end A184324.P14943079355055043260

/-! ## A184324.P14675362601915641474

`Δ[A065033(n)+A027336(n+2)]`
-/

namespace A184324.P14675362601915641474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n + A027336 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A184324.P14675362601915641474

/-! ## A184324.P2456408687367219618

`A117995(n+3)-A083751(n+1)`
-/

namespace A184324.P2456408687367219618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117995 (n + 3) - A083751 (n + 1)

end

end A184324.P2456408687367219618

/-! ## A184324.P4306867158262253864

`A117995(n+3)-Δ[A000094(n+1)]`
-/

namespace A184324.P4306867158262253864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117995 (n + 3) - (f1 (n + 1) - f1 n)

end

end A184324.P4306867158262253864

/-!
# A184325: The number of disconnected 2k-regular simple graphs on 4k+5 vertices.

The programs for A184325, there is no canonical definition to state claims against.
-/

/-! ## A184325.P5118400770712402771

`A141494(n+1)+A110505(n)`
-/

namespace A184325.P5118400770712402771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141494 (n + 1) + A110505 n

end

end A184325.P5118400770712402771

/-! ## A184325.P7433776797624289518

`record[A131932(n+1)]-A128726(n)`
-/

namespace A184325.P7433776797624289518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131932 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A128726 n

end

end A184325.P7433776797624289518

/-!
# A184326: The number of disconnected k-regular simple graphs on 2k+6 vertices.

The programs for A184326, there is no canonical definition to state claims against.
-/

/-! ## A184326.P802366499061429765

`A068933(eq[12, A249484(n)])`
-/

namespace A184326.P802366499061429765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249484 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068933 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A184326.P802366499061429765

/-!
# A184327: a(1)=1, a(2)=17; thereafter a(n) = 6*a(n-1)-a(n-2)+c, where c=-4 if n is odd, c=12 if n is even.

The programs for A184327, the canonical program `A184327.P9380350550145083517` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184327 has offset 1).

The definition of A184327 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A184327.P13397704072216648275

`ogf((1+11x-5x^2+x^3)/(1-6x+6x^3-x^4))`
-/

namespace A184327.P13397704072216648275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 11, -5, 1] [1, -6, 0, 6, -1] n

end

end A184327.P13397704072216648275

namespace A184327

/-- `ogf((1+11x-5x^2+x^3)/(1-6x+6x^3-x^4))` -/
def P13397704072216648275.Spec : Prop :=
  ∀ n, P13397704072216648275.a n = A184327 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13397704072216648275.correct : P13397704072216648275.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A184327, Nat.add_sub_cancel, A184327.P13397704072216648275.a, A184327.P9380350550145083517.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A184327

/-! ## A184327.P9380350550145083517

`6*a(n-1)-6*a(n-3)+a(n-4)` with `a(0)=1, a(1)=17, a(2)=97, a(3)=577`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A184327

/-- `6*a(n-1)-6*a(n-3)+a(n-4)` -/
def P9380350550145083517.Spec : Prop :=
  ∀ n, P9380350550145083517.a n = A184327 (n + 1)

theorem P9380350550145083517.correct : P9380350550145083517.Spec := by
  intro n
  simp only [A184327, Nat.add_sub_cancel]

end A184327

/-! ## A184327.P11623363033920598344

`2*A090390(n+1)-1`
-/

namespace A184327.P11623363033920598344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090390 (n + 1) - 1

end

end A184327.P11623363033920598344

namespace A184327

/-- `2*A090390(n+1)-1` -/
def P11623363033920598344.Spec : Prop :=
  ∀ n, P11623363033920598344.a n = A184327 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11623363033920598344.correct : P11623363033920598344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184327] [A184327.P11623363033920598344.a, A184327.P9380350550145083517.a] [A090390, A090390.P4279728042905661139.a]

end A184327

/-! ## A184327.P9118618572192927788

`2*record[a(n-4)+2*a(n-2)]²-1` with `a(0)=1, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A184327.P9118618572192927788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 1] fun n f1 =>
  f1 (n - 4) + 2 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2 : ℤ) - 1

end

end A184327.P9118618572192927788

namespace A184327

/-- `2*record[a(n-4)+2*a(n-2)]²-1` -/
def P9118618572192927788.Spec : Prop :=
  ∀ n, P9118618572192927788.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P3143702759325787365

`2*A078057(n)²-1`
-/

namespace A184327.P3143702759325787365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078057 n ^ 2 - 1

end

end A184327.P3143702759325787365

namespace A184327

/-- `2*A078057(n)²-1` -/
def P3143702759325787365.Spec : Prop :=
  ∀ n, P3143702759325787365.a n = A184327 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3143702759325787365.correct : P3143702759325787365.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184327] [A184327.P3143702759325787365.a, A184327.P9380350550145083517.a] [A078057, A078057.P11711622473166393026.a]

end A184327

/-! ## A184327.P1790688388371553753

`and(-3, A001541(n+1))`
-/

namespace A184327.P1790688388371553753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (A001541 (n + 1))

end

end A184327.P1790688388371553753

namespace A184327

/-- `and(-3, A001541(n+1))` -/
def P1790688388371553753.Spec : Prop :=
  ∀ n, P1790688388371553753.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P10262302941879973031

`2*A111587(2*n)-1`
-/

namespace A184327.P10262302941879973031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111587 (2 * n) - 1

end

end A184327.P10262302941879973031

namespace A184327

/-- `2*A111587(2*n)-1` -/
def P10262302941879973031.Spec : Prop :=
  ∀ n, P10262302941879973031.a n = A184327 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10262302941879973031.correct : P10262302941879973031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184327] [A184327.P10262302941879973031.a, A184327.P9380350550145083517.a] [A111587, A111587.P17897863016275322130.a]

end A184327

/-! ## A184327.P10310458487555446605

`2*A001333(n+1)²-1`
-/

namespace A184327.P10310458487555446605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001333 (n + 1) ^ 2 - 1

end

end A184327.P10310458487555446605

namespace A184327

/-- `2*A001333(n+1)²-1` -/
def P10310458487555446605.Spec : Prop :=
  ∀ n, P10310458487555446605.a n = A184327 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10310458487555446605.correct : P10310458487555446605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184327] [A184327.P10310458487555446605.a, A184327.P9380350550145083517.a] [A001333, A001333.P7655660048620087713.a]

end A184327

/-! ## A184327.P4232706055302415237

`and(-3, A001333(2*(n+1)))`
-/

namespace A184327.P4232706055302415237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (A001333 (2 * (n + 1)))

end

end A184327.P4232706055302415237

namespace A184327

/-- `and(-3, A001333(2*(n+1)))` -/
def P4232706055302415237.Spec : Prop :=
  ∀ n, P4232706055302415237.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P10549272209561580504

`or(2, A113224(2*n+1))-1`
-/

namespace A184327.P10549272209561580504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A113224 (2 * n + 1)) - 1

end

end A184327.P10549272209561580504

namespace A184327

/-- `or(2, A113224(2*n+1))-1` -/
def P10549272209561580504.Spec : Prop :=
  ∀ n, P10549272209561580504.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P6320313629898366371

`or(2, A078057(2*n+1))-2`
-/

namespace A184327.P6320313629898366371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A078057 (2 * n + 1)) - 2

end

end A184327.P6320313629898366371

namespace A184327

/-- `or(2, A078057(2*n+1))-2` -/
def P6320313629898366371.Spec : Prop :=
  ∀ n, P6320313629898366371.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P11084256623656104559

`2*(∑[A052542(n)]²-1)+1`
-/

namespace A184327.P11084256623656104559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - 1) + 1

end

end A184327.P11084256623656104559

namespace A184327

/-- `2*(∑[A052542(n)]²-1)+1` -/
def P11084256623656104559.Spec : Prop :=
  ∀ n, P11084256623656104559.a n = A184327 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11084256623656104559.correct : P11084256623656104559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184327] [A184327.P11084256623656104559.f1, A184327.P11084256623656104559.a, A184327.P9380350550145083517.a] [A052542, A052542.P15719751164566101536.a]

end A184327

/-! ## A184327.P6384629678252296929

`A182190(n)+Δ[A108475(n)]`
-/

namespace A184327.P6384629678252296929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108475 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182190 n + (f1 (n + 1) - f1 n)

end

end A184327.P6384629678252296929

namespace A184327

/-- `A182190(n)+Δ[A108475(n)]` -/
def P6384629678252296929.Spec : Prop :=
  ∀ n, P6384629678252296929.a n = A184327 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6384629678252296929.correct : P6384629678252296929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184327] [A184327.P6384629678252296929.f1, A184327.P6384629678252296929.a, A184327.P9380350550145083517.a] [A108475, A108475.P14109542448400193643.a, A182190, A182190.P11013254931516319799.a]

end A184327

/-! ## A184327.P2286329914629546433

`or(2, A143607(A016825(n)))-2`
-/

namespace A184327.P2286329914629546433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A143607 (A016825 n).toNat) - 2

end

end A184327.P2286329914629546433

namespace A184327

/-- `or(2, A143607(A016825(n)))-2` -/
def P2286329914629546433.Spec : Prop :=
  ∀ n, P2286329914629546433.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P9184679395402901767

`or(2, A331115(A016789(n)))-2`
-/

namespace A184327.P9184679395402901767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A331115 (A016789 n).toNat) - 2

end

end A184327.P9184679395402901767

namespace A184327

/-- `or(2, A331115(A016789(n)))-2` -/
def P9184679395402901767.Spec : Prop :=
  ∀ n, P9184679395402901767.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P16775620485865271083

`A099938(n+2)-Δ[A014601(n)]`
-/

namespace A184327.P16775620485865271083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099938 (n + 2) - (f1 (n + 1) - f1 n)

end

end A184327.P16775620485865271083

namespace A184327

/-- `A099938(n+2)-Δ[A014601(n)]` -/
def P16775620485865271083.Spec : Prop :=
  ∀ n, P16775620485865271083.a n = A184327 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16775620485865271083.correct : P16775620485865271083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184327] [A184327.P16775620485865271083.f1, A184327.P16775620485865271083.a, A184327.P9380350550145083517.a] [A014601, A014601.P15167012504094999713.a, A099938, A099938.P1452447152184168499.a]

end A184327

/-! ## A184327.P14932086517810202229

`A001541(n+1)+A010684(n)-3`
-/

namespace A184327.P14932086517810202229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 (n + 1) + (A010684 n - 3)

end

end A184327.P14932086517810202229

namespace A184327

/-- `A001541(n+1)+A010684(n)-3` -/
def P14932086517810202229.Spec : Prop :=
  ∀ n, P14932086517810202229.a n = A184327 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14932086517810202229.correct : P14932086517810202229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184327] [A184327.P14932086517810202229.a, A184327.P9380350550145083517.a] [A001541, A001541.P3730671586373433410.a, A010684, A010684.P11440423886746696901.a]

end A184327

/-! ## A184327.P2216149322441119686

`A001541(n+1)-Δ[Δ[A007590(n)]]`
-/

namespace A184327.P2216149322441119686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007590 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 (n + 1) - (f1 (n + 1) - f1 n)

end

end A184327.P2216149322441119686

namespace A184327

/-- `A001541(n+1)-Δ[Δ[A007590(n)]]` -/
def P2216149322441119686.Spec : Prop :=
  ∀ n, P2216149322441119686.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P14509142666121340929

`∑[A080039(2*n+1)]-A033999(n)`
-/

namespace A184327.P14509142666121340929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080039 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A033999 n

end

end A184327.P14509142666121340929

namespace A184327

/-- `∑[A080039(2*n+1)]-A033999(n)` -/
def P14509142666121340929.Spec : Prop :=
  ∀ n, P14509142666121340929.a n = A184327 (n + 1)

end A184327

/-! ## A184327.P13366072516184783174

`A100828(2*n+1)-Δ[A014601(n)]`
-/

namespace A184327.P13366072516184783174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100828 (2 * n + 1) - (f1 (n + 1) - f1 n)

end

end A184327.P13366072516184783174

namespace A184327

/-- `A100828(2*n+1)-Δ[A014601(n)]` -/
def P13366072516184783174.Spec : Prop :=
  ∀ n, P13366072516184783174.a n = A184327 (n + 1)

end A184327

/-!
# A184328: Primes whose digital product is a positive square.

The programs for A184328, the canonical program `A184328.P14837785187931186694` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184328 has offset 1).

The definition of A184328 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 985 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A184328.P14837785187931186694

`p?[A050626(n+1)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A184328

/-- `p?[A050626(n+1)]` -/
def P14837785187931186694.Spec : Prop :=
  ∀ n, P14837785187931186694.a n = A184328 (n + 1)

theorem P14837785187931186694.correct : P14837785187931186694.Spec := by
  intro n
  simp only [A184328, Nat.add_sub_cancel]

end A184328

/-! ## A184328.P9682884657687330992

`∩[A038618(n+1), A050626(n+1)]`
-/

namespace A184328.P9682884657687330992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P9682884657687330992

namespace A184328

/-- `∩[A038618(n+1), A050626(n+1)]` -/
def P9682884657687330992.Spec : Prop :=
  ∀ n, (P9682884657687330992.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P14407985386908236790

`p?[A050626(A028310(n))]%A017357(n)`
-/

namespace A184328.P14407985386908236790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A017357 n)

end

end A184328.P14407985386908236790

namespace A184328

/-- `p?[A050626(A028310(n))]%A017357(n)` -/
def P14407985386908236790.Spec : Prop :=
  ∀ n, P14407985386908236790.a n = A184328 (n + 1)

end A184328

/-! ## A184328.P6999667754581937056

`filter[A050626(n+1), A010051(#)]`
-/

namespace A184328.P6999667754581937056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A184328.P6999667754581937056

namespace A184328

/-- `filter[A050626(n+1), A010051(#)]` -/
def P6999667754581937056.Spec : Prop :=
  ∀ n, P6999667754581937056.a n = A184328 (n + 1)

end A184328

/-! ## A184328.P15752048533033939414

`∩[A000040(n+1), A050626(n+1)]`
-/

namespace A184328.P15752048533033939414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P15752048533033939414

namespace A184328

/-- `∩[A000040(n+1), A050626(n+1)]` -/
def P15752048533033939414.Spec : Prop :=
  ∀ n, (P15752048533033939414.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P9890884975468692318

`∩[A004139(n+1), A050626(n+1)]`
-/

namespace A184328.P9890884975468692318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P9890884975468692318

namespace A184328

/-- `∩[A004139(n+1), A050626(n+1)]` -/
def P9890884975468692318.Spec : Prop :=
  ∀ n, (P9890884975468692318.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P14498122848756227089

`∩[A045319(n+1), A050626(n+1)]`
-/

namespace A184328.P14498122848756227089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P14498122848756227089

namespace A184328

/-- `∩[A045319(n+1), A050626(n+1)]` -/
def P14498122848756227089.Spec : Prop :=
  ∀ n, (P14498122848756227089.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P13153487720405313248

`∩[A045344(n+1), A050626(n+1)]`
-/

namespace A184328.P13153487720405313248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P13153487720405313248

namespace A184328

/-- `∩[A045344(n+1), A050626(n+1)]` -/
def P13153487720405313248.Spec : Prop :=
  ∀ n, (P13153487720405313248.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P3787826787675715372

`∩[A050626(n+1), A065091(n+1)]`
-/

namespace A184328.P3787826787675715372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P3787826787675715372

namespace A184328

/-- `∩[A050626(n+1), A065091(n+1)]` -/
def P3787826787675715372.Spec : Prop :=
  ∀ n, (P3787826787675715372.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P11000674635918225767

`∩[A050626(n+1), A065396(n+1)]`
-/

namespace A184328.P11000674635918225767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P11000674635918225767

namespace A184328

/-- `∩[A050626(n+1), A065396(n+1)]` -/
def P11000674635918225767.Spec : Prop :=
  ∀ n, (P11000674635918225767.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P3663121158354431678

`∩[A050626(n+1), A070303(n+1)]`
-/

namespace A184328.P3663121158354431678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070303 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P3663121158354431678

namespace A184328

/-- `∩[A050626(n+1), A070303(n+1)]` -/
def P3663121158354431678.Spec : Prop :=
  ∀ n, (P3663121158354431678.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P11883939125265506843

`∩[A050626(n+1), A116974(n+1)]`
-/

namespace A184328.P11883939125265506843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P11883939125265506843

namespace A184328

/-- `∩[A050626(n+1), A116974(n+1)]` -/
def P11883939125265506843.Spec : Prop :=
  ∀ n, (P11883939125265506843.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P8003161905522300817

`∩[A050626(n+1), A138837(n+1)]`
-/

namespace A184328.P8003161905522300817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138837 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P8003161905522300817

namespace A184328

/-- `∩[A050626(n+1), A138837(n+1)]` -/
def P8003161905522300817.Spec : Prop :=
  ∀ n, (P8003161905522300817.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P8881372207663569110

`∩[A050626(n+1), A157996(n+1)]`
-/

namespace A184328.P8881372207663569110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P8881372207663569110

namespace A184328

/-- `∩[A050626(n+1), A157996(n+1)]` -/
def P8881372207663569110.Spec : Prop :=
  ∀ n, (P8881372207663569110.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P4240973371247498183

`∩[A050626(n+1), A182140(n+1)]`
-/

namespace A184328.P4240973371247498183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P4240973371247498183

namespace A184328

/-- `∩[A050626(n+1), A182140(n+1)]` -/
def P4240973371247498183.Spec : Prop :=
  ∀ n, (P4240973371247498183.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P4554241103201206394

`∩[A050626(n+1), A182986(n+1)]`
-/

namespace A184328.P4554241103201206394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P4554241103201206394

namespace A184328

/-- `∩[A050626(n+1), A182986(n+1)]` -/
def P4554241103201206394.Spec : Prop :=
  ∀ n, (P4554241103201206394.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P17151115192595787136

`∩[A050626(n+1), A215927(n+1)]`
-/

namespace A184328.P17151115192595787136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P17151115192595787136

namespace A184328

/-- `∩[A050626(n+1), A215927(n+1)]` -/
def P17151115192595787136.Spec : Prop :=
  ∀ n, (P17151115192595787136.a n : ℤ) = A184328 (n + 1)

end A184328

/-! ## A184328.P715081663236083595

`∩[A038618(n+1), A062371(n+1)]`
-/

namespace A184328.P715081663236083595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062371 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A184328.P715081663236083595

namespace A184328

/-- `∩[A038618(n+1), A062371(n+1)]` -/
def P715081663236083595.Spec : Prop :=
  ∀ n, (P715081663236083595.a n : ℤ) = A184328 (n + 1)

end A184328

/-!
# A184329: Number of distinct n X 2 toroidal 0..6 arrays.

The programs for A184329, there is no canonical definition to state claims against.
-/

/-! ## A184329.P2041433348158609056

`A184331(∑[n+1]+2)`
-/

namespace A184329.P2041433348158609056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184331 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A184329.P2041433348158609056

/-! ## A184329.P16053542146985689398

`record[A010054(n)*A184331(n+2)]`
-/

namespace A184329.P16053542146985689398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A184331 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184329.P16053542146985689398

/-! ## A184329.P3942688451562481224

`record[root(A184331(n+3), A193722(n+1))]`
-/

namespace A184329.P3942688451562481224
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A184331 (n + 3) : ℝ) ^ (1 / (A193722 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184329.P3942688451562481224

/-!
# A184330: Number of distinct n X 3 toroidal 0..6 arrays.

The programs for A184330, there is no canonical definition to state claims against.
-/

/-! ## A184330.P10310347387036829664

`A184331(A167614(n+1))`
-/

namespace A184330.P10310347387036829664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184331 (A167614 (n + 1)).toNat

end

end A184330.P10310347387036829664

/-! ## A184330.P9099757375777161025

`A184331(∑[n+3]+1)`
-/

namespace A184330.P9099757375777161025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184331 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A184330.P9099757375777161025

/-!
# A184332: Ranks of (odd i)+j/r, when all i+j/r are ranked; r=golden ratio (1+sqrt(5))/2, i>=0, j>=0. Complement of A184333.

The programs for A184332, there is no canonical definition to state claims against.
-/

/-! ## A184332.P5027294986882241429

`lt[0, A215345(n+1)%2]+1`
-/

namespace A184332.P5027294986882241429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A215345 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A184332.P5027294986882241429

/-! ## A184332.P13467087782524816124

`eq[1, gcd(2, A025657(n+1))]+1`
-/

namespace A184332.P13467087782524816124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A025657 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A184332.P13467087782524816124

/-! ## A184332.P8920322531919919939

`lt[0, A215345(A028310(n))%2]`
-/

namespace A184332.P8920322531919919939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A215345 (A028310 n).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A184332.P8920322531919919939

/-! ## A184332.P18392425597059861581

`eq[1, A033999(A084532(n+1))]+1`
-/

namespace A184332.P18392425597059861581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A084532 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184332.P18392425597059861581

/-! ## A184332.P4055636492193828267

`eq[1, A040869(A215345(n+1))]+1`
-/

namespace A184332.P4055636492193828267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040869 (A215345 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184332.P4055636492193828267

/-! ## A184332.P8467152129667326580

`eq[1, and(1, A215345(A233583(n+1)))]`
-/

namespace A184332.P8467152129667326580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A215345 (A233583 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A184332.P8467152129667326580

/-! ## A184332.P15264817465828925621

`∪[A183989(n+1), A183991(n+1)]`
-/

namespace A184332.P15264817465828925621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A184332.P15264817465828925621

/-! ## A184332.P15177803427584157455

`eq[1, A327515(A215345(n+1)+1)]+1`
-/

namespace A184332.P15177803427584157455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327515 (A215345 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184332.P15177803427584157455

/-!
# A184333: Ranks of (even i)+j/r, when all i+j/r are ranked; r=golden ratio (1+sqrt(5))/2, i>=0, j>=0. Complement of A184332.

The programs for A184333, there is no canonical definition to state claims against.
-/

/-! ## A184333.P7111043275313653974

`comp[A184332(1+n)-1]+1`
-/

namespace A184333.P7111043275313653974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184332 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A184333.P7111043275313653974

/-! ## A184333.P4535100810259515451

`eq[0, A215345(n+1)%2]+1`
-/

namespace A184333.P4535100810259515451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A215345 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184333.P4535100810259515451

/-! ## A184333.P1810439387371648982

`lt[1, gcd(2, A025657(1+n))]+1`
-/

namespace A184333.P1810439387371648982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A025657 (1 + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A184333.P1810439387371648982

/-! ## A184333.P13524007712876016442

`record[(n+1)^(A084532(n+1)%2)]`
-/

namespace A184333.P13524007712876016442
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (Int.tmod (A084532 (n + 1)) 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184333.P13524007712876016442

/-! ## A184333.P4149588380209605956

`record[A033999(A025657(n+1))+n]`
-/

namespace A184333.P4149588380209605956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A025657 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184333.P4149588380209605956

/-! ## A184333.P14948296507333719045

`record[A015343(A215345(n+1))+n]`
-/

namespace A184333.P14948296507333719045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015343 (A215345 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184333.P14948296507333719045

/-! ## A184333.P8282133849474679136

`record[n-A016327(A084532(n+1))]`
-/

namespace A184333.P8282133849474679136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A016327 (A084532 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184333.P8282133849474679136

/-! ## A184333.P2102188672995593013

`∪[A183990(n+1), A183992(n+1)]`
-/

namespace A184333.P2102188672995593013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183992 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A184333.P2102188672995593013

/-! ## A184333.P15197491299054799636

`eq[0, A327515(A215345(n+1)+1)]+1`
-/

namespace A184333.P15197491299054799636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327515 (A215345 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184333.P15197491299054799636

/-! ## A184333.P17034762442790697824

`record[A001478(n+1)*A016327(A084532(n+1))]`
-/

namespace A184333.P17034762442790697824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) * A016327 (A084532 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184333.P17034762442790697824

/-!
# A184334: Period 6 sequence [0, 2, 2, 0, -2, -2, ...] except a(0) = 1.

The programs for A184334, the canonical program `A184334.P1266956492677702501` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184334 has offset 0).

The definition of A184334 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A184334.P1266956492677702501

`ogf((1+x+x^2)/(1-x+x^2))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A184334

/-- `ogf((1+x+x^2)/(1-x+x^2))` -/
def P1266956492677702501.Spec : Prop :=
  ∀ n, P1266956492677702501.a n = A184334 n

theorem P1266956492677702501.correct : P1266956492677702501.Spec := by
  intro n
  simp only [A184334]

end A184334

/-!
# A184335: Numbers k such that A000001(k) > 1 and A000001(k) | k.

The programs for A184335, there is no canonical definition to state claims against.
-/

/-! ## A184335.P2092737208923019326

`A325160(n+2)*A338139(A000079(n+1))`
-/

namespace A184335.P2092737208923019326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325160 (n + 2) * A338139 (A000079 (n + 1)).toNat

end

end A184335.P2092737208923019326

/-! ## A184335.P2957457304369773802

`A318887(A068842(n+1))*A325160(n+2)`
-/

namespace A184335.P2957457304369773802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318887 (A068842 (n + 1)).toNat * A325160 (n + 2)

end

end A184335.P2957457304369773802

/-! ## A184335.P18043908188549687360

`A040000(A000225(n+2))*A325160(n+2)`
-/

namespace A184335.P18043908188549687360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A000225 (n + 2)).toNat * A325160 (n + 2)

end

end A184335.P18043908188549687360

/-! ## A184335.P742334083268991861

`A040000(A067755(n+2))*A325160(n+2)`
-/

namespace A184335.P742334083268991861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A067755 (n + 2)).toNat * A325160 (n + 2)

end

end A184335.P742334083268991861

/-! ## A184335.P111008078933159551

`A325160(n+2)*A325195(A325197(n+2))`
-/

namespace A184335.P111008078933159551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325160 (n + 2) * A325195 (A325197 (n + 2)).toNat

end

end A184335.P111008078933159551

/-!
# A184336: a(n) = n + floor((3*n)^(1/3) - 2/3).

The programs for A184336, the canonical program `A184336.P13570190536941852475` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184336 has offset 1).

The definition of A184336 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1+floor((3*(n+1))^(1/3)-2/3)` (program `A184336.P13570190536941852475`, by `A184336.P13570190536941852475.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A184336.P13570190536941852475

`n+1+floor((3*(n+1))^(1/3)-2/3)`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A184336

/-- `n+1+floor((3*(n+1))^(1/3)-2/3)` -/
def P13570190536941852475.Spec : Prop :=
  ∀ n, P13570190536941852475.a n = A184336 (n + 1)

theorem P13570190536941852475.correct : P13570190536941852475.Spec := by
  intro n
  simp only [A184336, Nat.add_sub_cancel]

end A184336

/-! ## A184336.P8929708064827907038

`comp[∑[A277903(A307604(2*n))]]`
-/

namespace A184336.P8929708064827907038
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277903 (A307604 (2 * n)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A184336.P8929708064827907038

namespace A184336

/-- `comp[∑[A277903(A307604(2*n))]]` -/
def P8929708064827907038.Spec : Prop :=
  ∀ n, (P8929708064827907038.a n : ℤ) = A184336 (n + 1)

end A184336

/-! ## A184336.P6892275690226564114

`comp[A197128(a(n-1)+2*n-1)]` with `a(0)=0`
-/

namespace A184336.P6892275690226564114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A197128 (f1 (n - 1) + (2 * n : ℤ) - 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A184336.P6892275690226564114

namespace A184336

/-- `comp[A197128(a(n-1)+2*n-1)]` -/
def P6892275690226564114.Spec : Prop :=
  ∀ n, (P6892275690226564114.a n : ℤ) = A184336 (n + 1)

end A184336

/-! ## A184336.P17124514818172230820

`comp[A374249(A058331(n))]`
-/

namespace A184336.P17124514818172230820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374249 (A058331 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A184336.P17124514818172230820

namespace A184336

/-- `comp[A374249(A058331(n))]` -/
def P17124514818172230820.Spec : Prop :=
  ∀ n, (P17124514818172230820.a n : ℤ) = A184336 (n + 1)

end A184336

/-! ## A184336.P9526556108397930843

`comp[A374249(A001105(n)+1)]`
-/

namespace A184336.P9526556108397930843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374249 (A001105 n + 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A184336.P9526556108397930843

namespace A184336

/-- `comp[A374249(A001105(n)+1)]` -/
def P9526556108397930843.Spec : Prop :=
  ∀ n, (P9526556108397930843.a n : ℤ) = A184336 (n + 1)

end A184336

/-! ## A184336.P1921627462999391831

`lt[2, A006530(A309346(n+1))]`
-/

namespace A184336.P1921627462999391831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A309346 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A184336.P1921627462999391831

namespace A184336

/-- `lt[2, A006530(A309346(n+1))]` -/
def P1921627462999391831.Spec : Prop :=
  ∀ n, (P1921627462999391831.a n : ℤ) = A184336 (n + 1)

end A184336

/-!
# A184337: a(n) is the integer whose decimal representation consists of n 8's followed by n 1's.

The programs for A184337, the canonical program `A184337.P6368528835179303585` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184337 has offset 0).

The definition of A184337 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A184337.P6368528835179303585

`A059482(n)*A002283(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A184337

/-- `A059482(n)*A002283(n)` -/
def P6368528835179303585.Spec : Prop :=
  ∀ n, P6368528835179303585.a n = A184337 n

theorem P6368528835179303585.correct : P6368528835179303585.Spec := by
  intro n
  simp only [A184337]

end A184337

/-! ## A184337.P11563324503878006900

`(8*100^n-7*10^n-1)/9`
-/

namespace A184337.P11563324503878006900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * 100 ^ n : ℤ) - (7 * 10 ^ n : ℤ) - 1 : ℚ) / 9

end

end A184337.P11563324503878006900

namespace A184337

/-- `(8*100^n-7*10^n-1)/9` -/
def P11563324503878006900.Spec : Prop :=
  ∀ n, P11563324503878006900.a n = (A184337 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11563324503878006900.correct : P11563324503878006900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184337] [A184337.P11563324503878006900.a, A184337.P6368528835179303585.a] [A002283, A002283.P2252111154706607536.a, A059482, A059482.P3144517274054644298.a]

end A184337

/-! ## A184337.P17949003680887303827

`(10^n-1)/9*A199689(n)`
-/

namespace A184337.P17949003680887303827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - 1 : ℚ) / 9 * (A199689 n : ℚ)

end

end A184337.P17949003680887303827

namespace A184337

/-- `(10^n-1)/9*A199689(n)` -/
def P17949003680887303827.Spec : Prop :=
  ∀ n, P17949003680887303827.a n = (A184337 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17949003680887303827.correct : P17949003680887303827.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184337] [A184337.P17949003680887303827.a, A184337.P6368528835179303585.a] [A002283, A002283.P2252111154706607536.a, A059482, A059482.P3144517274054644298.a, A199689, A199689.P13104816400412271063.a]

end A184337

/-! ## A184337.P12575908320837474350

`(10^n)²-10^n-A075412(n)`
-/

namespace A184337.P12575908320837474350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((10 ^ n) ^ 2 : ℤ) - (10 ^ n : ℤ) - A075412 n

end

end A184337.P12575908320837474350

namespace A184337

/-- `(10^n)²-10^n-A075412(n)` -/
def P12575908320837474350.Spec : Prop :=
  ∀ n, P12575908320837474350.a n = A184337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12575908320837474350.correct : P12575908320837474350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184337] [A184337.P12575908320837474350.a, A184337.P6368528835179303585.a] [A002283, A002283.P2252111154706607536.a, A059482, A059482.P3144517274054644298.a, A075412, A075412.P250540107073247414.a, A002277, A002277.P12879065700277818312.a]

end A184337

/-! ## A184337.P10466804673970708342

`(10^n)²-10^n-A002277(n)²`
-/

namespace A184337.P10466804673970708342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((10 ^ n) ^ 2 : ℤ) - (10 ^ n : ℤ) - A002277 n ^ 2

end

end A184337.P10466804673970708342

namespace A184337

/-- `(10^n)²-10^n-A002277(n)²` -/
def P10466804673970708342.Spec : Prop :=
  ∀ n, P10466804673970708342.a n = A184337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10466804673970708342.correct : P10466804673970708342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184337] [A184337.P10466804673970708342.a, A184337.P6368528835179303585.a] [A002277, A002277.P12879065700277818312.a, A002283, A002283.P2252111154706607536.a, A059482, A059482.P3144517274054644298.a]

end A184337

/-! ## A184337.P6785529240598369299

`lcm(A002283(n), A199689(n))`
-/

namespace A184337.P6785529240598369299
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002283 n) (A199689 n)

end

end A184337.P6785529240598369299

namespace A184337

/-- `lcm(A002283(n), A199689(n))` -/
def P6785529240598369299.Spec : Prop :=
  ∀ n, (P6785529240598369299.a n : ℤ) = A184337 n

end A184337

/-! ## A184337.P7382446525900105574

`A168624(n)-(A075412(n)+1)`
-/

namespace A184337.P7382446525900105574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168624 n - (A075412 n + 1)

end

end A184337.P7382446525900105574

namespace A184337

/-- `A168624(n)-(A075412(n)+1)` -/
def P7382446525900105574.Spec : Prop :=
  ∀ n, P7382446525900105574.a n = A184337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7382446525900105574.correct : P7382446525900105574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184337] [A184337.P7382446525900105574.a, A184337.P6368528835179303585.a] [A002283, A002283.P2252111154706607536.a, A059482, A059482.P3144517274054644298.a, A075412, A075412.P250540107073247414.a, A168624, A168624.P8445427409779693472.a, A002277, A002277.P12879065700277818312.a]

end A184337

/-! ## A184337.P4658953945812595020

`A002282(2*n)-A002281(n)`
-/

namespace A184337.P4658953945812595020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002282 (2 * n) - A002281 n

end

end A184337.P4658953945812595020

namespace A184337

/-- `A002282(2*n)-A002281(n)` -/
def P4658953945812595020.Spec : Prop :=
  ∀ n, P4658953945812595020.a n = A184337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4658953945812595020.correct : P4658953945812595020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184337] [A184337.P4658953945812595020.a, A184337.P6368528835179303585.a] [A002281, A002281.P10588741059418973815.a, A002282, A002282.P11594694327652366288.a, A002283, A002283.P2252111154706607536.a, A059482, A059482.P3144517274054644298.a]

end A184337

/-! ## A184337.P5960284307632362571

`A075415(n)+A075415(n)+A002283(n)`
-/

namespace A184337.P5960284307632362571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075415 n + (A075415 n + A002283 n)

end

end A184337.P5960284307632362571

namespace A184337

/-- `A075415(n)+A075415(n)+A002283(n)` -/
def P5960284307632362571.Spec : Prop :=
  ∀ n, P5960284307632362571.a n = A184337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5960284307632362571.correct : P5960284307632362571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184337] [A184337.P5960284307632362571.a, A184337.P6368528835179303585.a] [A002283, A002283.P2252111154706607536.a, A059482, A059482.P3144517274054644298.a, A075415, A075415.P11021567169670253529.a, A002278, A002278.P8453858393094762641.a]

end A184337

/-! ## A184337.P4099388545167421267

`A002283(n)+A002282(n)*A002283(n)`
-/

namespace A184337.P4099388545167421267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002283 n + A002282 n * A002283 n

end

end A184337.P4099388545167421267

namespace A184337

/-- `A002283(n)+A002282(n)*A002283(n)` -/
def P4099388545167421267.Spec : Prop :=
  ∀ n, P4099388545167421267.a n = A184337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4099388545167421267.correct : P4099388545167421267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184337] [A184337.P4099388545167421267.a, A184337.P6368528835179303585.a] [A002282, A002282.P11594694327652366288.a, A002283, A002283.P2252111154706607536.a, A059482, A059482.P3144517274054644298.a]

end A184337

/-!
# A184338: "Types" (parities of i and j) when all the numbers ir+j are ranked, where r=golden ratio, i>=0, j>=0.

The programs for A184338, there is no canonical definition to state claims against.
-/

/-! ## A184338.P503475555503650552

`(A183993(1+n)^3)%5`
-/

namespace A184338.P503475555503650552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A183993 (1 + n) ^ 3) 5

end

end A184338.P503475555503650552

/-! ## A184338.P16332869301668650220

`A279788(xor(A178334(n), A183993(n+1)))`
-/

namespace A184338.P16332869301668650220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279788 (Int.xor (A178334 n) (A183993 (n + 1))).toNat

end

end A184338.P16332869301668650220

/-! ## A184338.P15055842906489514662

`A004396(xor(A178334(n), A183993(n+1)))+1`
-/

namespace A184338.P15055842906489514662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (Int.xor (A178334 n) (A183993 (n + 1))).toNat + 1

end

end A184338.P15055842906489514662

/-!
# A184339: Number of strings of numbers x(i=1..n) in 0..n with sum i^4*x(i) equal to n^5.

The programs for A184339, there is no canonical definition to state claims against.
-/

/-! ## A184339.P17842826060125310005

`A184348(∑[4*n]+1)`
-/

namespace A184339.P17842826060125310005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A184339.P17842826060125310005

/-! ## A184339.P6749718928069976618

`∏{d}[A001844(n), A184348(#)]`
-/

namespace A184339.P6749718928069976618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A184348 d

end

end A184339.P6749718928069976618

/-! ## A184339.P10941282903760288999

`∏{d}[A131738(∑[4*n]), A184348(#)]`
-/

namespace A184339.P10941282903760288999
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131738 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A184348 d

end

end A184339.P10941282903760288999

/-!
# A184340: Number of strings of numbers x(i=1..n) in 0..1 with sum i^4*x(i) equal to n^4*1.

The programs for A184340, there is no canonical definition to state claims against.
-/

/-! ## A184340.P4894616978952090496

`gcd(A084989(n+4), A110971(A246655(n+1)))`
-/

namespace A184340.P4894616978952090496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A084989 (n + 4)) (A110971 (A246655 (n + 1)).toNat)

end

end A184340.P4894616978952090496

/-! ## A184340.P13070981005883457907

`A187243(A306149(2*(n+2))%A246277(n+4))`
-/

namespace A184340.P13070981005883457907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187243 (Int.tmod (A306149 (2 * (n + 2))) (A246277 (n + 4))).toNat

end

end A184340.P13070981005883457907

/-! ## A184340.P16148678131682044831

`A000010(A073812(A080400(A237016(A066025(n+1)))))`
-/

namespace A184340.P16148678131682044831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A073812 (A080400 (A237016 (A066025 (n + 1)).toNat).toNat).toNat).toNat

end

end A184340.P16148678131682044831

/-!
# A184341: Number of strings of numbers x(i=1..n) in 0..2 with sum i^4*x(i) equal to n^4*2.

The programs for A184341, there is no canonical definition to state claims against.
-/

/-! ## A184341.P15662831452989962610

`A184348(∑[2+n])`
-/

namespace A184341.P15662831452989962610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A184341.P15662831452989962610

/-!
# A184342: Number of strings of numbers x(i=1..n) in 0..3 with sum i^4*x(i) equal to n^4*3.

The programs for A184342, there is no canonical definition to state claims against.
-/

/-! ## A184342.P7325291387684597858

`A184348(∑[n+3]+1)`
-/

namespace A184342.P7325291387684597858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A184342.P7325291387684597858

/-!
# A184343: Number of strings of numbers x(i=1..n) in 0..4 with sum i^4*x(i) equal to n^4*4.

The programs for A184343, there is no canonical definition to state claims against.
-/

/-! ## A184343.P16913875769968604104

`A184348(∑[n+4]+3)`
-/

namespace A184343.P16913875769968604104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A184343.P16913875769968604104

/-!
# A184344: Number of strings of numbers x(i=1..n) in 0..5 with sum i^4*x(i) equal to n^4*5.

The programs for A184344, there is no canonical definition to state claims against.
-/

/-! ## A184344.P31893056175682244

`A184348(∑[n+5]+6)`
-/

namespace A184344.P31893056175682244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A184344.P31893056175682244

/-!
# A184345: Number of strings of numbers x(i=1..n) in 0..6 with sum i^4*x(i) equal to n^4*6.

The programs for A184345, there is no canonical definition to state claims against.
-/

/-! ## A184345.P5211837234001696612

`A184348(C(n+7, 2)-5)`
-/

namespace A184345.P5211837234001696612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (Nat.choose (n + 7) 2 - 5)

end

end A184345.P5211837234001696612

/-!
# A184346: Number of strings of numbers x(i=1..n) in 0..7 with sum i^4*x(i) equal to n^4*7.

The programs for A184346, there is no canonical definition to state claims against.
-/

/-! ## A184346.P1986294618197174067

`A184348(C(n+7, 2)+n+1)`
-/

namespace A184346.P1986294618197174067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (Nat.choose (n + 7) 2 + (n + 1))

end

end A184346.P1986294618197174067

/-!
# A184347: Number of strings of numbers x(i=1..n) in 0..8 with sum i^4*x(i) equal to n^4*8.

The programs for A184347, there is no canonical definition to state claims against.
-/

/-! ## A184347.P8843447696780402520

`A184348(eq[5, A219347(n)])`
-/

namespace A184347.P8843447696780402520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A184347.P8843447696780402520

/-! ## A184347.P457973341757571622

`A027589(A227500(n))`
-/

namespace A184347.P457973341757571622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027589 (A227500 n).toNat

end

end A184347.P457973341757571622

/-!
# A184348: Table read by antidiagonals: T(n,k) is the number of strings of numbers x(i=1..n) in 0..k with sum i^4*x(i) equal to n^4*k.

The programs for A184348, there is no canonical definition to state claims against.
-/

/-! ## A184348.P15341078932415804092

`A341052(A188316(n)+1)`
-/

namespace A184348.P15341078932415804092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341052 (A188316 n + 1).toNat

end

end A184348.P15341078932415804092

/-! ## A184348.P12577729818078787550

`A049076(A115648(n+1)%A250120(3*n+4))`
-/

namespace A184348.P12577729818078787550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049076 (Int.tmod (A115648 (n + 1)) (A250120 (3 * n + 4))).toNat

end

end A184348.P12577729818078787550

/-! ## A184348.P8495201998065146066

`A007318(A084938(n)%A349983(2*(n+1)))`
-/

namespace A184348.P8495201998065146066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (Int.tmod (A084938 n) (A349983 (2 * (n + 1)))).toNat

end

end A184348.P8495201998065146066

/-! ## A184348.P5638975811738530562

`A001511(gcd(A157397(n+1), A372591(n+1)))`
-/

namespace A184348.P5638975811738530562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (Int.gcd (A157397 (n + 1)) (A372591 (n + 1)))

end

end A184348.P5638975811738530562

/-! ## A184348.P7686349276694031997

`A239312(gcd(A319514(n), A239312(3*(n+1))%3))`
-/

namespace A184348.P7686349276694031997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239312 (Int.gcd (A319514 n) (Int.tmod (A239312 (3 * (n + 1))) 3))

end

end A184348.P7686349276694031997

/-!
# A184350: Number of strings of numbers x(i=1..4) in 0..n with sum i^4*x(i) equal to 256*n.

The programs for A184350, there is no canonical definition to state claims against.
-/

/-! ## A184350.P13393457546950252196

`A184348(∑[n+3]+7)`
-/

namespace A184350.P13393457546950252196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A184350.P13393457546950252196

/-!
# A184351: Number of strings of numbers x(i=1..5) in 0..n with sum i^4*x(i) equal to 625*n.

The programs for A184351, there is no canonical definition to state claims against.
-/

/-! ## A184351.P5162702840102854059

`A184348(∑[n+4]+11)`
-/

namespace A184351.P5162702840102854059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A184351.P5162702840102854059

/-!
# A184352: Number of strings of numbers x(i=1..6) in 0..n with sum i^4*x(i) equal to 1296*n.

The programs for A184352, there is no canonical definition to state claims against.
-/

/-! ## A184352.P12049407765311761522

`A184348(∑[n+5]+16)`
-/

namespace A184352.P12049407765311761522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A184352.P12049407765311761522

/-!
# A184353: Number of strings of numbers x(i=1..7) in 0..n with sum i^4*x(i) equal to 2401*n.

The programs for A184353, there is no canonical definition to state claims against.
-/

/-! ## A184353.P7503533024283873557

`A184348(C(n+7, 2)+7)`
-/

namespace A184353.P7503533024283873557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (Nat.choose (n + 7) 2 + 7)

end

end A184353.P7503533024283873557

/-!
# A184354: Number of strings of numbers x(i=1..8) in 0..n with sum i^4*x(i) equal to 4096*n.

The programs for A184354, there is no canonical definition to state claims against.
-/

/-! ## A184354.P17219229729273593917

`A184348(C(n+9, 2)-n)`
-/

namespace A184354.P17219229729273593917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (Nat.choose (n + 9) 2 - n)

end

end A184354.P17219229729273593917

/-! ## A184354.P14038256880249476512

`A122941(A026755(n))`
-/

namespace A184354.P14038256880249476512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122941 (A026755 n).toNat

end

end A184354.P14038256880249476512

/-!
# A184355: G.f.: Sum_{n>=0} x^n / [Sum_{k>=0} C(n+k-1,k)^2*(-x)^k]^n.

The programs for A184355, there is no canonical definition to state claims against.
-/

/-! ## A184355.P1199462955334011379

`A276796(∑{e}[n+1, #]+∏[abs(1-2*n)])`
-/

namespace A184355.P1199462955334011379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 * n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276796 (((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + ∏ j ∈ Finset.range (n + 1), f2 j).toNat

end

end A184355.P1199462955334011379

/-!
# A184356: G.f.: Sum_{n>=0} x^n/[Sum_{k=0..n} C(n,k)^2*(-x)^k]^n.

The programs for A184356, there is no canonical definition to state claims against.
-/

/-! ## A184356.P12355942276849850660

`A008612(A351772(n))+1`
-/

namespace A184356.P12355942276849850660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (A351772 n).toNat + 1

end

end A184356.P12355942276849850660

/-! ## A184356.P4032573316010293553

`A354246(A402357(n+1))`
-/

namespace A184356.P4032573316010293553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354246 (A402357 (n + 1)).toNat

end

end A184356.P4032573316010293553

/-!
# A184357: a(n) = Sum_{k=0..n} C(n^2-k^2, n-k)*C(k^2, k).

The programs for A184357, the canonical program `A184357.P3387795739609083957` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184357 has offset 0).

The definition of A184357 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n²-#², n-#)*C(#², #)]` (program `A184357.P3387795739609083957`, by `A184357.P3387795739609083957.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A184357.P3387795739609083957

`∑{#}[n, C(n²-#², n-#)*C(#², #)]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A184357

/-- `∑{#}[n, C(n²-#², n-#)*C(#², #)]` -/
def P3387795739609083957.Spec : Prop :=
  ∀ n, (P3387795739609083957.a n : ℤ) = A184357 n

theorem P3387795739609083957.correct : P3387795739609083957.Spec := by
  intro n
  simp only [A184357]

end A184357

/-!
# A184358: a(n) = (n+1)!^2/2^n.

The programs for A184358, the canonical program `A184358.P3840712160503001842` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184358 has offset 0).

The definition of A184358 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A184358.P5430846162487274899

`(n+1)²*a(n-1)/2` with `a(0)=1`
-/

namespace A184358.P5430846162487274899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 1) ^ 2 : ℚ) * a (n - 1) / 2

end

end A184358.P5430846162487274899

namespace A184358

/-- `(n+1)²*a(n-1)/2` -/
def P5430846162487274899.Spec : Prop :=
  ∀ n, P5430846162487274899.a n = (A184358 n : ℚ)

end A184358

/-! ## A184358.P14470570739931069748

`(n+1)*A006472(n+1)`
-/

namespace A184358.P14470570739931069748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A006472 (n + 1)

end

end A184358.P14470570739931069748

namespace A184358

/-- `(n+1)*A006472(n+1)` -/
def P14470570739931069748.Spec : Prop :=
  ∀ n, P14470570739931069748.a n = A184358 n

end A184358

/-! ## A184358.P3840712160503001842

`(n+1)!²/2^n`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A184358

/-- `(n+1)!²/2^n` -/
def P3840712160503001842.Spec : Prop :=
  ∀ n, P3840712160503001842.a n = (A184358 n : ℚ)

end A184358

/-! ## A184358.P6875756315040279723

`record[n²*T(n-2,k)]` with `a(0)=1, a(1)=2`
-/

namespace A184358.P6875756315040279723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  n ^ 2 * SequenceMachineLib.triUp2 f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184358.P6875756315040279723

namespace A184358

/-- `record[n²*T(n-2,k)]` -/
def P6875756315040279723.Spec : Prop :=
  ∀ n, (P6875756315040279723.a n : ℤ) = A184358 n

end A184358

/-! ## A184358.P16041819597584938478

`2*∏[(n+1)²/2]`
-/

namespace A184358.P16041819597584938478
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A184358.P16041819597584938478

namespace A184358

/-- `2*∏[(n+1)²/2]` -/
def P16041819597584938478.Spec : Prop :=
  ∀ n, P16041819597584938478.a n = (A184358 n : ℚ)

end A184358

/-!
# A184359: Recurrence: Sum_{n>=0} a(n-k)*a(k) = (n+1)!^2/2^n.

The programs for A184359, there is no canonical definition to state claims against.
-/

/-! ## A184359.P14555562256818547327

`A229548(n+1)-A025463(A184361(n))`
-/

namespace A184359.P14555562256818547327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229548 (n + 1) - A025463 (A184361 n).toNat

end

end A184359.P14555562256818547327

/-!
# A184360: G.f.: A(x) = x/Series_Reversion(x*G(x)) where G(x) = Sum_{n>=0} (n+1)!^2*(x/2)^n.

The programs for A184360, there is no canonical definition to state claims against.
-/

/-! ## A184360.P12501970734884066534

`∏{p}[A048143(n)²+n², #]`
-/

namespace A184360.P12501970734884066534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048143 n ^ 2 + (n ^ 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A184360.P12501970734884066534

/-!
# A184361: Self-convolution equals A184360.

The programs for A184361, there is no canonical definition to state claims against.
-/

/-! ## A184361.P17889473754098852159

`or(n, A214974(A006125(n)))`
-/

namespace A184361.P17889473754098852159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A214974 (A006125 n).toNat)

end

end A184361.P17889473754098852159

/-! ## A184361.P16425820539477675291

`lcm(A008756(n), A279207(A322912(n)))`
-/

namespace A184361.P16425820539477675291
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008756 n) (A279207 (A322912 n).toNat)

end

end A184361.P16425820539477675291

/-!
# A184362: G.f.: eta(x) + x*eta'(x).

The programs for A184362, the canonical program `A184362.P12277345138454522326` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184362 has offset 0).

The definition of A184362 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 419 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A184362.P17732501637660668273

`(1+n)*A010815(n)`
-/

namespace A184362.P17732501637660668273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A010815 n

end

end A184362.P17732501637660668273

namespace A184362

/-- `(1+n)*A010815(n)` -/
def P17732501637660668273.Spec : Prop :=
  ∀ n, P17732501637660668273.a n = A184362 n

/-- Found by the tactic `unfold_references`. -/
theorem P17732501637660668273.correct : P17732501637660668273.Spec := by
  intro n
  simp only [A184362, Nat.add_sub_cancel, A184362.P17732501637660668273.a, A184362.P12277345138454522326.f1, A184362.P12277345138454522326.a, A010815, A010815.P5219802530418017542.f1, A010815.P5219802530418017542.a, A078616, A078616.P11557008643438510974.a, A007877, A007877.P13957624937217873679.a, A235963, A235963.P8917601203416474347.a, A085141, A085141.P2552504133626541575.a, A180447, A180447.P3440103669525281536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A184362

/-! ## A184362.P17861624695856160020

`(1+n)*(A007706(n)-1)`
-/

namespace A184362.P17861624695856160020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (A007706 n - 1)

end

end A184362.P17861624695856160020

namespace A184362

/-- `(1+n)*(A007706(n)-1)` -/
def P17861624695856160020.Spec : Prop :=
  ∀ n, P17861624695856160020.a n = A184362 n

end A184362

/-! ## A184362.P2337158209472916485

`(1+n)*A274719(2*n)`
-/

namespace A184362.P2337158209472916485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A274719 (2 * n)

end

end A184362.P2337158209472916485

namespace A184362

/-- `(1+n)*A274719(2*n)` -/
def P2337158209472916485.Spec : Prop :=
  ∀ n, P2337158209472916485.a n = A184362 n

end A184362

/-! ## A184362.P17491991101330740889

`(1+n)*A185124(8*n)`
-/

namespace A184362.P17491991101330740889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A185124 (8 * n)

end

end A184362.P17491991101330740889

namespace A184362

/-- `(1+n)*A185124(8*n)` -/
def P17491991101330740889.Spec : Prop :=
  ∀ n, P17491991101330740889.a n = A184362 n

end A184362

/-! ## A184362.P2614168138979428162

`(n+1)*A134756(n)%2`
-/

namespace A184362.P2614168138979428162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.tmod (A134756 n) 2

end

end A184362.P2614168138979428162

namespace A184362

/-- `(n+1)*A134756(n)%2` -/
def P2614168138979428162.Spec : Prop :=
  ∀ n, P2614168138979428162.a n = A184362 n

end A184362

/-! ## A184362.P14137852718165313941

`(n+1)*(A286956(n)-n)`
-/

namespace A184362.P14137852718165313941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A286956 n - (n : ℤ))

end

end A184362.P14137852718165313941

namespace A184362

/-- `(n+1)*(A286956(n)-n)` -/
def P14137852718165313941.Spec : Prop :=
  ∀ n, P14137852718165313941.a n = A184362 n

/-- Found by the tactic `unfold_references`. -/
theorem P14137852718165313941.correct : P14137852718165313941.Spec := by
  intro n
  simp only [A184362, Nat.add_sub_cancel, A184362.P14137852718165313941.a, A184362.P12277345138454522326.f1, A184362.P12277345138454522326.a, A078616, A078616.P11557008643438510974.a, A286956, A286956.P16005335099664677132.a, A007877, A007877.P13957624937217873679.a, A010815, A010815.P5219802530418017542.f1, A010815.P5219802530418017542.a, A235963, A235963.P8917601203416474347.a, A085141, A085141.P2552504133626541575.a, A180447, A180447.P3440103669525281536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A184362

/-! ## A184362.P4976985013234077385

`xor(n, (-1)^n)*A121373(n)`
-/

namespace A184362.P4976985013234077385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((-1) ^ n) * A121373 n

end

end A184362.P4976985013234077385

namespace A184362

/-- `xor(n, (-1)^n)*A121373(n)` -/
def P4976985013234077385.Spec : Prop :=
  ∀ n, P4976985013234077385.a n = A184362 n

end A184362

/-! ## A184362.P12277345138454522326

`(n+1)*Δ[A078616(abs(1-n))]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A184362

/-- `(n+1)*Δ[A078616(abs(1-n))]` -/
def P12277345138454522326.Spec : Prop :=
  ∀ n, P12277345138454522326.a n = A184362 n

theorem P12277345138454522326.correct : P12277345138454522326.Spec := by
  intro n
  simp only [A184362]

end A184362

/-! ## A184362.P17846428900501722082

`A010815(n)-A147843(n)`
-/

namespace A184362.P17846428900501722082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n - A147843 n

end

end A184362.P17846428900501722082

namespace A184362

/-- `A010815(n)-A147843(n)` -/
def P17846428900501722082.Spec : Prop :=
  ∀ n, P17846428900501722082.a n = A184362 n

/-- Found by the tactic `unfold_references`. -/
theorem P17846428900501722082.correct : P17846428900501722082.Spec := by
  intro n
  simp only [A184362, Nat.add_sub_cancel, A184362.P17846428900501722082.a, A184362.P12277345138454522326.f1, A184362.P12277345138454522326.a, A010815, A010815.P5219802530418017542.f1, A010815.P5219802530418017542.a, A078616, A078616.P11557008643438510974.a, A147843, A147843.P14429766809705781327.a, A007877, A007877.P13957624937217873679.a, A235963, A235963.P8917601203416474347.a, A085141, A085141.P2552504133626541575.a, A180447, A180447.P3440103669525281536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A184362

/-! ## A184362.P4823453791953143692

`A010815(n)*A199343(n)`
-/

namespace A184362.P4823453791953143692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n * A199343 n

end

end A184362.P4823453791953143692

namespace A184362

/-- `A010815(n)*A199343(n)` -/
def P4823453791953143692.Spec : Prop :=
  ∀ n, P4823453791953143692.a n = A184362 n

end A184362

/-! ## A184362.P8458086103983520313

`A010815(n)*A199344(n)`
-/

namespace A184362.P8458086103983520313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n * A199344 n

end

end A184362.P8458086103983520313

namespace A184362

/-- `A010815(n)*A199344(n)` -/
def P8458086103983520313.Spec : Prop :=
  ∀ n, P8458086103983520313.a n = A184362 n

end A184362

/-! ## A184362.P6815294098270530154

`(n+1)*A380038(∑[n+1])`
-/

namespace A184362.P6815294098270530154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A380038 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A184362.P6815294098270530154

namespace A184362

/-- `(n+1)*A380038(∑[n+1])` -/
def P6815294098270530154.Spec : Prop :=
  ∀ n, P6815294098270530154.a n = A184362 n

end A184362

/-! ## A184362.P7461403087402020199

`(n+1)*A322212(∑[n])`
-/

namespace A184362.P7461403087402020199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A322212 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A184362.P7461403087402020199

namespace A184362

/-- `(n+1)*A322212(∑[n])` -/
def P7461403087402020199.Spec : Prop :=
  ∀ n, P7461403087402020199.a n = A184362 n

end A184362

/-!
# A184363: G.f.: eta(x)^3*(1 + x*eta'(x)/eta(x)), where eta(x) is Dedekind's eta(q) function without the q^(1/24) factor.

The programs for A184363, the canonical program `A184363.P2962500136500042189` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184363 has offset 0).

The definition of A184363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 219 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A184363.P4636616173536978707

`(1+n/3)*A010816(n)`
-/

namespace A184363.P4636616173536978707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (n : ℚ) / 3) * (A010816 n : ℚ)

end

end A184363.P4636616173536978707

namespace A184363

/-- `(1+n/3)*A010816(n)` -/
def P4636616173536978707.Spec : Prop :=
  ∀ n, P4636616173536978707.a n = (A184363 n : ℚ)

end A184363

/-! ## A184363.P1255679299491931122

`(n+3)/3*Δ[A274094(n)]`
-/

namespace A184363.P1255679299491931122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274094 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / 3 * (f1 (n + 1) - f1 n : ℚ)

end

end A184363.P1255679299491931122

namespace A184363

/-- `(n+3)/3*Δ[A274094(n)]` -/
def P1255679299491931122.Spec : Prop :=
  ∀ n, P1255679299491931122.a n = (A184363 n : ℚ)

end A184363

/-! ## A184363.P15651008527565118707

`∑[A099375(n)]*A197870(n)`
-/

namespace A184363.P15651008527565118707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A197870 n

end

end A184363.P15651008527565118707

namespace A184363

/-- `∑[A099375(n)]*A197870(n)` -/
def P15651008527565118707.Spec : Prop :=
  ∀ n, P15651008527565118707.a n = A184363 n

end A184363

/-! ## A184363.P5298754870465179119

`2*A010816(n)-A184366(n)`
-/

namespace A184363.P5298754870465179119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A010816 n - A184366 n

end

end A184363.P5298754870465179119

namespace A184363

/-- `2*A010816(n)-A184366(n)` -/
def P5298754870465179119.Spec : Prop :=
  ∀ n, P5298754870465179119.a n = A184363 n

end A184363

/-! ## A184363.P12677922330963755220

`∑[A005408(A025581(n))]*A197870(n)`
-/

namespace A184363.P12677922330963755220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A025581 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A197870 n

end

end A184363.P12677922330963755220

namespace A184363

/-- `∑[A005408(A025581(n))]*A197870(n)` -/
def P12677922330963755220.Spec : Prop :=
  ∀ n, P12677922330963755220.a n = A184363 n

end A184363

/-! ## A184363.P6634010065651638932

`∑[A088226(A017101(n))]*A197870(n)`
-/

namespace A184363.P6634010065651638932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088226 (A017101 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A197870 n

end

end A184363.P6634010065651638932

namespace A184363

/-- `∑[A088226(A017101(n))]*A197870(n)` -/
def P6634010065651638932.Spec : Prop :=
  ∀ n, P6634010065651638932.a n = A184363 n

end A184363

/-! ## A184363.P2962500136500042189

`∑[A099375(n)]*A009531(A198954(n))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A184363

/-- `∑[A099375(n)]*A009531(A198954(n))` -/
def P2962500136500042189.Spec : Prop :=
  ∀ n, P2962500136500042189.a n = A184363 n

theorem P2962500136500042189.correct : P2962500136500042189.Spec := by
  intro n
  simp only [A184363]

end A184363

/-! ## A184363.P17527413699176850708

`A049480(A004736(n+1))*A197870(n)`
-/

namespace A184363.P17527413699176850708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049480 (A004736 (n + 1)).toNat * A197870 n

end

end A184363.P17527413699176850708

namespace A184363

/-- `A049480(A004736(n+1))*A197870(n)` -/
def P17527413699176850708.Spec : Prop :=
  ∀ n, P17527413699176850708.a n = A184363 n

end A184363

/-! ## A184363.P151269106170577728

`∑[A099375(n)]*A154269(A054582(n))`
-/

namespace A184363.P151269106170577728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A154269 (A054582 n).toNat

end

end A184363.P151269106170577728

namespace A184363

/-- `∑[A099375(n)]*A154269(A054582(n))` -/
def P151269106170577728.Spec : Prop :=
  ∀ n, P151269106170577728.a n = A184363 n

end A184363

/-!
# A184365: G.f.: eta(x) - x*eta'(x), where eta(x) is Dedekind's eta(q) function without the q^(1/24) factor.

The programs for A184365, the canonical program `A184365.P16997047362946431375` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184365 has offset 0).

The definition of A184365 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 837 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A184365.P6248216514080610165

`(1-n)*A010815(n)`
-/

namespace A184365.P6248216514080610165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) * A010815 n

end

end A184365.P6248216514080610165

namespace A184365

/-- `(1-n)*A010815(n)` -/
def P6248216514080610165.Spec : Prop :=
  ∀ n, P6248216514080610165.a n = A184365 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6248216514080610165.correct : P6248216514080610165.Spec := by
  sequence_tactic Tactics.offset_window_closers [A184365] [A184365.P6248216514080610165.a, A184365.P16997047362946431375.f1, A184365.P16997047362946431375.a] []

end A184365

/-! ## A184365.P6575167484668911932

`(1-n)*(A007706(n)-1)`
-/

namespace A184365.P6575167484668911932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) * (A007706 n - 1)

end

end A184365.P6575167484668911932

namespace A184365

/-- `(1-n)*(A007706(n)-1)` -/
def P6575167484668911932.Spec : Prop :=
  ∀ n, P6575167484668911932.a n = A184365 n

end A184365

/-! ## A184365.P3709970031665387918

`(1-n)*A274719(2*n)`
-/

namespace A184365.P3709970031665387918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) * A274719 (2 * n)

end

end A184365.P3709970031665387918

namespace A184365

/-- `(1-n)*A274719(2*n)` -/
def P3709970031665387918.Spec : Prop :=
  ∀ n, P3709970031665387918.a n = A184365 n

end A184365

/-! ## A184365.P12371355107748499873

`(1-n)*A185124(8*n)`
-/

namespace A184365.P12371355107748499873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) * A185124 (8 * n)

end

end A184365.P12371355107748499873

namespace A184365

/-- `(1-n)*A185124(8*n)` -/
def P12371355107748499873.Spec : Prop :=
  ∀ n, P12371355107748499873.a n = A184365 n

end A184365

/-! ## A184365.P8128981161469898514

`(1-n)*(A286956(n)-n)`
-/

namespace A184365.P8128981161469898514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) * (A286956 n - (n : ℤ))

end

end A184365.P8128981161469898514

namespace A184365

/-- `(1-n)*(A286956(n)-n)` -/
def P8128981161469898514.Spec : Prop :=
  ∀ n, P8128981161469898514.a n = A184365 n

/-- Found by the tactic `unfold_references`. -/
theorem P8128981161469898514.correct : P8128981161469898514.Spec := by
  intro n
  simp only [A184365, Nat.add_sub_cancel, A184365.P8128981161469898514.a, A184365.P16997047362946431375.f1, A184365.P16997047362946431375.a, A078616, A078616.P11557008643438510974.a, A286956, A286956.P16005335099664677132.a, A007877, A007877.P13957624937217873679.a, A010815, A010815.P5219802530418017542.f1, A010815.P5219802530418017542.a, A235963, A235963.P8917601203416474347.a, A085141, A085141.P2552504133626541575.a, A180447, A180447.P3440103669525281536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A184365

/-! ## A184365.P10483634502562035442

`-((n-1)*A134756(n)%2)`
-/

namespace A184365.P10483634502562035442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(((n : ℤ) - 1) * Int.tmod (A134756 n) 2)

end

end A184365.P10483634502562035442

namespace A184365

/-- `-((n-1)*A134756(n)%2)` -/
def P10483634502562035442.Spec : Prop :=
  ∀ n, P10483634502562035442.a n = A184365 n

end A184365

/-! ## A184365.P16997047362946431375

`(1-n)*Δ[A078616(abs(1-n))]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A184365

/-- `(1-n)*Δ[A078616(abs(1-n))]` -/
def P16997047362946431375.Spec : Prop :=
  ∀ n, P16997047362946431375.a n = A184365 n

theorem P16997047362946431375.correct : P16997047362946431375.Spec := by
  intro n
  simp only [A184365]

end A184365

/-! ## A184365.P821339862640188683

`A147843(n)+A010815(n)`
-/

namespace A184365.P821339862640188683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147843 n + A010815 n

end

end A184365.P821339862640188683

namespace A184365

/-- `A147843(n)+A010815(n)` -/
def P821339862640188683.Spec : Prop :=
  ∀ n, P821339862640188683.a n = A184365 n

/-- Found by the tactic `unfold_references`. -/
theorem P821339862640188683.correct : P821339862640188683.Spec := by
  intro n
  simp only [A184365, Nat.add_sub_cancel, A184365.P821339862640188683.a, A184365.P16997047362946431375.f1, A184365.P16997047362946431375.a, A010815, A010815.P5219802530418017542.f1, A010815.P5219802530418017542.a, A078616, A078616.P11557008643438510974.a, A147843, A147843.P14429766809705781327.a, A007877, A007877.P13957624937217873679.a, A235963, A235963.P8917601203416474347.a, A085141, A085141.P2552504133626541575.a, A180447, A180447.P3440103669525281536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A184365

/-! ## A184365.P50937908239527587

`A010815(n)*A024000(n)`
-/

namespace A184365.P50937908239527587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 n * A024000 n

end

end A184365.P50937908239527587

namespace A184365

/-- `A010815(n)*A024000(n)` -/
def P50937908239527587.Spec : Prop :=
  ∀ n, P50937908239527587.a n = A184365 n

/-- Found by the tactic `unfold_references`. -/
theorem P50937908239527587.correct : P50937908239527587.Spec := by
  intro n
  simp only [A184365, Nat.add_sub_cancel, A184365.P50937908239527587.a, A184365.P16997047362946431375.f1, A184365.P16997047362946431375.a, A010815, A010815.P5219802530418017542.f1, A010815.P5219802530418017542.a, A024000, A024000.P8748414335487061084.a, A078616, A078616.P11557008643438510974.a, A007877, A007877.P13957624937217873679.a, A235963, A235963.P8917601203416474347.a, A085141, A085141.P2552504133626541575.a, A180447, A180447.P3440103669525281536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A184365

/-! ## A184365.P6889180256792500451

`(1-n)*A322212(∑[n])`
-/

namespace A184365.P6889180256792500451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) * A322212 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A184365.P6889180256792500451

namespace A184365

/-- `(1-n)*A322212(∑[n])` -/
def P6889180256792500451.Spec : Prop :=
  ∀ n, P6889180256792500451.a n = A184365 n

end A184365

/-!
# A184366: G.f.: eta(x)^3*(1 - x*eta'(x)/eta(x)), where eta(x) is Dedekind's eta(q) function without the q^(1/24) factor.

The programs for A184366, the canonical program `A184366.P5150101463797216766` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184366 has offset 0).

The definition of A184366 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A184366.P5150101463797216766

`(3-n)/3*A010816(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A184366

/-- `(3-n)/3*A010816(n)` -/
def P5150101463797216766.Spec : Prop :=
  ∀ n, P5150101463797216766.a n = (A184366 n : ℚ)

end A184366

/-! ## A184366.P9370040805782088683

`(3-n)*Δ[A274094(n)]/3`
-/

namespace A184366.P9370040805782088683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274094 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 - (n : ℤ) : ℚ) * ((f1 (n + 1) - f1 n : ℚ) / 3)

end

end A184366.P9370040805782088683

namespace A184366

/-- `(3-n)*Δ[A274094(n)]/3` -/
def P9370040805782088683.Spec : Prop :=
  ∀ n, P9370040805782088683.a n = (A184366 n : ℚ)

end A184366

/-! ## A184366.P3968823107911316184

`2*A010816(n)-A184363(n)`
-/

namespace A184366.P3968823107911316184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A010816 n - A184363 n

end

end A184366.P3968823107911316184

namespace A184366

/-- `2*A010816(n)-A184363(n)` -/
def P3968823107911316184.Spec : Prop :=
  ∀ n, P3968823107911316184.a n = A184366 n

end A184366

/-!
# A184367: 1/3 the number of (n+1) X (n+1) 0..2 arrays with every 2 X 2 subblock having at least two equal elements connected horizontally or vertically.

The programs for A184367, there is no canonical definition to state claims against.
-/

/-! ## A184367.P372078463536239087

`A184376((n+1)²+n²)`
-/

namespace A184367.P372078463536239087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184376 ((n + 1) ^ 2 + n ^ 2)

end

end A184367.P372078463536239087

/-!
# A184368: 1/3 the number of (n+1) X 2 0..2 arrays with every 2 X 2 subblock having at least two equal elements connected horizontally or vertically.

The programs for A184368, the canonical program `A184368.P13016588224155674638` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184368 has offset 1).

The definition of A184368 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A184368.P2548437123332157970

`ogf((21+27x)/(1-6x-9x^2))`
-/

namespace A184368.P2548437123332157970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [21, 27] [1, -6, -9] n

end

end A184368.P2548437123332157970

namespace A184368

/-- `ogf((21+27x)/(1-6x-9x^2))` -/
def P2548437123332157970.Spec : Prop :=
  ∀ n, P2548437123332157970.a n = A184368 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2548437123332157970.correct : P2548437123332157970.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A184368, Nat.add_sub_cancel, A184368.P2548437123332157970.a, A184368.P13016588224155674638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A184368

/-! ## A184368.P13016588224155674638

`6*a(n-1)+9*a(n-2)` with `a(0)=21, a(1)=153`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A184368

/-- `6*a(n-1)+9*a(n-2)` -/
def P13016588224155674638.Spec : Prop :=
  ∀ n, (P13016588224155674638.a n : ℤ) = A184368 (n + 1)

theorem P13016588224155674638.correct : P13016588224155674638.Spec := by
  intro n
  simp only [A184368, Nat.add_sub_cancel]

end A184368

/-! ## A184368.P6943631465805837337

`abs(Δ[A251733(n+1)])`
-/

namespace A184368.P6943631465805837337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251733 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A184368.P6943631465805837337

namespace A184368

/-- `abs(Δ[A251733(n+1)])` -/
def P6943631465805837337.Spec : Prop :=
  ∀ n, P6943631465805837337.a n = A184368 (n + 1)

end A184368

/-! ## A184368.P2379263530362930853

`3^(n+1)*A078057(n+2)`
-/

namespace A184368.P2379263530362930853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) * A078057 (n + 2)

end

end A184368.P2379263530362930853

namespace A184368

/-- `3^(n+1)*A078057(n+2)` -/
def P2379263530362930853.Spec : Prop :=
  ∀ n, P2379263530362930853.a n = A184368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2379263530362930853.correct : P2379263530362930853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184368] [A184368.P2379263530362930853.a, A184368.P13016588224155674638.a] [A078057, A078057.P11711622473166393026.a]

end A184368

/-! ## A184368.P4954540618727167012

`3^(n+1)*A001333(n+3)`
-/

namespace A184368.P4954540618727167012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) * A001333 (n + 3)

end

end A184368.P4954540618727167012

namespace A184368

/-- `3^(n+1)*A001333(n+3)` -/
def P4954540618727167012.Spec : Prop :=
  ∀ n, P4954540618727167012.a n = A184368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4954540618727167012.correct : P4954540618727167012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184368] [A184368.P4954540618727167012.a, A184368.P13016588224155674638.a] [A001333, A001333.P7655660048620087713.a]

end A184368

/-! ## A184368.P12926443261426649397

`Δ[A000129(n+3)]*A000244(n+1)`
-/

namespace A184368.P12926443261426649397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000244 (n + 1)

end

end A184368.P12926443261426649397

namespace A184368

/-- `Δ[A000129(n+3)]*A000244(n+1)` -/
def P12926443261426649397.Spec : Prop :=
  ∀ n, P12926443261426649397.a n = A184368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12926443261426649397.correct : P12926443261426649397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184368] [A184368.P12926443261426649397.f1, A184368.P12926443261426649397.a, A184368.P13016588224155674638.a] [A000129, A000129.P3563729298025900801.a, A000244, A000244.P17162167222172810417.a]

end A184368

/-! ## A184368.P3246755931206708572

`A078057(n+2)*A083658(2*(n+1))`
-/

namespace A184368.P3246755931206708572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 (n + 2) * A083658 (2 * (n + 1))

end

end A184368.P3246755931206708572

namespace A184368

/-- `A078057(n+2)*A083658(2*(n+1))` -/
def P3246755931206708572.Spec : Prop :=
  ∀ n, P3246755931206708572.a n = A184368 (n + 1)

end A184368

/-! ## A184368.P9068444529781157238

`A078057(n+2)*A108411(2*(n+1))`
-/

namespace A184368.P9068444529781157238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 (n + 2) * A108411 (2 * (n + 1))

end

end A184368.P9068444529781157238

namespace A184368

/-- `A078057(n+2)*A108411(2*(n+1))` -/
def P9068444529781157238.Spec : Prop :=
  ∀ n, P9068444529781157238.a n = A184368 (n + 1)

end A184368

/-! ## A184368.P9188030314980207965

`A001333(n+3)*A083658(2*(n+1))`
-/

namespace A184368.P9188030314980207965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 3) * A083658 (2 * (n + 1))

end

end A184368.P9188030314980207965

namespace A184368

/-- `A001333(n+3)*A083658(2*(n+1))` -/
def P9188030314980207965.Spec : Prop :=
  ∀ n, P9188030314980207965.a n = A184368 (n + 1)

end A184368

/-! ## A184368.P9978534699256909561

`A001333(n+3)*A108411(2*(n+1))`
-/

namespace A184368.P9978534699256909561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 3) * A108411 (2 * (n + 1))

end

end A184368.P9978534699256909561

namespace A184368

/-- `A001333(n+3)*A108411(2*(n+1))` -/
def P9978534699256909561.Spec : Prop :=
  ∀ n, P9978534699256909561.a n = A184368 (n + 1)

end A184368

/-! ## A184368.P16099460400680224092

`A223212(n+2)/6`
-/

namespace A184368.P16099460400680224092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A223212 (n + 2) : ℚ) / 6

end

end A184368.P16099460400680224092

namespace A184368

/-- `A223212(n+2)/6` -/
def P16099460400680224092.Spec : Prop :=
  ∀ n, P16099460400680224092.a n = (A184368 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16099460400680224092.correct : P16099460400680224092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184368] [A184368.P16099460400680224092.a, A184368.P13016588224155674638.a] [A223212, A223212.P7789862753238068417.a]

end A184368

/-!
# A184369: 1/3 the number of (n+1) X 3 0..2 arrays with every 2 X 2 subblock having at least two equal elements connected horizontally or vertically.

The programs for A184369, there is no canonical definition to state claims against.
-/

/-! ## A184369.P6704313906061640572

`ogf((153+154x-507x^2+162x^3)/(1-17x-19x^2+57x^3-18x^4))`
-/

namespace A184369.P6704313906061640572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [153, 154, -507, 162] [1, -17, -19, 57, -18] n

end

end A184369.P6704313906061640572

/-! ## A184369.P2470651459167637875

`A184376(∑[n+1]+2)`
-/

namespace A184369.P2470651459167637875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184376 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A184369.P2470651459167637875

/-! ## A184369.P16451668875205482942

`record[root(A184376(n+3), A094527(n))]`
-/

namespace A184369.P16451668875205482942
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A184376 (n + 3) : ℝ) ^ (1 / (A094527 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184369.P16451668875205482942

/-! ## A184369.P13826167903983790508

`record[root(A184376(n+3), A140303(n))]`
-/

namespace A184369.P13826167903983790508
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A184376 (n + 3) : ℝ) ^ (1 / (A140303 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184369.P13826167903983790508

/-! ## A184369.P14952386679437666354

`record[gcd(A025581(n), A184376(n+3))]`
-/

namespace A184369.P14952386679437666354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A184376 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184369.P14952386679437666354

/-!
# A184370: 1/3 the number of (n+1)X4 0..2 arrays with every 2X2 subblock having at least two equal elements connected horizontally or vertically.

The programs for A184370, there is no canonical definition to state claims against.
-/

/-! ## A184370.P10402026121367782064

`A184376(∑[n+2]+4)`
-/

namespace A184370.P10402026121367782064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184376 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A184370.P10402026121367782064

/-! ## A184370.P4687725331353204296

`record[A184376(A198467(n+1)+3)]`
-/

namespace A184370.P4687725331353204296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184376 (A198467 (n + 1) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184370.P4687725331353204296

/-!
# A184371: 1/3 the number of (n+1) X 5 0..2 arrays with every 2 X 2 subblock having at least two equal elements connected horizontally or vertically.

The programs for A184371, there is no canonical definition to state claims against.
-/

/-! ## A184371.P4944001361387818527

`A184376(A167614(n+2)+1)`
-/

namespace A184371.P4944001361387818527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184376 (A167614 (n + 2) + 1).toNat

end

end A184371.P4944001361387818527

/-! ## A184371.P10790855056884363037

`A184376(A141214(1+n))`
-/

namespace A184371.P10790855056884363037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184376 (A141214 (1 + n)).toNat

end

end A184371.P10790855056884363037

/-!
# A184372: 1/3 the number of (n+1)X6 0..2 arrays with every 2X2 subblock having at least two equal elements connected horizontally or vertically.

The programs for A184372, there is no canonical definition to state claims against.
-/

/-! ## A184372.P5838249837192268123

`A184376(A374005(n+1))`
-/

namespace A184372.P5838249837192268123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184376 (A374005 (n + 1)).toNat

end

end A184372.P5838249837192268123

/-!
# A184377: 1/12 the number of (n+2)X(n+2) 0..2 arrays with each 3X3 subblock containing three of each value.

The programs for A184377, there is no canonical definition to state claims against.
-/

/-! ## A184377.P5187880473339503025

`A184386(∑[4*n]+1)`
-/

namespace A184377.P5187880473339503025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A184377.P5187880473339503025

/-! ## A184377.P13942609998922392672

`record[A184386(A286145(n)+1)]`
-/

namespace A184377.P13942609998922392672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (A286145 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184377.P13942609998922392672

/-!
# A184378: 1/12 the number of (n+2) X 3 0..2 arrays with each 3 X 3 subblock containing three of each value.

The programs for A184378, there is no canonical definition to state claims against.
-/

/-! ## A184378.P16242349114263902918

`A184386(∑[n]+1)`
-/

namespace A184378.P16242349114263902918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A184378.P16242349114263902918

/-! ## A184378.P6739357172045210178

`record[A184386(1+n)]`
-/

namespace A184378.P6739357172045210178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184378.P6739357172045210178

/-!
# A184379: 1/12 the number of (n+2) X 4 0..2 arrays with each 3 X 3 subblock containing three of each value.

The programs for A184379, there is no canonical definition to state claims against.
-/

/-! ## A184379.P11992627474829951275

`A184386(∑[1+n]+2)`
-/

namespace A184379.P11992627474829951275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A184379.P11992627474829951275

/-! ## A184379.P17694333102190157520

`record[A184386(A183234(n+1))]`
-/

namespace A184379.P17694333102190157520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (A183234 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184379.P17694333102190157520

/-! ## A184379.P11027404574944682305

`record[A184386(A198455(n+1))]`
-/

namespace A184379.P11027404574944682305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (A198455 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184379.P11027404574944682305

/-!
# A184380: 1/12 the number of (n+2)X5 0..2 arrays with each 3X3 subblock containing three of each value.

The programs for A184380, there is no canonical definition to state claims against.
-/

/-! ## A184380.P13014194751382684336

`A184386(∑[n+2]+4)`
-/

namespace A184380.P13014194751382684336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A184380.P13014194751382684336

/-! ## A184380.P2704471039116102431

`record[A184386(n+4)/A105278(n+1)]`
-/

namespace A184380.P2704471039116102431
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A184386 (n + 4) : ℚ) / (A105278 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184380.P2704471039116102431

/-!
# A184381: 1/12 the number of (n+2)X6 0..2 arrays with each 3X3 subblock containing three of each value.

The programs for A184381, there is no canonical definition to state claims against.
-/

/-! ## A184381.P3506954997326052417

`A184386(∑[n+3]+7)`
-/

namespace A184381.P3506954997326052417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A184381.P3506954997326052417

/-!
# A184382: 1/12 the number of (n+2)X7 0..2 arrays with each 3X3 subblock containing three of each value.

The programs for A184382, there is no canonical definition to state claims against.
-/

/-! ## A184382.P5612865020934436611

`A184386(5+C(n+5, 2))`
-/

namespace A184382.P5612865020934436611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (5 + Nat.choose (n + 5) 2)

end

end A184382.P5612865020934436611

/-!
# A184383: 1/12 the number of (n+2)X8 0..2 arrays with each 3X3 subblock containing three of each value.

The programs for A184383, there is no canonical definition to state claims against.
-/

/-! ## A184383.P11034239196488985113

`A184386(A167499(n+4)+1)`
-/

namespace A184383.P11034239196488985113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (A167499 (n + 4) + 1).toNat

end

end A184383.P11034239196488985113

/-! ## A184383.P4558221936495217530

`A184386(A374007(n+1))`
-/

namespace A184383.P4558221936495217530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (A374007 (n + 1)).toNat

end

end A184383.P4558221936495217530

/-!
# A184384: 1/12 the number of (n+2)X9 0..2 arrays with each 3X3 subblock containing three of each value.

The programs for A184384, there is no canonical definition to state claims against.
-/

/-! ## A184384.P9475685036818837839

`A184386(A374008(n+1))`
-/

namespace A184384.P9475685036818837839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (A374008 (n + 1)).toNat

end

end A184384.P9475685036818837839

/-!
# A184385: 1/12 the number of (n+2)X10 0..2 arrays with each 3X3 subblock containing three of each value.

The programs for A184385, there is no canonical definition to state claims against.
-/

/-! ## A184385.P15946994394596950474

`A184386(A374009(n+1))`
-/

namespace A184385.P15946994394596950474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184386 (A374009 (n + 1)).toNat

end

end A184385.P15946994394596950474

/-!
# A184387: a(n) = sum of numbers from 1 to sigma(n), where sigma(n) = A000203(n).

The programs for A184387, the canonical program `A184387.P7123974566523732080` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184387 has offset 1).

The definition of A184387 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A184387.P15688581464239154707

`C(A000203(n+1)+1, 2)`
-/

namespace A184387.P15688581464239154707
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000203 (n + 1) + 1).toNat 2

end

end A184387.P15688581464239154707

namespace A184387

/-- `C(A000203(n+1)+1, 2)` -/
def P15688581464239154707.Spec : Prop :=
  ∀ n, (P15688581464239154707.a n : ℤ) = A184387 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15688581464239154707.correct : P15688581464239154707.Spec := by
  sequence_tactic Tactics.offset_window_closers [A184387] [A184387.P15688581464239154707.a, A184387.P7123974566523732080.a] []

end A184387

/-! ## A184387.P18309721483556939522

`A000203(n+1)*(A000203(n+1)+1)/2`
-/

namespace A184387.P18309721483556939522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) * (A000203 (n + 1) + 1) : ℚ) / 2

end

end A184387.P18309721483556939522

namespace A184387

/-- `A000203(n+1)*(A000203(n+1)+1)/2` -/
def P18309721483556939522.Spec : Prop :=
  ∀ n, P18309721483556939522.a n = (A184387 (n + 1) : ℚ)

end A184387

/-! ## A184387.P7123974566523732080

`A000217(A000203(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A184387

/-- `A000217(A000203(n+1))` -/
def P7123974566523732080.Spec : Prop :=
  ∀ n, P7123974566523732080.a n = A184387 (n + 1)

theorem P7123974566523732080.correct : P7123974566523732080.Spec := by
  intro n
  simp only [A184387, Nat.add_sub_cancel]

end A184387

/-! ## A184387.P4632574655661085565

`∑{#}[A000203(n+1)-1, #+1]`
-/

namespace A184387.P4632574655661085565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1)

end

end A184387.P4632574655661085565

namespace A184387

/-- `∑{#}[A000203(n+1)-1, #+1]` -/
def P4632574655661085565.Spec : Prop :=
  ∀ n, (P4632574655661085565.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P10738097772387626709

`C(1+∑{d}[1+n, #], 2)`
-/

namespace A184387.P10738097772387626709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + ∑ d ∈ Nat.divisors (f1 n), d) 2

end

end A184387.P10738097772387626709

namespace A184387

/-- `C(1+∑{d}[1+n, #], 2)` -/
def P10738097772387626709.Spec : Prop :=
  ∀ n, (P10738097772387626709.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P15632193964796476620

`∑{d}[1+n, #]*(∑{d}[1+n, #]+1)/2`
-/

namespace A184387.P15632193964796476620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ d ∈ Nat.divisors (f1 n), d) * (∑ d ∈ Nat.divisors (f2 n), d + 1) : ℕ) : ℚ) / 2

end

end A184387.P15632193964796476620

namespace A184387

/-- `∑{d}[1+n, #]*(∑{d}[1+n, #]+1)/2` -/
def P15632193964796476620.Spec : Prop :=
  ∀ n, P15632193964796476620.a n = (A184387 (n + 1) : ℚ)

end A184387

/-! ## A184387.P11038917197590203110

`C(A088580(n+1), 2)`
-/

namespace A184387.P11038917197590203110
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A088580 (n + 1)).toNat 2

end

end A184387.P11038917197590203110

namespace A184387

/-- `C(A088580(n+1), 2)` -/
def P11038917197590203110.Spec : Prop :=
  ∀ n, (P11038917197590203110.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P5953436137572628207

`floor(A258774(n+1)/2)`
-/

namespace A184387.P5953436137572628207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A258774 (n + 1) : ℚ) / 2⌋

end

end A184387.P5953436137572628207

namespace A184387

/-- `floor(A258774(n+1)/2)` -/
def P5953436137572628207.Spec : Prop :=
  ∀ n, P5953436137572628207.a n = A184387 (n + 1)

end A184387

/-! ## A184387.P15972384497977951167

`C(Δ[A160664(n)]+1, 2)`
-/

namespace A184387.P15972384497977951167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n + 1).toNat 2

end

end A184387.P15972384497977951167

namespace A184387

/-- `C(Δ[A160664(n)]+1, 2)` -/
def P15972384497977951167.Spec : Prop :=
  ∀ n, (P15972384497977951167.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P8134701978187626344

`A162462(n+1)+∑[n]`
-/

namespace A184387.P8134701978187626344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162462 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A184387.P8134701978187626344

namespace A184387

/-- `A162462(n+1)+∑[n]` -/
def P8134701978187626344.Spec : Prop :=
  ∀ n, P8134701978187626344.a n = A184387 (n + 1)

end A184387

/-! ## A184387.P15735772739743392923

`C(A039653(n+1)+2, 2)`
-/

namespace A184387.P15735772739743392923
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A039653 (n + 1) + 2).toNat 2

end

end A184387.P15735772739743392923

namespace A184387

/-- `C(A039653(n+1)+2, 2)` -/
def P15735772739743392923.Spec : Prop :=
  ∀ n, (P15735772739743392923.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P18030586384316722360

`C(A155085(n+1)-n, 2)`
-/

namespace A184387.P18030586384316722360
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A155085 (n + 1) - (n : ℤ)).toNat 2

end

end A184387.P18030586384316722360

namespace A184387

/-- `C(A155085(n+1)-n, 2)` -/
def P18030586384316722360.Spec : Prop :=
  ∀ n, (P18030586384316722360.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P12999849677989522395

`C(abs(A143348(n+1))+1, 2)`
-/

namespace A184387.P12999849677989522395
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (|A143348 (n + 1)| + 1).toNat 2

end

end A184387.P12999849677989522395

namespace A184387

/-- `C(abs(A143348(n+1))+1, 2)` -/
def P12999849677989522395.Spec : Prop :=
  ∀ n, (P12999849677989522395.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P16743378004359682766

`C(sqrt(A072861(n+1))+1, 2)`
-/

namespace A184387.P16743378004359682766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (A072861 (n + 1) : ℝ) + 1)).toNat 2

end

end A184387.P16743378004359682766

namespace A184387

/-- `C(sqrt(A072861(n+1))+1, 2)` -/
def P16743378004359682766.Spec : Prop :=
  ∀ n, (P16743378004359682766.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P16395874978639024617

`C(∑[A340793(n+1)]+1, 2)`
-/

namespace A184387.P16395874978639024617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat 2

end

end A184387.P16395874978639024617

namespace A184387

/-- `C(∑[A340793(n+1)]+1, 2)` -/
def P16395874978639024617.Spec : Prop :=
  ∀ n, (P16395874978639024617.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P1377525293237586123

`C(A245092(2*n+1)+1, 2)`
-/

namespace A184387.P1377525293237586123
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A245092 (2 * n + 1) + 1).toNat 2

end

end A184387.P1377525293237586123

namespace A184387

/-- `C(A245092(2*n+1)+1, 2)` -/
def P1377525293237586123.Spec : Prop :=
  ∀ n, (P1377525293237586123.a n : ℤ) = A184387 (n + 1)

end A184387

/-! ## A184387.P3696270862609172838

`A119616(n+1)+A007437(n+1)`
-/

namespace A184387.P3696270862609172838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119616 (n + 1) + A007437 (n + 1)

end

end A184387.P3696270862609172838

namespace A184387

/-- `A119616(n+1)+A007437(n+1)` -/
def P3696270862609172838.Spec : Prop :=
  ∀ n, P3696270862609172838.a n = A184387 (n + 1)

end A184387

/-! ## A184387.P9681719464597057905

`A162907(n+1)+A066446(n+1)`
-/

namespace A184387.P9681719464597057905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162907 (n + 1) + A066446 (n + 1)

end

end A184387.P9681719464597057905

namespace A184387

/-- `A162907(n+1)+A066446(n+1)` -/
def P9681719464597057905.Spec : Prop :=
  ∀ n, P9681719464597057905.a n = A184387 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9681719464597057905.correct : P9681719464597057905.Spec := by
  intro n
  simp only [A184387, Nat.add_sub_cancel, A184387.P9681719464597057905.a, A184387.P7123974566523732080.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000217, A000217.P10269402890581615239.a, A066446, A066446.P5739828571146208619.a, A162907, A162907.P12652388002457214541.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A184387

/-! ## A184387.P12724459258586842776

`A237290(n+1)+A237289(n+1)`
-/

namespace A184387.P12724459258586842776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237290 (n + 1) + A237289 (n + 1)

end

end A184387.P12724459258586842776

namespace A184387

/-- `A237290(n+1)+A237289(n+1)` -/
def P12724459258586842776.Spec : Prop :=
  ∀ n, P12724459258586842776.a n = A184387 (n + 1)

end A184387

/-! ## A184387.P6644089558677880507

`A067692(n+1)-A069153(n+1)`
-/

namespace A184387.P6644089558677880507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067692 (n + 1) - A069153 (n + 1)

end

end A184387.P6644089558677880507

namespace A184387

/-- `A067692(n+1)-A069153(n+1)` -/
def P6644089558677880507.Spec : Prop :=
  ∀ n, P6644089558677880507.a n = A184387 (n + 1)

end A184387

/-!
# A184388: a(n) = product of numbers from 1 to sigma(n), where sigma(n) = A000203(n).

The programs for A184388, the canonical program `A184388.P14157118067265196798` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184388 has offset 1).

The definition of A184388 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A184388.P14157118067265196798

`A000203(n+1)!`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A184388

/-- `A000203(n+1)!` -/
def P14157118067265196798.Spec : Prop :=
  ∀ n, (P14157118067265196798.a n : ℤ) = A184388 (n + 1)

theorem P14157118067265196798.correct : P14157118067265196798.Spec := by
  intro n
  simp only [A184388, Nat.add_sub_cancel]

end A184388

/-! ## A184388.P13394324429176477137

`A000142(A000203(n+1))`
-/

namespace A184388.P13394324429176477137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (A000203 (n + 1)).toNat

end

end A184388.P13394324429176477137

namespace A184388

/-- `A000142(A000203(n+1))` -/
def P13394324429176477137.Spec : Prop :=
  ∀ n, P13394324429176477137.a n = A184388 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13394324429176477137.correct : P13394324429176477137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A184388] [A184388.P13394324429176477137.a, A184388.P14157118067265196798.a] [A000142, A000142.P3272619076580183195.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A184388

/-! ## A184388.P5784375967235672161

`∑{d}[1+n, #]!`
-/

namespace A184388.P5784375967235672161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ d ∈ Nat.divisors (f1 n), d)

end

end A184388.P5784375967235672161

namespace A184388

/-- `∑{d}[1+n, #]!` -/
def P5784375967235672161.Spec : Prop :=
  ∀ n, (P5784375967235672161.a n : ℤ) = A184388 (n + 1)

end A184388

/-! ## A184388.P8438087426413265375

`log(∏{d}[n+1, exp(#)])!`
-/

namespace A184388.P8438087426413265375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.log (∏ d ∈ Nat.divisors (f1 n), Real.exp (d : ℝ)))).toNat

end

end A184388.P8438087426413265375

namespace A184388

/-- `log(∏{d}[n+1, exp(#)])!` -/
def P8438087426413265375.Spec : Prop :=
  ∀ n, (P8438087426413265375.a n : ℤ) = A184388 (n + 1)

end A184388

/-! ## A184388.P7718732305924746045

`val(∏{d}[n+1, 2^#], 2)!`
-/

namespace A184388.P7718732305924746045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (∏ d ∈ Nat.divisors (f1 n), 2 ^ d) 2)

end

end A184388.P7718732305924746045

namespace A184388

/-- `val(∏{d}[n+1, 2^#], 2)!` -/
def P7718732305924746045.Spec : Prop :=
  ∀ n, (P7718732305924746045.a n : ℤ) = A184388 (n + 1)

end A184388

/-!
# A184389: a(n) = Sum_{k=1..tau(n)} k, where tau is the number of divisors of n (A000005).

The programs for A184389, the canonical program `A184389.P1294751775581732822` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184389 has offset 1).

The definition of A184389 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[A000005(n+1)-1, #+1]` (program `A184389.P1294751775581732822`, by `A184389.P1294751775581732822.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A184389.P2614572615448908658

`∑{d}[n+1, A018892(#)]`
-/

namespace A184389.P2614572615448908658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A018892 d

end

end A184389.P2614572615448908658

namespace A184389

/-- `∑{d}[n+1, A018892(#)]` -/
def P2614572615448908658.Spec : Prop :=
  ∀ n, P2614572615448908658.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P1294751775581732822

`∑{#}[A000005(n+1)-1, #+1]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A184389

/-- `∑{#}[A000005(n+1)-1, #+1]` -/
def P1294751775581732822.Spec : Prop :=
  ∀ n, (P1294751775581732822.a n : ℤ) = A184389 (n + 1)

theorem P1294751775581732822.correct : P1294751775581732822.Spec := by
  intro n
  simp only [A184389, Nat.add_sub_cancel]

end A184389

/-! ## A184389.P17134985288461301427

`A000217(A000005(n+1))`
-/

namespace A184389.P17134985288461301427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A000005 (n + 1)).toNat

end

end A184389.P17134985288461301427

namespace A184389

/-- `A000217(A000005(n+1))` -/
def P17134985288461301427.Spec : Prop :=
  ∀ n, P17134985288461301427.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P17419074550141366098

`A066446(n+1)+A000005(n+1)`
-/

namespace A184389.P17419074550141366098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066446 (n + 1) + A000005 (n + 1)

end

end A184389.P17419074550141366098

namespace A184389

/-- `A066446(n+1)+A000005(n+1)` -/
def P17419074550141366098.Spec : Prop :=
  ∀ n, P17419074550141366098.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P17803919636009506253

`A337362(n+1)+A129308(n+1)`
-/

namespace A184389.P17803919636009506253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337362 (n + 1) + A129308 (n + 1)

end

end A184389.P17803919636009506253

namespace A184389

/-- `A337362(n+1)+A129308(n+1)` -/
def P17803919636009506253.Spec : Prop :=
  ∀ n, P17803919636009506253.a n = A184389 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17803919636009506253.correct : P17803919636009506253.Spec := by
  intro n
  simp only [A184389, Nat.add_sub_cancel, A184389.P17803919636009506253.a, A184389.P1294751775581732822.f1, A184389.P1294751775581732822.a, A000005, A000005.P16091521709108585461.a, A129308, A129308.P17478066813720494724.f1, A129308.P17478066813720494724.a, A337362, A337362.P16917080066168618758.a, A005369, A005369.P10796159359873341658.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A184389

/-! ## A184389.P15968280421909308908

`A035116(n+1)-A066446(n+1)`
-/

namespace A184389.P15968280421909308908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035116 (n + 1) - A066446 (n + 1)

end

end A184389.P15968280421909308908

namespace A184389

/-- `A035116(n+1)-A066446(n+1)` -/
def P15968280421909308908.Spec : Prop :=
  ∀ n, P15968280421909308908.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P6293864007630546222

`1/2*A000005(n+1)*(A000005(n+1)+1)`
-/

namespace A184389.P6293864007630546222
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A000005 (n + 1) : ℚ) * (A000005 (n + 1) + 1 : ℚ)

end

end A184389.P6293864007630546222

namespace A184389

/-- `1/2*A000005(n+1)*(A000005(n+1)+1)` -/
def P6293864007630546222.Spec : Prop :=
  ∀ n, P6293864007630546222.a n = (A184389 (n + 1) : ℚ)

end A184389

/-! ## A184389.P15908092496046580064

`∑{d}[n+1, A135539(C(n+1, 2)+#)]`
-/

namespace A184389.P15908092496046580064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A135539 (Nat.choose (n + 1) 2 + d)

end

end A184389.P15908092496046580064

namespace A184389

/-- `∑{d}[n+1, A135539(C(n+1, 2)+#)]` -/
def P15908092496046580064.Spec : Prop :=
  ∀ n, P15908092496046580064.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P10674450358455050095

`C(A334954(n+1), 2)`
-/

namespace A184389.P10674450358455050095
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A334954 (n + 1)).toNat 2

end

end A184389.P10674450358455050095

namespace A184389

/-- `C(A334954(n+1), 2)` -/
def P10674450358455050095.Spec : Prop :=
  ∀ n, (P10674450358455050095.a n : ℤ) = A184389 (n + 1)

end A184389

/-! ## A184389.P7481416741593499885

`C(Δ[A006218(n)]+1, 2)`
-/

namespace A184389.P7481416741593499885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n + 1).toNat 2

end

end A184389.P7481416741593499885

namespace A184389

/-- `C(Δ[A006218(n)]+1, 2)` -/
def P7481416741593499885.Spec : Prop :=
  ∀ n, (P7481416741593499885.a n : ℤ) = A184389 (n + 1)

end A184389

/-! ## A184389.P12851544607475298601

`C(Δ[A054519(n)]+1, 2)`
-/

namespace A184389.P12851544607475298601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n + 1).toNat 2

end

end A184389.P12851544607475298601

namespace A184389

/-- `C(Δ[A054519(n)]+1, 2)` -/
def P12851544607475298601.Spec : Prop :=
  ∀ n, (P12851544607475298601.a n : ℤ) = A184389 (n + 1)

end A184389

/-! ## A184389.P4310166665020192426

`C(A000005(n+1)+1, 2)`
-/

namespace A184389.P4310166665020192426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000005 (n + 1) + 1).toNat 2

end

end A184389.P4310166665020192426

namespace A184389

/-- `C(A000005(n+1)+1, 2)` -/
def P4310166665020192426.Spec : Prop :=
  ∀ n, (P4310166665020192426.a n : ℤ) = A184389 (n + 1)

end A184389

/-! ## A184389.P17490716919494544357

`C(A032741(n+1)+2, 2)`
-/

namespace A184389.P17490716919494544357
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A032741 (n + 1) + 2).toNat 2

end

end A184389.P17490716919494544357

namespace A184389

/-- `C(A032741(n+1)+2, 2)` -/
def P17490716919494544357.Spec : Prop :=
  ∀ n, (P17490716919494544357.a n : ℤ) = A184389 (n + 1)

end A184389

/-! ## A184389.P17739827612960632199

`A000217(Δ[A006218(n)])`
-/

namespace A184389.P17739827612960632199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (f1 (n + 1) - f1 n).toNat

end

end A184389.P17739827612960632199

namespace A184389

/-- `A000217(Δ[A006218(n)])` -/
def P17739827612960632199.Spec : Prop :=
  ∀ n, P17739827612960632199.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P9325530619698489345

`A037458(A035116(n+1))`
-/

namespace A184389.P9325530619698489345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037458 (A035116 (n + 1)).toNat

end

end A184389.P9325530619698489345

namespace A184389

/-- `A037458(A035116(n+1))` -/
def P9325530619698489345.Spec : Prop :=
  ∀ n, P9325530619698489345.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P12327914077835012107

`A008805(A086369(n+1))`
-/

namespace A184389.P12327914077835012107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 (A086369 (n + 1)).toNat

end

end A184389.P12327914077835012107

namespace A184389

/-- `A008805(A086369(n+1))` -/
def P12327914077835012107.Spec : Prop :=
  ∀ n, P12327914077835012107.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P13686831827851261555

`A075303(A062011(n+1))`
-/

namespace A184389.P13686831827851261555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075303 (A062011 (n + 1)).toNat

end

end A184389.P13686831827851261555

namespace A184389

/-- `A075303(A062011(n+1))` -/
def P13686831827851261555.Spec : Prop :=
  ∀ n, P13686831827851261555.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P17349590151444081116

`A080036(A066446(n+1))`
-/

namespace A184389.P17349590151444081116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080036 (A066446 (n + 1)).toNat

end

end A184389.P17349590151444081116

namespace A184389

/-- `A080036(A066446(n+1))` -/
def P17349590151444081116.Spec : Prop :=
  ∀ n, P17349590151444081116.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P17297815065276209971

`A061727(A114003(n+1))`
-/

namespace A184389.P17297815065276209971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061727 (A114003 (n + 1)).toNat

end

end A184389.P17297815065276209971

namespace A184389

/-- `A061727(A114003(n+1))` -/
def P17297815065276209971.Spec : Prop :=
  ∀ n, P17297815065276209971.a n = A184389 (n + 1)

end A184389

/-! ## A184389.P9007691354849352988

`A154028(A131089(n+1))`
-/

namespace A184389.P9007691354849352988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154028 (A131089 (n + 1)).toNat

end

end A184389.P9007691354849352988

namespace A184389

/-- `A154028(A131089(n+1))` -/
def P9007691354849352988.Spec : Prop :=
  ∀ n, P9007691354849352988.a n = A184389 (n + 1)

end A184389

/-!
# A184390: a(n) = sum of numbers from 1 to pi(n), where pi(n) = A007955(n).

The programs for A184390, the canonical program `A184390.P5275387814831515097` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184390 has offset 1).

The definition of A184390 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A184390.P17153447489482498474

`1/2*A007955(n+1)*(A007955(n+1)+1)`
-/

namespace A184390.P17153447489482498474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A007955 (n + 1) : ℚ) * (A007955 (n + 1) + 1 : ℚ)

end

end A184390.P17153447489482498474

namespace A184390

/-- `1/2*A007955(n+1)*(A007955(n+1)+1)` -/
def P17153447489482498474.Spec : Prop :=
  ∀ n, P17153447489482498474.a n = (A184390 (n + 1) : ℚ)

end A184390

/-! ## A184390.P5275387814831515097

`A000217(A007955(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A184390

/-- `A000217(A007955(n+1))` -/
def P5275387814831515097.Spec : Prop :=
  ∀ n, P5275387814831515097.a n = A184390 (n + 1)

theorem P5275387814831515097.correct : P5275387814831515097.Spec := by
  intro n
  simp only [A184390, Nat.add_sub_cancel]

end A184390

/-! ## A184390.P14944102465829721766

`C(1+∏{d}[1+n, #], 2)`
-/

namespace A184390.P14944102465829721766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + ∏ d ∈ Nat.divisors (f1 n), d) 2

end

end A184390.P14944102465829721766

namespace A184390

/-- `C(1+∏{d}[1+n, #], 2)` -/
def P14944102465829721766.Spec : Prop :=
  ∀ n, (P14944102465829721766.a n : ℤ) = A184390 (n + 1)

end A184390

/-! ## A184390.P413331821426688602

`C(exp(∑{d}[n+1, log(#)])+1, 2)`
-/

namespace A184390.P413331821426688602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (Real.exp (∑ d ∈ Nat.divisors (f1 n), Real.log (d : ℝ)) + 1)).toNat 2

end

end A184390.P413331821426688602

namespace A184390

/-- `C(exp(∑{d}[n+1, log(#)])+1, 2)` -/
def P413331821426688602.Spec : Prop :=
  ∀ n, (P413331821426688602.a n : ℤ) = A184390 (n + 1)

end A184390

/-! ## A184390.P16776884025427358326

`(∏{d}[n+1, #²]+∏{d}[n+1, #])/2`
-/

namespace A184390.P16776884025427358326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ d ∈ Nat.divisors (f1 n), d ^ 2 + ∏ d ∈ Nat.divisors (f2 n), d : ℕ) : ℚ) / 2

end

end A184390.P16776884025427358326

namespace A184390

/-- `(∏{d}[n+1, #²]+∏{d}[n+1, #])/2` -/
def P16776884025427358326.Spec : Prop :=
  ∀ n, P16776884025427358326.a n = (A184390 (n + 1) : ℚ)

end A184390

/-! ## A184390.P338289389963395294

`(∏{d}[1+n, #]+1)/2*∏{d}[1+n, #]`
-/

namespace A184390.P338289389963395294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ d ∈ Nat.divisors (f1 n), d + 1 : ℕ) : ℚ) / 2 * ((∏ d ∈ Nat.divisors (f2 n), d : ℕ) : ℚ)

end

end A184390.P338289389963395294

namespace A184390

/-- `(∏{d}[1+n, #]+1)/2*∏{d}[1+n, #]` -/
def P338289389963395294.Spec : Prop :=
  ∀ n, P338289389963395294.a n = (A184390 (n + 1) : ℚ)

end A184390

/-! ## A184390.P5078280389028724328

`C(sqrt(n+1)^∏{e}[n+1, #+1]+1, 2)`
-/

namespace A184390.P5078280389028724328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ) ^ (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) + 1)).toNat 2

end

end A184390.P5078280389028724328

namespace A184390

/-- `C(sqrt(n+1)^∏{e}[n+1, #+1]+1, 2)` -/
def P5078280389028724328.Spec : Prop :=
  ∀ n, (P5078280389028724328.a n : ℤ) = A184390 (n + 1)

end A184390

/-! ## A184390.P2036380383749759873

`C(1+A007955(n+1), 2)`
-/

namespace A184390.P2036380383749759873
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A007955 (n + 1)).toNat 2

end

end A184390.P2036380383749759873

namespace A184390

/-- `C(1+A007955(n+1), 2)` -/
def P2036380383749759873.Spec : Prop :=
  ∀ n, (P2036380383749759873.a n : ℤ) = A184390 (n + 1)

end A184390

/-! ## A184390.P12950002266660763957

`C((n+1)*A007956(n+1)+1, 2)`
-/

namespace A184390.P12950002266660763957
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 1 : ℤ) * A007956 (n + 1) + 1).toNat 2

end

end A184390.P12950002266660763957

namespace A184390

/-- `C((n+1)*A007956(n+1)+1, 2)` -/
def P12950002266660763957.Spec : Prop :=
  ∀ n, (P12950002266660763957.a n : ℤ) = A184390 (n + 1)

end A184390

/-! ## A184390.P17834898645417076769

`C((n+1)^(Δ[A006218(n)]/2)+1, 2)`
-/

namespace A184390.P17834898645417076769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℝ) ^ ((f1 (n + 1) - f1 n : ℚ) / 2 : ℝ) + 1)).toNat 2

end

end A184390.P17834898645417076769

namespace A184390

/-- `C((n+1)^(Δ[A006218(n)]/2)+1, 2)` -/
def P17834898645417076769.Spec : Prop :=
  ∀ n, (P17834898645417076769.a n : ℤ) = A184390 (n + 1)

end A184390

/-! ## A184390.P4442437901549491216

`C((n+1)^(A000005(n+1)/2)+1, 2)`
-/

namespace A184390.P4442437901549491216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((n + 1 : ℝ) ^ ((A000005 (n + 1) : ℚ) / 2 : ℝ) + 1)).toNat 2

end

end A184390.P4442437901549491216

namespace A184390

/-- `C((n+1)^(A000005(n+1)/2)+1, 2)` -/
def P4442437901549491216.Spec : Prop :=
  ∀ n, (P4442437901549491216.a n : ℤ) = A184390 (n + 1)

end A184390

/-! ## A184390.P14848502981228618268

`(A062758(n+1)+A007955(n+1))/2`
-/

namespace A184390.P14848502981228618268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062758 (n + 1) + A007955 (n + 1) : ℚ) / 2

end

end A184390.P14848502981228618268

namespace A184390

/-- `(A062758(n+1)+A007955(n+1))/2` -/
def P14848502981228618268.Spec : Prop :=
  ∀ n, P14848502981228618268.a n = (A184390 (n + 1) : ℚ)

end A184390

/-!
# A184391: a(n) = product of numbers from 1 to A007955(n).

The programs for A184391, the canonical program `A184391.P2181629435017711796` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A184391 has offset 1).

The definition of A184391 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A184391.P2181629435017711796

`A007955(n+1)!`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A184391

/-- `A007955(n+1)!` -/
def P2181629435017711796.Spec : Prop :=
  ∀ n, (P2181629435017711796.a n : ℤ) = A184391 (n + 1)

theorem P2181629435017711796.correct : P2181629435017711796.Spec := by
  intro n
  simp only [A184391, Nat.add_sub_cancel]

end A184391

/-! ## A184391.P9540323790051290205

`∏{d}[n+1, #]!`
-/

namespace A184391.P9540323790051290205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∏ d ∈ Nat.divisors (f1 n), d)

end

end A184391.P9540323790051290205

namespace A184391

/-- `∏{d}[n+1, #]!` -/
def P9540323790051290205.Spec : Prop :=
  ∀ n, (P9540323790051290205.a n : ℤ) = A184391 (n + 1)

end A184391

/-! ## A184391.P7469061426059179024

`exp(∑{d}[n+1, log(#)])!`
-/

namespace A184391.P7469061426059179024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.exp (∑ d ∈ Nat.divisors (f1 n), Real.log (d : ℝ)))).toNat

end

end A184391.P7469061426059179024

namespace A184391

/-- `exp(∑{d}[n+1, log(#)])!` -/
def P7469061426059179024.Spec : Prop :=
  ∀ n, (P7469061426059179024.a n : ℤ) = A184391 (n + 1)

end A184391

/-! ## A184391.P1174226522695011856

`A184392(n+1)!`
-/

namespace A184391.P1174226522695011856
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A184392 (n + 1)).toNat

end

end A184391.P1174226522695011856

namespace A184391

/-- `A184392(n+1)!` -/
def P1174226522695011856.Spec : Prop :=
  ∀ n, (P1174226522695011856.a n : ℤ) = A184391 (n + 1)

end A184391

/-! ## A184391.P10021776827180871762

`sqrt((n+1)^A000005(n+1))!`
-/

namespace A184391.P10021776827180871762
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt ((n + 1 : ℚ) ^ (A000005 (n + 1) : ℤ) : ℝ))).toNat

end

end A184391.P10021776827180871762

namespace A184391

/-- `sqrt((n+1)^A000005(n+1))!` -/
def P10021776827180871762.Spec : Prop :=
  ∀ n, (P10021776827180871762.a n : ℤ) = A184391 (n + 1)

end A184391

/-!
# A184392: a(n) is the product of palindromic divisors of n.

The programs for A184392, there is no canonical definition to state claims against.
-/

/-! ## A184392.P12919012033637410537

`A007955(n+1)/A179937(n+1)`
-/

namespace A184392.P12919012033637410537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A179937 (n + 1) : ℚ)

end

end A184392.P12919012033637410537

/-! ## A184392.P18314086194638459284

`(n+1)*A007956(n+1)/A179937(n+1)`
-/

namespace A184392.P18314086194638459284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A007956 (n + 1) : ℚ) / (A179937 (n + 1) : ℚ))

end

end A184392.P18314086194638459284

/-! ## A184392.P7395270656883774468

`sqrt(n+1)^Δ[A006218(n)]/A179937(n+1)`
-/

namespace A184392.P7395270656883774468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ) ^ (f1 (n + 1) - f1 n : ℤ) / (A179937 (n + 1) : ℝ)

end

end A184392.P7395270656883774468

/-! ## A184392.P17639601639454478357

`sqrt(n+1)^A000005(n+1)/A179937(n+1)`
-/

namespace A184392.P17639601639454478357
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ) ^ (A000005 (n + 1) : ℤ) / (A179937 (n + 1) : ℝ)

end

end A184392.P17639601639454478357

/-! ## A184392.P823676519020350936

`ceil(A338576(n+1)/(n+1))/A179937(n+1)`
-/

namespace A184392.P823676519020350936
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(A338576 (n + 1) : ℚ) / (n + 1 : ℚ)⌉ : ℚ) / (A179937 (n + 1) : ℚ)

end

end A184392.P823676519020350936

/-! ## A184392.P1842955502333810394

`A007947(n+1)*A087652(n+1)/A179937(n+1)`
-/

namespace A184392.P1842955502333810394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) * A087652 (n + 1) : ℚ) / (A179937 (n + 1) : ℚ)

end

end A184392.P1842955502333810394

/-! ## A184392.P1660771079826274256

`A183091(n+1)/A179937(n+1)*A183092(n+1)`
-/

namespace A184392.P1660771079826274256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183091 (n + 1) : ℚ) / (A179937 (n + 1) : ℚ) * (A183092 (n + 1) : ℚ)

end

end A184392.P1660771079826274256

/-! ## A184392.P18342945192227503952

`A183102(n+1)/A179937(n+1)*A183103(n+1)`
-/

namespace A184392.P18342945192227503952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183102 (n + 1) : ℚ) / (A179937 (n + 1) : ℚ) * (A183103 (n + 1) : ℚ)

end

end A184392.P18342945192227503952

/-! ## A184392.P3709111637663583116

`A183104(n+1)/A179937(n+1)*A183105(n+1)`
-/

namespace A184392.P3709111637663583116
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183104 (n + 1) : ℚ) / (A179937 (n + 1) : ℚ) * (A183105 (n + 1) : ℚ)

end

end A184392.P3709111637663583116

/-! ## A184392.P7204533083147520423

`sqrt(A062758(n+1))/A179937(n+1)`
-/

namespace A184392.P7204533083147520423
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062758 (n + 1) : ℝ) / (A179937 (n + 1) : ℝ)

end

end A184392.P7204533083147520423

/-!
# A184393: The smallest number m such that sigma(m) = A007368(n), where A007368(n) = the smallest k such that sigma(x) = k has exactly n solutions.

The programs for A184393, there is no canonical definition to state claims against.
-/

/-! ## A184393.P5220892078678187002

`A201915(∑[n]+1)`
-/

namespace A184393.P5220892078678187002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201915 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A184393.P5220892078678187002

/-! ## A184393.P15711526135570022681

`A167485(A007368(n+1))`
-/

namespace A184393.P15711526135570022681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167485 (A007368 (n + 1)).toNat

end

end A184393.P15711526135570022681

/-! ## A184393.P3914374438538662253

`A275987(A184394(n+1))`
-/

namespace A184393.P3914374438538662253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275987 (A184394 (n + 1)).toNat

end

end A184393.P3914374438538662253

/-! ## A184393.P1408663389944155602

`A051444(A007368(n+1))`
-/

namespace A184393.P1408663389944155602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051444 (A007368 (n + 1)).toNat

end

end A184393.P1408663389944155602

/-!
# A184394: The largest number m such that sigma(m) = A007368(n), where A007368(n) = the smallest k such that sigma(x) = k has exactly n solutions.

The programs for A184394, there is no canonical definition to state claims against.
-/

/-! ## A184394.P11070505733842130518

`A201915(∑[1+n])`
-/

namespace A184394.P11070505733842130518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201915 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A184394.P11070505733842130518

/-! ## A184394.P16304298547659870407

`A325651(A184393(n+1))`
-/

namespace A184394.P16304298547659870407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325651 (A184393 (n + 1)).toNat

end

end A184394.P16304298547659870407

/-! ## A184394.P10152553030900570482

`A319068(A007368(n+1))`
-/

namespace A184394.P10152553030900570482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319068 (A007368 (n + 1)).toNat

end

end A184394.P10152553030900570482

/-! ## A184394.P10491459681681854072

`A057637(A007368(n+1))`
-/

namespace A184394.P10491459681681854072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057637 (A007368 (n + 1)).toNat

end

end A184394.P10491459681681854072

/-!
# A184395: a(n) = number of distinct values obtained when sigma is applied to the divisors of n.

The programs for A184395, there is no canonical definition to state claims against.
-/

/-! ## A184395.P12333157954609249239

`A000203(n+1)-A184396(n+1)`
-/

namespace A184395.P12333157954609249239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A184396 (n + 1)

end

end A184395.P12333157954609249239

/-! ## A184395.P5565112834549655164

`Δ[A160664(n)]-A184396(n+1)`
-/

namespace A184395.P5565112834549655164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A184396 (n + 1)

end

end A184395.P5565112834549655164

/-! ## A184395.P4170410562636389170

`A088580(n+1)-1-A184396(n+1)`
-/

namespace A184395.P4170410562636389170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - 1 - A184396 (n + 1)

end

end A184395.P4170410562636389170

/-! ## A184395.P17396451470708026985

`A001065(n+1)+1+n-A184396(n+1)`
-/

namespace A184395.P17396451470708026985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + 1 + (n : ℤ) - A184396 (n + 1)

end

end A184395.P17396451470708026985

/-! ## A184395.P17293609890216721338

`A155085(n+1)-(n+1)-A184396(n+1)`
-/

namespace A184395.P17293609890216721338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - (n + 1 : ℤ) - A184396 (n + 1)

end

end A184395.P17293609890216721338

/-! ## A184395.P14556772032957257325

`A064987(n+1)/(n+1)-A184396(n+1)`
-/

namespace A184395.P14556772032957257325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064987 (n + 1) : ℚ) / (n + 1 : ℚ) - (A184396 (n + 1) : ℚ)

end

end A184395.P14556772032957257325

/-! ## A184395.P14628717566335099942

`2*(n+1)-A033879(n+1)-A184396(n+1)`
-/

namespace A184395.P14628717566335099942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A033879 (n + 1) - A184396 (n + 1)

end

end A184395.P14628717566335099942

/-! ## A184395.P6522142839692592610

`A245092(A005408(n))-A184396(n+1)`
-/

namespace A184395.P6522142839692592610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A005408 n).toNat - A184396 (n + 1)

end

end A184395.P6522142839692592610

/-! ## A184395.P16079125206741482671

`A000005(n+1)+A065608(n+1)-A184396(n+1)`
-/

namespace A184395.P16079125206741482671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A065608 (n + 1) - A184396 (n + 1))

end

end A184395.P16079125206741482671

/-! ## A184395.P11087812468845149610

`A082052(n+1)+A050449(n+1)-A184396(n+1)`
-/

namespace A184395.P11087812468845149610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082052 (n + 1) + A050449 (n + 1) - A184396 (n + 1)

end

end A184395.P11087812468845149610

/-! ## A184395.P12755624312778523523

`A038040(n+1)-(A184396(n+1)+A094471(n+1))`
-/

namespace A184395.P12755624312778523523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038040 (n + 1) - (A184396 (n + 1) + A094471 (n + 1))

end

end A184395.P12755624312778523523

/-! ## A184395.P1365708544456216004

`A070039(n+1)+A070038(n+1)-A184396(n+1)`
-/

namespace A184395.P1365708544456216004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070039 (n + 1) + A070038 (n + 1) - A184396 (n + 1)

end

end A184395.P1365708544456216004

/-! ## A184395.P12282217475418402248

`A146076(n+1)+A000593(n+1)-A184396(n+1)`
-/

namespace A184395.P12282217475418402248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146076 (n + 1) + A000593 (n + 1) - A184396 (n + 1)

end

end A184395.P12282217475418402248

/-! ## A184395.P11022813602270850095

`A162296(n+1)+A048250(n+1)-A184396(n+1)`
-/

namespace A184395.P11022813602270850095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162296 (n + 1) + A048250 (n + 1) - A184396 (n + 1)

end

end A184395.P11022813602270850095

/-! ## A184395.P4164504588284753475

`A000720(A067161(n+1))-A184396(n+1)`
-/

namespace A184395.P4164504588284753475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A067161 (n + 1)).toNat - A184396 (n + 1)

end

end A184395.P4164504588284753475

/-! ## A184395.P13630138515096592651

`A008619(A002659(n+1))-A184396(n+1)`
-/

namespace A184395.P13630138515096592651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A002659 (n + 1)).toNat - A184396 (n + 1)

end

end A184395.P13630138515096592651

/-!
# A184396: a(n) = number of numbers k <= sigma(n) such that k is not equal to sigma(d) for any divisor d of n, where sigma = A000203.

The programs for A184396, there is no canonical definition to state claims against.
-/

/-! ## A184396.P15213366038796434168

`A000203(n+1)-A184395(n+1)`
-/

namespace A184396.P15213366038796434168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A184395 (n + 1)

end

end A184396.P15213366038796434168

/-! ## A184396.P2646380067718997154

`∑{d}[n+1, #]-A184395(n+1)`
-/

namespace A184396.P2646380067718997154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A184395 (n + 1)

end

end A184396.P2646380067718997154

/-! ## A184396.P13314575154523163816

`Δ[A160664(n)]-A184395(n+1)`
-/

namespace A184396.P13314575154523163816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A184395 (n + 1)

end

end A184396.P13314575154523163816

/-! ## A184396.P2485324280286604587

`abs(Δ[A330725(n)])-A184395(n+1)`
-/

namespace A184396.P2485324280286604587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| - A184395 (n + 1)

end

end A184396.P2485324280286604587

/-! ## A184396.P5688090202083000929

`abs(A143348(n+1))-A184395(n+1)`
-/

namespace A184396.P5688090202083000929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A143348 (n + 1)| - A184395 (n + 1)

end

end A184396.P5688090202083000929

/-! ## A184396.P12878263423042594119

`A039653(n+1)+1-A184395(n+1)`
-/

namespace A184396.P12878263423042594119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 (n + 1) + 1 - A184395 (n + 1)

end

end A184396.P12878263423042594119

/-! ## A184396.P6251550382838309667

`A088580(n+1)-1-A184395(n+1)`
-/

namespace A184396.P6251550382838309667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - 1 - A184395 (n + 1)

end

end A184396.P6251550382838309667

/-! ## A184396.P6055518741427634690

`A001065(n+1)+1+n-A184395(n+1)`
-/

namespace A184396.P6055518741427634690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + 1 + (n : ℤ) - A184395 (n + 1)

end

end A184396.P6055518741427634690

/-! ## A184396.P10676255851442803085

`A064987(n+1)/(n+1)-A184395(n+1)`
-/

namespace A184396.P10676255851442803085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064987 (n + 1) : ℚ) / (n + 1 : ℚ) - (A184395 (n + 1) : ℚ)

end

end A184396.P10676255851442803085

/-! ## A184396.P14294510283736904712

`2*(n+1)-A033879(n+1)-A184395(n+1)`
-/

namespace A184396.P14294510283736904712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A033879 (n + 1) - A184395 (n + 1)

end

end A184396.P14294510283736904712

/-! ## A184396.P3038184491486935046

`A000005(n+1)+A065608(n+1)-A184395(n+1)`
-/

namespace A184396.P3038184491486935046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A065608 (n + 1) - A184395 (n + 1))

end

end A184396.P3038184491486935046

/-! ## A184396.P7821598309974719195

`A082052(n+1)+A050449(n+1)-A184395(n+1)`
-/

namespace A184396.P7821598309974719195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082052 (n + 1) + A050449 (n + 1) - A184395 (n + 1)

end

end A184396.P7821598309974719195

/-! ## A184396.P7002883207432668427

`A070039(n+1)+A070038(n+1)-A184395(n+1)`
-/

namespace A184396.P7002883207432668427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070039 (n + 1) + A070038 (n + 1) - A184395 (n + 1)

end

end A184396.P7002883207432668427

/-! ## A184396.P1651362984595256885

`A146076(n+1)+A000593(n+1)-A184395(n+1)`
-/

namespace A184396.P1651362984595256885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146076 (n + 1) + A000593 (n + 1) - A184395 (n + 1)

end

end A184396.P1651362984595256885

/-! ## A184396.P9287687696710801823

`A117004(n+1)+A079667(n+1)-A184395(n+1)`
-/

namespace A184396.P9287687696710801823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117004 (n + 1) + A079667 (n + 1) - A184395 (n + 1)

end

end A184396.P9287687696710801823

/-! ## A184396.P5619571259588328921

`A178637(n+1)+A023889(n+1)-A184395(n+1)`
-/

namespace A184396.P5619571259588328921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178637 (n + 1) + A023889 (n + 1) - A184395 (n + 1)

end

end A184396.P5619571259588328921

/-! ## A184396.P17409536513238085182

`A162296(n+1)+A048250(n+1)-A184395(n+1)`
-/

namespace A184396.P17409536513238085182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162296 (n + 1) + A048250 (n + 1) - A184395 (n + 1)

end

end A184396.P17409536513238085182

/-! ## A184396.P10179385352576127999

`A246425(A002659(n+1))-A184395(n+1)`
-/

namespace A184396.P10179385352576127999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246425 (A002659 (n + 1)).toNat - A184395 (n + 1)

end

end A184396.P10179385352576127999

/-! ## A184396.P9195860471199725108

`A065608(n+1)+A010051(A295160(A222438(n+1)))`
-/

namespace A184396.P9195860471199725108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065608 (n + 1) + A010051 (A295160 (A222438 (n + 1)).toNat).toNat

end

end A184396.P9195860471199725108

/-!
# A184397: Ranks of (odd i)+j*r, when all i+j*r are ranked; r=sqrt(2), i>=0, j>=0. Complement of A184398.

The programs for A184397, there is no canonical definition to state claims against.
-/

/-! ## A184397.P10456193200054419799

`eq[0, A007336(n+1)%2]+1`
-/

namespace A184397.P10456193200054419799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007336 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184397.P10456193200054419799

/-! ## A184397.P7509238677597394983

`lt[0, A025648(n+1)%2]+1`
-/

namespace A184397.P7509238677597394983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025648 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A184397.P7509238677597394983

/-! ## A184397.P1707915928528046234

`eq[1, A025648(n+2)%2]+2`
-/

namespace A184397.P1707915928528046234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025648 (n + 2)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A184397.P1707915928528046234

/-! ## A184397.P3897292579955875496

`eq[1, A025648(A028310(n))%2]`
-/

namespace A184397.P3897292579955875496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025648 (A028310 n).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A184397.P3897292579955875496

/-! ## A184397.P13411072710983212305

`eq[1, A000035(A025648(n+1))]+1`
-/

namespace A184397.P13411072710983212305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A025648 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184397.P13411072710983212305

/-! ## A184397.P684350929609376956

`lt[A134967(A007336(n+1)), 0]+1`
-/

namespace A184397.P684350929609376956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134967 (A007336 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A184397.P684350929609376956

/-! ## A184397.P18278923624329504945

`∪[A184399(n+1), A184400(n+1)]`
-/

namespace A184397.P18278923624329504945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A184397.P18278923624329504945

/-! ## A184397.P2073030751408952154

`eq[1, A266303(A007336(n+1)²)]+1`
-/

namespace A184397.P2073030751408952154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266303 (A007336 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184397.P2073030751408952154

/-! ## A184397.P14594731818695690514

`eq[2, A020639(A025648(n+1)+1)]+1`
-/

namespace A184397.P14594731818695690514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A025648 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184397.P14594731818695690514

/-!
# A184398: Ranks of (even i)+j*r, when all i+j*r are ranked; r=sqrt(2), i>=0, j>=0. Complement of A184397.

The programs for A184398, there is no canonical definition to state claims against.
-/

/-! ## A184398.P12385690512607606198

`comp[A184397(n+1)-1]+1`
-/

namespace A184398.P12385690512607606198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184397 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A184398.P12385690512607606198

/-! ## A184398.P3771031849477157382

`eq[0, A025648(n+1)%2]+1`
-/

namespace A184398.P3771031849477157382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025648 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184398.P3771031849477157382

/-! ## A184398.P6966206212597451922

`eq[1, A007336(n+1)%2]+1`
-/

namespace A184398.P6966206212597451922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007336 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184398.P6966206212597451922

/-! ## A184398.P10002099669938635860

`record[A015343(A025648(n+1))+n]`
-/

namespace A184398.P10002099669938635860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015343 (A025648 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184398.P10002099669938635860

/-! ## A184398.P16407632584269193479

`record[n-A015343(A007336(n+1))]`
-/

namespace A184398.P16407632584269193479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A015343 (A007336 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184398.P16407632584269193479

/-! ## A184398.P15282896626179733700

`eq[0, A025648(A000038(n)+n)%2]`
-/

namespace A184398.P15282896626179733700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025648 (A000038 n + (n : ℤ)).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A184398.P15282896626179733700

/-! ## A184398.P4701944646407478748

`∪[A184401(n+1), A184402(n+1)]`
-/

namespace A184398.P4701944646407478748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A184398.P4701944646407478748

/-! ## A184398.P6760033633703407668

`eq[1, A040341(A025648(n+1)+1)]+1`
-/

namespace A184398.P6760033633703407668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040341 (A025648 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A184398.P6760033633703407668

/-! ## A184398.P16242277006806396363

`record[A000027(n+1)/A028920(A025648(n+1))]`
-/

namespace A184398.P16242277006806396363
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A028920 (A025648 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184398.P16242277006806396363

/-!
# A184399: Ranks of (odd i)+(odd j)*r, when all i+j*r are ranked; r=sqrt(2), i>=0, j>=0.

The programs for A184399, there is no canonical definition to state claims against.
-/

/-! ## A184399.P3091039311488280805

`1-A184402(n+1)+A184401(n+1)+A184400(n+1)`
-/

namespace A184399.P3091039311488280805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A184402 (n + 1) + (A184401 (n + 1) + A184400 (n + 1))

end

end A184399.P3091039311488280805

/-! ## A184399.P6358295725318091942

`A184397(A184397(1+n))`
-/

namespace A184399.P6358295725318091942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184397 (A184397 (1 + n)).toNat

end

end A184399.P6358295725318091942

/-! ## A184399.P10881779460203397380

`record[A184397(A184397(A020986(n)))]`
-/

namespace A184399.P10881779460203397380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184397 (A184397 (A020986 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184399.P10881779460203397380

/-! ## A184399.P12236969152469161654

`record[A184397(A184397(A028920(n)))]`
-/

namespace A184399.P12236969152469161654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184397 (A184397 (A028920 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184399.P12236969152469161654

/-! ## A184399.P14432519015291350231

`record[A184397(A184397(A065648(n)))]`
-/

namespace A184399.P14432519015291350231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184397 (A184397 (A065648 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A184399.P14432519015291350231

