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
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A079200: Number of isomorphism classes of associative non-commutative closed binary operations on a set of order n, listed by class size.

The programs for A079200, there is no canonical definition to state claims against.
-/

/-! ## A079200.P1034031078449115780

`A079208(n)+A079207(n)`
-/

namespace A079200.P1034031078449115780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079208 n + A079207 n

end

end A079200.P1034031078449115780

/-! ## A079200.P9446515014828399592

`A079175(n)-A079201(n)`
-/

namespace A079200.P9446515014828399592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079175 n - A079201 n

end

end A079200.P9446515014828399592

/-! ## A079200.P10602132005388992362

`A079207(n)-A057428(n)*A079208(n)`
-/

namespace A079200.P10602132005388992362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079207 n - A057428 n * A079208 n

end

end A079200.P10602132005388992362

/-! ## A079200.P17695738315903152890

`or(A079207(n), A079208(A118759(n)))`
-/

namespace A079200.P17695738315903152890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A079207 n) (A079208 (A118759 n).toNat)

end

end A079200.P17695738315903152890

/-! ## A079200.P5689553839873373864

`A079184(A028310(n))-A079194(n)`
-/

namespace A079200.P5689553839873373864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079184 (A028310 n).toNat - A079194 n

end

end A079200.P5689553839873373864

/-!
# A079201: Number of isomorphism classes of associative commutative closed binary operations on a set of order n, listed by class size.

The programs for A079201, there is no canonical definition to state claims against.
-/

/-! ## A079201.P1782406203266793259

`A079175(n)-A079200(n)`
-/

namespace A079201.P1782406203266793259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079175 n - A079200 n

end

end A079201.P1782406203266793259

/-! ## A079201.P6368622168286998264

`A079175(n)-(A079208(n)+A079207(n))`
-/

namespace A079201.P6368622168286998264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079175 n - (A079208 n + A079207 n)

end

end A079201.P6368622168286998264

/-! ## A079201.P9033329988381178469

`A079175(n)-(A079207(n)-A057428(n)*A079208(n))`
-/

namespace A079201.P9033329988381178469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079175 n - (A079207 n - A057428 n * A079208 n)

end

end A079201.P9033329988381178469

/-! ## A079201.P2599797127826943860

`A079209(n^a(floor(acot(n))))` with `a(0)=1, a(1)=1`
-/

namespace A079201.P2599797127826943860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A079209 (SequenceMachineLib.roundAway ((n : ℚ) ^ (a ⌊SequenceMachineLib.acot (n : ℝ)⌋.toNat : ℤ))).toNat

end

end A079201.P2599797127826943860

/-!
# A079202: Number of isomorphism classes of non-associative non-commutative non-anti-associative non-anti-commutative closed binary operations on a set of order n, listed by class size.

The programs for A079202, there is no canonical definition to state claims against.
-/

/-! ## A079202.P99900554893710900

`A376990(A259596(n))`
-/

namespace A079202.P99900554893710900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376990 (A259596 n).toNat

end

end A079202.P99900554893710900

/-! ## A079202.P9180235703666870944

`∑{d}[A273923(n+1), A074469(#)]`
-/

namespace A079202.P9180235703666870944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273923 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A074469 d

end

end A079202.P9180235703666870944

/-!
# A079204: Number of isomorphism classes of non-associative non-commutative anti-associative non-anti-commutative closed binary operations on a set of order n, listed by class size.

The programs for A079204, there is no canonical definition to state claims against.
-/

/-! ## A079204.P13046222270566119266

`A079181(n+1)-A079205(n+1)`
-/

namespace A079204.P13046222270566119266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079181 (n + 1) - A079205 (n + 1)

end

end A079204.P13046222270566119266

/-! ## A079204.P1045015486876679816

`A005088(n+1)*A292372(A045883(n))`
-/

namespace A079204.P1045015486876679816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005088 (n + 1) * A292372 (A045883 n).toNat

end

end A079204.P1045015486876679816

/-! ## A079204.P7127961798370472995

`A000122(n+3)*A025428(A397237(n))`
-/

namespace A079204.P7127961798370472995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n + 3) * A025428 (A397237 n).toNat

end

end A079204.P7127961798370472995

/-! ## A079204.P3902665951145918078

`A160416(and(A194400(n+1), A309686(n)))`
-/

namespace A079204.P3902665951145918078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160416 (Int.land (A194400 (n + 1)) (A309686 n)).toNat

end

end A079204.P3902665951145918078

/-!
# A079205: Number of isomorphism classes of non-associative non-commutative anti-associative anti-commutative closed binary operations on a set of order n, listed by class size.

The programs for A079205, there is no canonical definition to state claims against.
-/

/-! ## A079205.P18364018082874721412

`A079181(n+1)-A079204(n+1)`
-/

namespace A079205.P18364018082874721412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079181 (n + 1) - A079204 (n + 1)

end

end A079205.P18364018082874721412

/-!
# A079206: Numbers n in which the first K digits of n form an integer divisible by the K-th prime, for K = 1, 2, ..., M, where M is the number of digits in n.

The programs for A079206, there is no canonical definition to state claims against.
-/

/-! ## A079206.P3757276551382784917

`eq[A093178(A004086(n)), A133188(n+1)]`
-/

namespace A079206.P3757276551382784917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A004086 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133188 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079206.P3757276551382784917

/-!
# A079207: Number of isomorphism classes of associative non-commutative non-anti-associative non-anti-commutative closed binary operations on a set of order n, listed by class size.

The programs for A079207, there is no canonical definition to state claims against.
-/

/-! ## A079207.P7444202878635991374

`A079200(n)-A079208(n)`
-/

namespace A079207.P7444202878635991374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079200 n - A079208 n

end

end A079207.P7444202878635991374

/-! ## A079207.P10175422560271233334

`A079175(n)-(A079208(n)+A079201(n))`
-/

namespace A079207.P10175422560271233334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079175 n - (A079208 n + A079201 n)

end

end A079207.P10175422560271233334

/-! ## A079207.P2291079684524410319

`A079200(n)+A057428(n)*A079208(n)`
-/

namespace A079207.P2291079684524410319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079200 n + A057428 n * A079208 n

end

end A079207.P2291079684524410319

/-! ## A079207.P13844822256573456150

`A079200(n)+A079208(n)*A260196(n)`
-/

namespace A079207.P13844822256573456150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079200 n + A079208 n * A260196 n

end

end A079207.P13844822256573456150

/-! ## A079207.P9941194878113628356

`A079175(n)-A079201(n)-A079208(A028310(n))`
-/

namespace A079207.P9941194878113628356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079175 n - A079201 n - A079208 (A028310 n).toNat

end

end A079207.P9941194878113628356

/-! ## A079207.P6439378814918742480

`xor(A079200(n), A079208(A118759(n)))`
-/

namespace A079207.P6439378814918742480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A079200 n) (A079208 (A118759 n).toNat)

end

end A079207.P6439378814918742480

/-! ## A079207.P2624103469412350150

`A079175(n)-A079201(n)-A079208(A118759(n))`
-/

namespace A079207.P2624103469412350150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079175 n - A079201 n - A079208 (A118759 n).toNat

end

end A079207.P2624103469412350150

/-!
# A079208: Number of isomorphism classes of associative non-commutative non-anti-associative anti-commutative closed binary operations on a set of order n, listed by class size.

The programs for A079208, there is no canonical definition to state claims against.
-/

/-! ## A079208.P3443917572540493567

`A079200(n)-A079207(n)`
-/

namespace A079208.P3443917572540493567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079200 n - A079207 n

end

end A079208.P3443917572540493567

/-! ## A079208.P1544155512071954853

`xor(A079200((2*n)%(n+1)+1), A079207(n))%3`
-/

namespace A079208.P1544155512071954853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.xor (A079200 (2 * n % (n + 1) + 1)) (A079207 n)) 3

end

end A079208.P1544155512071954853

/-! ## A079208.P8638052325416506311

`A030341(xor(A079200(n), A079207(n)))`
-/

namespace A079208.P8638052325416506311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030341 (Int.xor (A079200 n) (A079207 n)).toNat

end

end A079208.P8638052325416506311

/-! ## A079208.P4938849445365100240

`A091086(xor(A079200(n), A079207(n)))`
-/

namespace A079208.P4938849445365100240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091086 (Int.xor (A079200 n) (A079207 n)).toNat

end

end A079208.P4938849445365100240

/-! ## A079208.P15601722814407308836

`A089850(xor(A079200(n), A079207(n)))%3`
-/

namespace A079208.P15601722814407308836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089850 (Int.xor (A079200 n) (A079207 n)).toNat) 3

end

end A079208.P15601722814407308836

/-! ## A079208.P7755417727011242350

`A079175(n)-(A079207(n)+A079201(n))`
-/

namespace A079208.P7755417727011242350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079175 n - (A079207 n + A079201 n)

end

end A079208.P7755417727011242350

/-! ## A079208.P18102206757204281064

`xor(A079200(n), A079207(n))%A040000(n)²`
-/

namespace A079208.P18102206757204281064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.xor (A079200 n) (A079207 n)) (A040000 n ^ 2)

end

end A079208.P18102206757204281064

/-! ## A079208.P8408137834381318205

`A001222(4*xor(A079200(n), A079207(n))+1)`
-/

namespace A079208.P8408137834381318205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (4 * Int.xor (A079200 n) (A079207 n) + 1).toNat

end

end A079208.P8408137834381318205

/-! ## A079208.P15269311308209467776

`A343029(2*(xor(A079200(n), A079207(n))+4))`
-/

namespace A079208.P15269311308209467776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343029 (2 * (Int.xor (A079200 n) (A079207 n) + 4)).toNat

end

end A079208.P15269311308209467776

/-! ## A079208.P6161962737688349992

`((A057427(n)+1)²*xor(A079200(n), A079207(n)))%3`
-/

namespace A079208.P6161962737688349992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A057427 n + 1) ^ 2 * Int.xor (A079200 n) (A079207 n)) 3

end

end A079208.P6161962737688349992

/-!
# A079209: Number of isomorphism classes of associative commutative non-anti-associative non-anti-commutative closed binary operations on a set of order n, listed by class size.

The programs for A079209, there is no canonical definition to state claims against.
-/

/-! ## A079209.P6981795624791112986

`A079201(ceil(acot(n)+n))`
-/

namespace A079209.P6981795624791112986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079201 ⌈SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌉.toNat

end

end A079209.P6981795624791112986

/-! ## A079209.P13971277908490243106

`A079201(n+1)%(2^n)`
-/

namespace A079209.P13971277908490243106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079201 (n + 1)) (2 ^ n : ℤ)

end

end A079209.P13971277908490243106

/-! ## A079209.P1525689842434782705

`A079201((n+1)²/∏{p}[n+1, #])-floor(acot(n))`
-/

namespace A079209.P1525689842434782705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079201 (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A079209.P1525689842434782705

/-! ## A079209.P13033187632743585399

`A079201(n+1)-A000007(n)`
-/

namespace A079209.P13033187632743585399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079201 (n + 1) - A000007 n

end

end A079209.P13033187632743585399

/-!
# A079210: Positive divisors of n!, listed in increasing order for each n, a new row for each n.

The programs for A079210, there is no canonical definition to state claims against.
-/

/-! ## A079210.P2949669034517166546

`A070861(n)%A034302(3*n+4)`
-/

namespace A079210.P2949669034517166546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070861 n) (A034302 (3 * n + 4))

end

end A079210.P2949669034517166546

/-! ## A079210.P8785504068891085671

`A070861(n)+A000007(A175773(n))`
-/

namespace A079210.P8785504068891085671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070861 n + A000007 (A175773 n).toNat

end

end A079210.P8785504068891085671

/-! ## A079210.P2345026317926903754

`A070861(n)%A004767(A000292(n))`
-/

namespace A079210.P2345026317926903754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070861 n) (A004767 (A000292 n).toNat)

end

end A079210.P2345026317926903754

/-! ## A079210.P5898182125988660772

`A214264(A325004(n+1))+A070861(n)`
-/

namespace A079210.P5898182125988660772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214264 (A325004 (n + 1)).toNat + A070861 n

end

end A079210.P5898182125988660772

/-! ## A079210.P8430125427862332546

`A070861(n)+A070565(A367582(2*n))`
-/

namespace A079210.P8430125427862332546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070861 n + A070565 (A367582 (2 * n)).toNat

end

end A079210.P8430125427862332546

/-!
# A079212: Numbers n in which the last k digits of n form an integer divisible by the k-th prime, for k = 1, 2, ..., m, where m is the number of digits in n.

The programs for A079212, there is no canonical definition to state claims against.
-/

/-! ## A079212.P14654687120782308465

`∑[∑[A289709(n+2)%4]]`
-/

namespace A079212.P14654687120782308465
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289709 (n + 2)) 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079212.P14654687120782308465

/-! ## A079212.P4240294808427977327

`A118759(2*lt[lcm(3, n), n+9])`
-/

namespace A079212.P4240294808427977327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (2 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A079212.P4240294808427977327

/-! ## A079212.P9102762978718149822

`lt[A152833(n), A040565(n)]`
-/

namespace A079212.P9102762978718149822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152833 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040565 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079212.P9102762978718149822

/-! ## A079212.P12227328677858656621

`A000196(4*A204503(n+1))`
-/

namespace A079212.P12227328677858656621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (4 * A204503 (n + 1)).toNat

end

end A079212.P12227328677858656621

/-!
# A079213: Triangle read by rows giving T(n,k) = number of sets of k black squares in an n X n checkerboard with the upper left corner colored black, such that the line joining any 2 squares slopes down to the right, 0 <= k <= n.

The programs for A079213, there is no canonical definition to state claims against.
-/

/-! ## A079213.P8564843575537487612

`A046854(n)+A085478(n)-A000120(A059328(n))`
-/

namespace A079213.P8564843575537487612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046854 n + (A085478 n - A000120 (A059328 n).toNat)

end

end A079213.P8564843575537487612

/-! ## A079213.P16900159303886036750

`A342515(A141905(n))`
-/

namespace A079213.P16900159303886036750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342515 (A141905 n).toNat

end

end A079213.P16900159303886036750

/-! ## A079213.P14426463544998158919

`A076984(A245243(n))`
-/

namespace A079213.P14426463544998158919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076984 (A245243 n).toNat

end

end A079213.P14426463544998158919

/-! ## A079213.P13393046271006217600

`A278064(A125800(n))`
-/

namespace A079213.P13393046271006217600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278064 (A125800 n).toNat

end

end A079213.P13393046271006217600

/-!
# A079214: Catalan paths: numbers starting with 1 and ending with 0 where each digit is nonnegative and adjacent digits differ by 1.

The programs for A079214, there is no canonical definition to state claims against.
-/

/-! ## A079214.P11459994378259047823

`A007090(2*A032816(2*n+1))`
-/

namespace A079214.P11459994378259047823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (2 * A032816 (2 * n + 1)).toNat

end

end A079214.P11459994378259047823

/-!
# A079215: Catalan paths: numbers starting with 1 and ending with 1 where each digit is positive and adjacent digits differ by 1.

The programs for A079215, there is no canonical definition to state claims against.
-/

/-! ## A079215.P2792552695296718642

`A071159(A080298(n))`
-/

namespace A079215.P2792552695296718642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071159 (A080298 n).toNat

end

end A079215.P2792552695296718642

/-!
# A079216: Square array A(n>=0,k>=1) (listed antidiagonally: A(0,1)=1, A(1,1)=1, A(0,2)=1, A(2,1)=2, A(1,2)=1, A(0,3)=1, A(3,1)=3, ...) giving the number of n-edge general plane trees fixed by k-fold application of Catalan Automorphisms A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079216, there is no canonical definition to state claims against.
-/

/-! ## A079216.P4720673140632683196

`A330754(A239144(n))+A191228(A297802(n+2))`
-/

namespace A079216.P4720673140632683196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330754 (A239144 n).toNat + A191228 (A297802 (n + 2)).toNat

end

end A079216.P4720673140632683196

/-! ## A079216.P3062669807685202029

`A177903(A225640(n)²)`
-/

namespace A079216.P3062669807685202029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177903 (A225640 n ^ 2).toNat

end

end A079216.P3062669807685202029

/-! ## A079216.P18111399270417762295

`A058318(A141724(n+1)+1)`
-/

namespace A079216.P18111399270417762295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058318 (A141724 (n + 1) + 1).toNat

end

end A079216.P18111399270417762295

/-!
# A079217: Triangle T(n,d) (listed row-wise: T(1,1)=1, T(2,1)=1, T(2,2)=1, T(3,1)=2, T(3,2)=0, T(3,3)=1, ...) giving the number of n-edge general plane trees with root degree d that are fixed by Catalan Automorphisms A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079217, there is no canonical definition to state claims against.
-/

/-! ## A079217.P15759764272485916558

`A126302(A385666(n+1))`
-/

namespace A079217.P15759764272485916558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126302 (A385666 (n + 1)).toNat

end

end A079217.P15759764272485916558

/-! ## A079217.P4878289080842848567

`A079221(A326302(n))`
-/

namespace A079217.P4878289080842848567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079221 (A326302 n).toNat

end

end A079217.P4878289080842848567

/-! ## A079217.P13676408592249902669

`A079221(A062279(n))`
-/

namespace A079217.P13676408592249902669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079221 (A062279 n).toNat

end

end A079217.P13676408592249902669

/-! ## A079217.P12831407063216821572

`A168019(A354979(n+1))`
-/

namespace A079217.P12831407063216821572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168019 (A354979 (n + 1)).toNat

end

end A079217.P12831407063216821572

/-!
# A079218: Triangle T(n,d) (listed row-wise: T(1,1)=1, T(2,1)=1, T(2,2)=1, T(3,1)=2, T(3,2)=2, T(3,3)=1, ...) giving the number of n-edge general plane trees with root degree d that are fixed by the two-fold application of Catalan Automorphisms A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079218, there is no canonical definition to state claims against.
-/

/-! ## A079218.P17855908928503377344

`C(A079220(n), A051390(n+1)!)`
-/

namespace A079218.P17855908928503377344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A079220 n).toNat (Nat.factorial (A051390 (n + 1)).toNat)

end

end A079218.P17855908928503377344

/-! ## A079218.P10490817614144718887

`C(A079220(n), A124120(n+1)!)`
-/

namespace A079218.P10490817614144718887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A079220 n).toNat (Nat.factorial (A124120 (n + 1)).toNat)

end

end A079218.P10490817614144718887

/-! ## A079218.P2934497802463582767

`A079220(C(A051390(n+1), 2)+n)`
-/

namespace A079218.P2934497802463582767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079220 (Nat.choose (A051390 (n + 1)).toNat 2 + n)

end

end A079218.P2934497802463582767

/-! ## A079218.P14188803327320868325

`A079220(n)*A267576(A332834(n))`
-/

namespace A079218.P14188803327320868325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079220 n * A267576 (A332834 n).toNat

end

end A079218.P14188803327320868325

/-!
# A079219: Triangle T(n,d) (listed row-wise: T(1,1)=1, T(2,1)=1, T(2,2)=1, T(3,1)=2, T(3,2)=0, T(3,3)=1, ...) giving the number of n-edge general plane trees with root degree d that are fixed by the three-fold application of Catalan Automorphisms A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079219, there is no canonical definition to state claims against.
-/

/-! ## A079219.P1891940625812994444

`A168019(n)+A137579(A329645(3*n+2))`
-/

namespace A079219.P1891940625812994444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168019 n + A137579 (A329645 (3 * n + 2)).toNat

end

end A079219.P1891940625812994444

/-! ## A079219.P18267926484083770275

`A308502(n+2)%A000120(A284539(n+1))`
-/

namespace A079219.P18267926484083770275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A308502 (n + 2)) (A000120 (A284539 (n + 1)).toNat)

end

end A079219.P18267926484083770275

/-! ## A079219.P4512085165897168664

`and(A090721(A001190(n+4)), A319375(n+1))`
-/

namespace A079219.P4512085165897168664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A090721 (A001190 (n + 4)).toNat) (A319375 (n + 1))

end

end A079219.P4512085165897168664

/-!
# A079220: Triangle T(n,d) (listed row-wise: T(1,1)=1, T(2,1)=1, T(2,2)=1, T(3,1)=2, T(3,2)=2, T(3,3)=1, ...) giving the number of n-edge general plane trees with root degree d that are fixed by the four-fold application of Catalan Automorphisms A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079220, there is no canonical definition to state claims against.
-/

/-! ## A079220.P6212015572724745216

`or(A079200(A079267(n)), A079218(n))`
-/

namespace A079220.P6212015572724745216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A079200 (A079267 n).toNat) (A079218 n)

end

end A079220.P6212015572724745216

/-! ## A079220.P13419214602248685269

`A333767(A079209(n+1))+A079218(n)`
-/

namespace A079220.P13419214602248685269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333767 (A079209 (n + 1)).toNat + A079218 n

end

end A079220.P13419214602248685269

/-! ## A079220.P14408924285225003878

`A085860(A079204(n+1))+A079218(n)`
-/

namespace A079220.P14408924285225003878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085860 (A079204 (n + 1)).toNat + A079218 n

end

end A079220.P14408924285225003878

/-! ## A079220.P3909791349933390744

`A079218(n)+A079200(A127193(n+1))`
-/

namespace A079220.P3909791349933390744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079218 n + A079200 (A127193 (n + 1)).toNat

end

end A079220.P3909791349933390744

/-!
# A079222: Triangle T(n,d) (listed row-wise: T(1,1)=1, T(2,1)=1, T(2,2)=1, T(3,1)=2, T(3,2)=2, T(3,3)=1, ...) giving the number of n-edge general plane trees with root degree d that are fixed by the six-fold application of Catalan Automorphisms A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079222, there is no canonical definition to state claims against.
-/

/-! ## A079222.P1846177414124468926

`A033184(n+1)%A365065(xor(n, n+1))`
-/

namespace A079222.P1846177414124468926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033184 (n + 1)) (A365065 (Nat.xor n (n + 1)))

end

end A079222.P1846177414124468926

/-! ## A079222.P10435837169293684461

`A033184(n+1)%A006047(A126454(n))`
-/

namespace A079222.P10435837169293684461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033184 (n + 1)) (A006047 (A126454 n).toNat)

end

end A079222.P10435837169293684461

/-! ## A079222.P6155952043310655083

`C(A033184(n+1), A094635(A332835(n)))`
-/

namespace A079222.P6155952043310655083
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A033184 (n + 1)).toNat (A094635 (A332835 n).toNat).toNat

end

end A079222.P6155952043310655083

/-! ## A079222.P12089796885844882918

`and(A033184(n+1), A253249(A262864(n)))`
-/

namespace A079222.P12089796885844882918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033184 (n + 1)) (A253249 (A262864 n).toNat)

end

end A079222.P12089796885844882918

/-! ## A079222.P9576869958942862511

`abs(A171567(n))%A328278(A088617(n+2))`
-/

namespace A079222.P9576869958942862511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod |A171567 n| (A328278 (A088617 (n + 2)).toNat)

end

end A079222.P9576869958942862511

/-!
# A079223: Number of Catalan objects fixed by two-fold application of the Catalan bijections A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079223, there is no canonical definition to state claims against.
-/

/-! ## A079223.P3738483768581839829

`A079216(∑[n+1]+1)`
-/

namespace A079223.P3738483768581839829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079216 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A079223.P3738483768581839829

/-! ## A079223.P1819503396993377932

`A079218(∑[n])`
-/

namespace A079223.P1819503396993377932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079218 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A079223.P1819503396993377932

/-! ## A079223.P9759453820362883749

`A079217(A130883(n+1))`
-/

namespace A079223.P9759453820362883749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079217 (A130883 (n + 1)).toNat

end

end A079223.P9759453820362883749

/-! ## A079223.P16059797856493228337

`A087847(A150046(n))`
-/

namespace A079223.P16059797856493228337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087847 (A150046 n).toNat

end

end A079223.P16059797856493228337

/-!
# A079224: Number of Catalan objects fixed by three-fold application of the Catalan bijections A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079224, there is no canonical definition to state claims against.
-/

/-! ## A079224.P3855196299346642713

`A079219(∑[n])`
-/

namespace A079224.P3855196299346642713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079219 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A079224.P3855196299346642713

/-! ## A079224.P11905558286921408059

`A079216(A340266(n+1))`
-/

namespace A079224.P11905558286921408059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079216 (A340266 (n + 1)).toNat

end

end A079224.P11905558286921408059

/-! ## A079224.P16539091536006880498

`A102799(A385906(n))`
-/

namespace A079224.P16539091536006880498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102799 (A385906 n).toNat

end

end A079224.P16539091536006880498

/-! ## A079224.P9528905736877103776

`A120836(A008930(n+1))`
-/

namespace A079224.P9528905736877103776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120836 (A008930 (n + 1)).toNat

end

end A079224.P9528905736877103776

/-!
# A079225: Number of Catalan objects fixed by four-fold application of the Catalan bijections A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079225, there is no canonical definition to state claims against.
-/

/-! ## A079225.P8611961307182161241

`A079220(∑[n])`
-/

namespace A079225.P8611961307182161241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079220 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A079225.P8611961307182161241

/-! ## A079225.P15963429817886979227

`A079216(A167614(n+2))`
-/

namespace A079225.P15963429817886979227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079216 (A167614 (n + 2)).toNat

end

end A079225.P15963429817886979227

/-! ## A079225.P14868939260015397813

`A141204(A135307(n))`
-/

namespace A079225.P14868939260015397813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141204 (A135307 n).toNat

end

end A079225.P14868939260015397813

/-! ## A079225.P17686116720502225999

`A371587(A116388(n))`
-/

namespace A079225.P17686116720502225999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371587 (A116388 n).toNat

end

end A079225.P17686116720502225999

/-!
# A079226: Number of Catalan objects fixed by five-fold application of the Catalan bijections A057511/A057512 (deep rotation of general parenthesizations/plane trees).

The programs for A079226, there is no canonical definition to state claims against.
-/

/-! ## A079226.P13987465830115114776

`A079221(∑[n])`
-/

namespace A079226.P13987465830115114776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079221 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A079226.P13987465830115114776

/-!
# A079227: Number of Catalan objects fixed by six-fold application of the Catalan bijections A057511/A057512 (Deep rotation of general parenthesizations/plane trees).

The programs for A079227, there is no canonical definition to state claims against.
-/

/-! ## A079227.P11945224195282395604

`A079222(∑[n])`
-/

namespace A079227.P11945224195282395604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079222 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A079227.P11945224195282395604

/-! ## A079227.P3783001908796684965

`A079219(A130883(n+1))`
-/

namespace A079227.P3783001908796684965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079219 (A130883 (n + 1)).toNat

end

end A079227.P3783001908796684965

/-! ## A079227.P16012162440056140268

`A023190(A148818(n))`
-/

namespace A079227.P16012162440056140268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023190 (A148818 n).toNat

end

end A079227.P16012162440056140268

/-!
# A079228: Least number > n with greater squarefree kernel than that of n.

The programs for A079228, there is no canonical definition to state claims against.
-/

/-! ## A079228.P9489994846599568070

`A079229(1+n)+1+n`
-/

namespace A079228.P9489994846599568070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079229 (1 + n) + 1 + (n : ℤ)

end

end A079228.P9489994846599568070

/-! ## A079228.P16122964398096545167

`A079229(Δ[n²]-n)-xor(n, -1)`
-/

namespace A079228.P16122964398096545167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079229 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat - Int.xor (n : ℤ) (-1)

end

end A079228.P16122964398096545167

/-! ## A079228.P1394856125110000098

`A020725(A079229(n+1)+n)`
-/

namespace A079228.P1394856125110000098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A079229 (n + 1) + (n : ℤ)).toNat

end

end A079228.P1394856125110000098

/-! ## A079228.P15744262391238381490

`A079115(C(n, A348948(n+1))+1)+n+1`
-/

namespace A079228.P15744262391238381490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079115 (Nat.choose n (A348948 (n + 1)).toNat + 1) + (n + 1 : ℤ)

end

end A079228.P15744262391238381490

/-! ## A079228.P8393593725628937054

`A067535(n+2)-A015582(A057546(n))`
-/

namespace A079228.P8393593725628937054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067535 (n + 2) - A015582 (A057546 n).toNat

end

end A079228.P8393593725628937054

/-!
# A079229: Least k>0 such that rad(n+k) > rad(n), where rad is the squarefree kernel (A007947).

The programs for A079229, there is no canonical definition to state claims against.
-/

/-! ## A079229.P12129847991596085222

`A079228(1+n)-(n+1)`
-/

namespace A079229.P12129847991596085222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079228 (1 + n) - (n + 1 : ℤ)

end

end A079229.P12129847991596085222

/-! ## A079229.P7924007534582993685

`A002113(A079228(n+1)-n)`
-/

namespace A079229.P7924007534582993685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (A079228 (n + 1) - (n : ℤ)).toNat

end

end A079229.P7924007534582993685

/-! ## A079229.P6743940755985983999

`A004913(A079228(1+n)-n)`
-/

namespace A079229.P6743940755985983999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004913 (A079228 (1 + n) - (n : ℤ)).toNat

end

end A079229.P6743940755985983999

/-! ## A079229.P13171891782876961491

`A004914(A079228(n+1)-n)`
-/

namespace A079229.P13171891782876961491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004914 (A079228 (n + 1) - (n : ℤ)).toNat

end

end A079229.P13171891782876961491

/-! ## A079229.P17507717907831081133

`A009993(A079228(n+1)-n)`
-/

namespace A079229.P17507717907831081133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009993 (A079228 (n + 1) - (n : ℤ)).toNat

end

end A079229.P17507717907831081133

/-! ## A079229.P17862908184872308898

`A028310(A079228(n+1)%(n+1))`
-/

namespace A079229.P17862908184872308898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.tmod (A079228 (n + 1)) (n + 1 : ℤ)).toNat

end

end A079229.P17862908184872308898

/-! ## A079229.P15114077035625785245

`A290109(2^A079228(n+1)/2^(n+1))`
-/

namespace A079229.P15114077035625785245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290109 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A079228 (n + 1) : ℤ) / (2 ^ (n + 1) : ℚ))).toNat

end

end A079229.P15114077035625785245

/-! ## A079229.P6186403533582762586

`A002260(A079228(n+1)+∑[n])`
-/

namespace A079229.P6186403533582762586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A079228 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A079229.P6186403533582762586

/-! ## A079229.P9024162858144100981

`A079228(A014430(∑[n]))-1-n`
-/

namespace A079229.P9024162858144100981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079228 (A014430 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat - 1 - (n : ℤ)

end

end A079229.P9024162858144100981

/-!
# A079239: Numbers n in which the last K digits of n form an integer divisible by K^3, for K = 1, 2, ..., M, where M is the number of digits in n.

The programs for A079239, there is no canonical definition to state claims against.
-/

/-! ## A079239.P8533466660603595331

`record[A079041(n+1)%A209886(n+1)]`
-/

namespace A079239.P8533466660603595331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079041 (n + 1)) (A209886 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079239.P8533466660603595331

/-!
# A079240: Number of associative non-commutative non-anti-associative non-anti-commutative closed binary operations on a set of order n.

The programs for A079240, there is no canonical definition to state claims against.
-/

/-! ## A079240.P17919628046407095465

`A023814(n)-A023815(n)-A079242(n)`
-/

namespace A079240.P17919628046407095465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023814 n - A023815 n - A079242 n

end

end A079240.P17919628046407095465

/-! ## A079240.P10794209986237585863

`A079198(A028310(n))-A079242(n)`
-/

namespace A079240.P10794209986237585863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079198 (A028310 n).toNat - A079242 n

end

end A079240.P10794209986237585863

/-! ## A079240.P10383166958861581495

`A079198(A051801(n))-A079242(n)`
-/

namespace A079240.P10383166958861581495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079198 (A051801 n).toNat - A079242 n

end

end A079240.P10383166958861581495

/-! ## A079240.P13992636903834066845

`A079198(A114806(n))-A079242(n)`
-/

namespace A079240.P13992636903834066845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079198 (A114806 n).toNat - A079242 n

end

end A079240.P13992636903834066845

/-!
# A079241: Number of isomorphism classes of associative non-commutative non-anti-associative non-anti-commutative closed binary operations on a set of order n.

The programs for A079241, there is no canonical definition to state claims against.
-/

/-! ## A079241.P13390184084005489991

`A027851(n)-A001426(n)-A079243(n)`
-/

namespace A079241.P13390184084005489991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027851 n - A001426 n - A079243 n

end

end A079241.P13390184084005489991

/-! ## A079241.P12471588891408300271

`A091194(∑[A307567(n)])`
-/

namespace A079241.P12471588891408300271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307567 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091194 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A079241.P12471588891408300271

/-!
# A079242: Number of associative non-commutative non-anti-associative anti-commutative closed binary operations on a set of order n.

The programs for A079242, there is no canonical definition to state claims against.
-/

/-! ## A079242.P17322376645467585214

`and(-2, A121860(A028310(n)))`
-/

namespace A079242.P17322376645467585214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A121860 (A028310 n).toNat)

end

end A079242.P17322376645467585214

/-! ## A079242.P15001489680158203728

`A121860(round(acot(n)+n))%A102743(n)`
-/

namespace A079242.P15001489680158203728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121860 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat) (A102743 n)

end

end A079242.P15001489680158203728

/-! ## A079242.P16644907166499163935

`A121860(round(sqrt(n²+1)))%A101052(n)`
-/

namespace A079242.P16644907166499163935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121860 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat) (A101052 n)

end

end A079242.P16644907166499163935

/-! ## A079242.P11871009746231463384

`A121860(A028310(n))*A157928(n)`
-/

namespace A079242.P11871009746231463384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121860 (A028310 n).toNat * A157928 n

end

end A079242.P11871009746231463384

/-! ## A079242.P11805874557648579430

`A121860(A028310(n))%A334496(2*n+1)`
-/

namespace A079242.P11805874557648579430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121860 (A028310 n).toNat) (A334496 (2 * n + 1))

end

end A079242.P11805874557648579430

/-!
# A079246: "Memory" of 2^n: the number of (previous) powers of 2 contained as substrings in 2^n.

The programs for A079246, there is no canonical definition to state claims against.
-/

/-! ## A079246.P1884597254275890303

`A005248(n)%A068068(A192979(n))`
-/

namespace A079246.P1884597254275890303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005248 n) (A068068 (A192979 n).toNat)

end

end A079246.P1884597254275890303

/-! ## A079246.P4618318526866347867

`A142586(n)%A068068(A192979(n))`
-/

namespace A079246.P4618318526866347867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A142586 n) (A068068 (A192979 n).toNat)

end

end A079246.P4618318526866347867

/-! ## A079246.P6386980213430582610

`A295515(n+1)-A101264(A000975(n))`
-/

namespace A079246.P6386980213430582610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295515 (n + 1) - A101264 (A000975 n).toNat

end

end A079246.P6386980213430582610

/-! ## A079246.P18202819242302348119

`A001221(A263683(record[A002865(n)]))`
-/

namespace A079246.P18202819242302348119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A263683 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A079246.P18202819242302348119

/-!
# A079247: Number of pairs (p,q), 0 <= p < q, such that p+q divides n.

The programs for A079247, the canonical program `A079247.P13961136694761078875` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079247 has offset 1).

The definition of A079247 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A086670, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A079247.P13961136694761078875

`A000203(n+1)-A086670(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A079247

/-- `A000203(n+1)-A086670(n+1)` -/
def P13961136694761078875.Spec : Prop :=
  ∀ n, P13961136694761078875.a n = A079247 (n + 1)

theorem P13961136694761078875.correct : P13961136694761078875.Spec := by
  intro n
  simp only [A079247, Nat.add_sub_cancel]

end A079247

/-! ## A079247.P5201693054909674300

`1/2*(A000203(n+1)+A001227(n+1))`
-/

namespace A079247.P5201693054909674300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A000203 (n + 1) + A001227 (n + 1) : ℚ)

end

end A079247.P5201693054909674300

namespace A079247

/-- `1/2*(A000203(n+1)+A001227(n+1))` -/
def P5201693054909674300.Spec : Prop :=
  ∀ n, P5201693054909674300.a n = (A079247 (n + 1) : ℚ)

end A079247

/-! ## A079247.P7838456231027557608

`(A000203(n+1)+A000005(2*(n+1))-A000005(n+1))/2`
-/

namespace A079247.P7838456231027557608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) + A000005 (2 * (n + 1)) - A000005 (n + 1) : ℚ) / 2

end

end A079247.P7838456231027557608

namespace A079247

/-- `(A000203(n+1)+A000005(2*(n+1))-A000005(n+1))/2` -/
def P7838456231027557608.Spec : Prop :=
  ∀ n, P7838456231027557608.a n = (A079247 (n + 1) : ℚ)

end A079247

/-! ## A079247.P6321699221348563058

`∑{d}[1+n, ceil(#/2)]`
-/

namespace A079247.P6321699221348563058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈(d : ℚ) / 2⌉

end

end A079247.P6321699221348563058

namespace A079247

/-- `∑{d}[1+n, ceil(#/2)]` -/
def P6321699221348563058.Spec : Prop :=
  ∀ n, P6321699221348563058.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P149566333402484623

`∑{d}[n+1, ceil(sinh(log(#)))]+1`
-/

namespace A079247.P149566333402484623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈Real.sinh (Real.log (d : ℝ))⌉ + 1

end

end A079247.P149566333402484623

namespace A079247

/-- `∑{d}[n+1, ceil(sinh(log(#)))]+1` -/
def P149566333402484623.Spec : Prop :=
  ∀ n, P149566333402484623.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P11018362183668001204

`∑{d}[n+1, #%2+#]/2`
-/

namespace A079247.P11018362183668001204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), (d % 2 + d) : ℕ) : ℚ) / 2

end

end A079247.P11018362183668001204

namespace A079247

/-- `∑{d}[n+1, #%2+#]/2` -/
def P11018362183668001204.Spec : Prop :=
  ∀ n, P11018362183668001204.a n = (A079247 (n + 1) : ℚ)

end A079247

/-! ## A079247.P5936008636522909214

`∑{d}[n+1, and(1, #)+#]/2`
-/

namespace A079247.P5936008636522909214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), (Nat.land 1 d + d) : ℕ) : ℚ) / 2

end

end A079247.P5936008636522909214

namespace A079247

/-- `∑{d}[n+1, and(1, #)+#]/2` -/
def P5936008636522909214.Spec : Prop :=
  ∀ n, P5936008636522909214.a n = (A079247 (n + 1) : ℚ)

end A079247

/-! ## A079247.P2130376705474207251

`∑{d}[n+1, #]-∑{d}[n+1, floor(#/2)]`
-/

namespace A079247.P2130376705474207251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - ∑ d ∈ Nat.divisors (f2 n), ⌊(d : ℚ) / 2⌋

end

end A079247.P2130376705474207251

namespace A079247

/-- `∑{d}[n+1, #]-∑{d}[n+1, floor(#/2)]` -/
def P2130376705474207251.Spec : Prop :=
  ∀ n, P2130376705474207251.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P8693461816171009348

`A086670(n+1)+A001227(n+1)`
-/

namespace A079247.P8693461816171009348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086670 (n + 1) + A001227 (n + 1)

end

end A079247.P8693461816171009348

namespace A079247

/-- `A086670(n+1)+A001227(n+1)` -/
def P8693461816171009348.Spec : Prop :=
  ∀ n, P8693461816171009348.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P17355129421108713426

`A145392(n+1)+A001842(n+1)`
-/

namespace A079247.P17355129421108713426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145392 (n + 1) + A001842 (n + 1)

end

end A079247.P17355129421108713426

namespace A079247

/-- `A145392(n+1)+A001842(n+1)` -/
def P17355129421108713426.Spec : Prop :=
  ∀ n, P17355129421108713426.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P17121799074900037139

`A367588(n+1)+A000005(n+1)`
-/

namespace A079247.P17121799074900037139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367588 (n + 1) + A000005 (n + 1)

end

end A079247.P17121799074900037139

namespace A079247

/-- `A367588(n+1)+A000005(n+1)` -/
def P17121799074900037139.Spec : Prop :=
  ∀ n, P17121799074900037139.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P11283539449100405867

`A369258(n+1)+A368582(n+1)`
-/

namespace A079247.P11283539449100405867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369258 (n + 1) + A368582 (n + 1)

end

end A079247.P11283539449100405867

namespace A079247

/-- `A369258(n+1)+A368582(n+1)` -/
def P11283539449100405867.Spec : Prop :=
  ∀ n, P11283539449100405867.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P3666734285642001526

`A007503(n+1)-A069734(n+1)`
-/

namespace A079247.P3666734285642001526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (n + 1) - A069734 (n + 1)

end

end A079247.P3666734285642001526

namespace A079247

/-- `A007503(n+1)-A069734(n+1)` -/
def P3666734285642001526.Spec : Prop :=
  ∀ n, P3666734285642001526.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P14283410561671635923

`A069734(n+1)-A183063(n+1)`
-/

namespace A079247.P14283410561671635923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069734 (n + 1) - A183063 (n + 1)

end

end A079247.P14283410561671635923

namespace A079247

/-- `A069734(n+1)-A183063(n+1)` -/
def P14283410561671635923.Spec : Prop :=
  ∀ n, P14283410561671635923.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P12887309597746855619

`A054785(n+1)-A286015(n+1)`
-/

namespace A079247.P12887309597746855619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054785 (n + 1) - A286015 (n + 1)

end

end A079247.P12887309597746855619

namespace A079247

/-- `A054785(n+1)-A286015(n+1)` -/
def P12887309597746855619.Spec : Prop :=
  ∀ n, P12887309597746855619.a n = A079247 (n + 1)

end A079247

/-! ## A079247.P8706281254635812525

`(A001227(n+1)+A000203(n+1))/2`
-/

namespace A079247.P8706281254635812525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001227 (n + 1) + A000203 (n + 1) : ℚ) / 2

end

end A079247.P8706281254635812525

namespace A079247

/-- `(A001227(n+1)+A000203(n+1))/2` -/
def P8706281254635812525.Spec : Prop :=
  ∀ n, P8706281254635812525.a n = (A079247 (n + 1) : ℚ)

end A079247

/-! ## A079247.P8908477375629702357

`(A099777(n+1)+A065608(n+1))/2`
-/

namespace A079247.P8908477375629702357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099777 (n + 1) + A065608 (n + 1) : ℚ) / 2

end

end A079247.P8908477375629702357

namespace A079247

/-- `(A099777(n+1)+A065608(n+1))/2` -/
def P8908477375629702357.Spec : Prop :=
  ∀ n, P8908477375629702357.a n = (A079247 (n + 1) : ℚ)

end A079247

/-! ## A079247.P18042922823668849102

`(A349211(n+1)+A000593(n+1))/2`
-/

namespace A079247.P18042922823668849102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349211 (n + 1) + A000593 (n + 1) : ℚ) / 2

end

end A079247.P18042922823668849102

namespace A079247

/-- `(A349211(n+1)+A000593(n+1))/2` -/
def P18042922823668849102.Spec : Prop :=
  ∀ n, P18042922823668849102.a n = (A079247 (n + 1) : ℚ)

end A079247

/-! ## A079247.P8806745563466707306

`(A245092(2*n+1)+A001227(n+1))/2`
-/

namespace A079247.P8806745563466707306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245092 (2 * n + 1) + A001227 (n + 1) : ℚ) / 2

end

end A079247.P8806745563466707306

namespace A079247

/-- `(A245092(2*n+1)+A001227(n+1))/2` -/
def P8806745563466707306.Spec : Prop :=
  ∀ n, P8806745563466707306.a n = (A079247 (n + 1) : ℚ)

end A079247

/-! ## A079247.P8205690543995654175

`(A000203(n+1)+A000005(A000265(n+1)))/2`
-/

namespace A079247.P8205690543995654175
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) + A000005 (A000265 (n + 1)).toNat : ℚ) / 2

end

end A079247.P8205690543995654175

namespace A079247

/-- `(A000203(n+1)+A000005(A000265(n+1)))/2` -/
def P8205690543995654175.Spec : Prop :=
  ∀ n, P8205690543995654175.a n = (A079247 (n + 1) : ℚ)

end A079247

/-!
# A079248: Sum of q in all pairs (p,q), 0 <= p < q, p+q divides n.

The programs for A079248, the canonical program `A079248.P14440044661276072730` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079248 has offset 1).

The definition of A079248 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079248.P14440044661276072730

`∑{d}[n+1, ceil(A135370(#)/2)]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079248

/-- `∑{d}[n+1, ceil(A135370(#)/2)]` -/
def P14440044661276072730.Spec : Prop :=
  ∀ n, P14440044661276072730.a n = A079248 (n + 1)

theorem P14440044661276072730.correct : P14440044661276072730.Spec := by
  intro n
  simp only [A079248, Nat.add_sub_cancel]

end A079248

/-! ## A079248.P16386568034854474669

`∑{d}[1+n, A001318(#)]`
-/

namespace A079248.P16386568034854474669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001318 d

end

end A079248.P16386568034854474669

namespace A079248

/-- `∑{d}[1+n, A001318(#)]` -/
def P16386568034854474669.Spec : Prop :=
  ∀ n, P16386568034854474669.a n = A079248 (n + 1)

end A079248

/-! ## A079248.P11041346538094307908

`∑{d}[n+1, A000124(#)-A000124(A004526(#))]`
-/

namespace A079248.P11041346538094307908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000124 d - A000124 (A004526 d).toNat)

end

end A079248.P11041346538094307908

namespace A079248

/-- `∑{d}[n+1, A000124(#)-A000124(A004526(#))]` -/
def P11041346538094307908.Spec : Prop :=
  ∀ n, P11041346538094307908.a n = A079248 (n + 1)

end A079248

/-! ## A079248.P6646654401591925545

`∑{d}[n+1, A000217(#)-A000217(A004526(#))]`
-/

namespace A079248.P6646654401591925545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000217 d - A000217 (A004526 d).toNat)

end

end A079248.P6646654401591925545

namespace A079248

/-- `∑{d}[n+1, A000217(#)-A000217(A004526(#))]` -/
def P6646654401591925545.Spec : Prop :=
  ∀ n, P6646654401591925545.a n = A079248 (n + 1)

end A079248

/-! ## A079248.P12212379684822174480

`∑{d}[n+1, A000292(A001651(#))/A001651(#)]`
-/

namespace A079248.P12212379684822174480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000292 (A001651 d).toNat : ℚ) / (A001651 d : ℚ)

end

end A079248.P12212379684822174480

namespace A079248

/-- `∑{d}[n+1, A000292(A001651(#))/A001651(#)]` -/
def P12212379684822174480.Spec : Prop :=
  ∀ n, P12212379684822174480.a n = (A079248 (n + 1) : ℚ)

end A079248

/-! ## A079248.P6753714939158575314

`A014682(∑{d}[n+1, A152749(#)])`
-/

namespace A079248.P6753714939158575314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (∑ d ∈ Nat.divisors (f1 n), A152749 d).toNat

end

end A079248.P6753714939158575314

namespace A079248

/-- `A014682(∑{d}[n+1, A152749(#)])` -/
def P6753714939158575314.Spec : Prop :=
  ∀ n, P6753714939158575314.a n = A079248 (n + 1)

end A079248

/-!
# A079249: Sum of r in all pairs (r,s), 0<=r<s, r+s divides n.

The programs for A079249, the canonical program `A079249.P671067702940164145` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079249 has offset 1).

The definition of A079249 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079249.P671067702940164145

`1/2*∑{d}[n+1, ceil(#/2)*(ceil(#/2)-1)]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079249

/-- `1/2*∑{d}[n+1, ceil(#/2)*(ceil(#/2)-1)]` -/
def P671067702940164145.Spec : Prop :=
  ∀ n, P671067702940164145.a n = (A079249 (n + 1) : ℚ)

end A079249

/-! ## A079249.P4320334215125937614

`∑{d}[n+1, C(ceil(#/2), 2)]`
-/

namespace A079249.P4320334215125937614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.choose ⌈(d : ℚ) / 2⌉.toNat 2

end

end A079249.P4320334215125937614

namespace A079249

/-- `∑{d}[n+1, C(ceil(#/2), 2)]` -/
def P4320334215125937614.Spec : Prop :=
  ∀ n, (P4320334215125937614.a n : ℤ) = A079249 (n + 1)

end A079249

/-! ## A079249.P9119432744666392994

`∑{d}[n+1, A000217(floor(((n+1)/#-1)/2))]`
-/

namespace A079249.P9119432744666392994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000217 ⌊((n + 1 : ℚ) / (d : ℚ) - 1) / 2⌋.toNat

end

end A079249.P9119432744666392994

namespace A079249

/-- `∑{d}[n+1, A000217(floor(((n+1)/#-1)/2))]` -/
def P9119432744666392994.Spec : Prop :=
  ∀ n, P9119432744666392994.a n = A079249 (n + 1)

end A079249

/-! ## A079249.P16335259162158838851

`∑{d}[n+1, A161680(A110654(#))]`
-/

namespace A079249.P16335259162158838851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A161680 (A110654 d).toNat

end

end A079249.P16335259162158838851

namespace A079249

/-- `∑{d}[n+1, A161680(A110654(#))]` -/
def P16335259162158838851.Spec : Prop :=
  ∀ n, P16335259162158838851.a n = A079249 (n + 1)

end A079249

/-! ## A079249.P12668780475513382199

`∑{d}[n+1, A161680(A065033(#))]`
-/

namespace A079249.P12668780475513382199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A161680 (A065033 d).toNat

end

end A079249.P12668780475513382199

namespace A079249

/-- `∑{d}[n+1, A161680(A065033(#))]` -/
def P12668780475513382199.Spec : Prop :=
  ∀ n, P12668780475513382199.a n = A079249 (n + 1)

end A079249

/-! ## A079249.P13132513276565759542

`∑{d}[n+1, A161680(A123108(#+1))]`
-/

namespace A079249.P13132513276565759542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A161680 (A123108 (d + 1)).toNat

end

end A079249.P13132513276565759542

namespace A079249

/-- `∑{d}[n+1, A161680(A123108(#+1))]` -/
def P13132513276565759542.Spec : Prop :=
  ∀ n, P13132513276565759542.a n = A079249 (n + 1)

end A079249

/-! ## A079249.P2884616758684123992

`∑{d}[n+1, A024163(A016789(#))]`
-/

namespace A079249.P2884616758684123992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A024163 (A016789 d).toNat

end

end A079249.P2884616758684123992

namespace A079249

/-- `∑{d}[n+1, A024163(A016789(#))]` -/
def P2884616758684123992.Spec : Prop :=
  ∀ n, P2884616758684123992.a n = A079249 (n + 1)

end A079249

/-!
# A079250: Even numbers in A079000.

The programs for A079250, the canonical program `A079250.P2253225547210677790` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079250 has offset 1).

The definition of A079250 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079250.P2253225547210677790

`record[A079251(n+1)-1-a(n-1)]` with `a(0)=4`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A079250

/-- `record[A079251(n+1)-1-a(n-1)]` -/
def P2253225547210677790.Spec : Prop :=
  ∀ n, P2253225547210677790.a n = A079250 (n + 1)

theorem P2253225547210677790.correct : P2253225547210677790.Spec := by
  intro n
  simp only [A079250, Nat.add_sub_cancel]

end A079250

/-! ## A079250.P9697601672465210334

`record[A060000(n+7)-2+n]`
-/

namespace A079250.P9697601672465210334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060000 (n + 7) - 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079250.P9697601672465210334

namespace A079250

/-- `record[A060000(n+7)-2+n]` -/
def P9697601672465210334.Spec : Prop :=
  ∀ n, P9697601672465210334.a n = A079250 (n + 1)

end A079250

/-! ## A079250.P2966385655662477176

`∩[2*n, A079000(n+1)]`
-/

namespace A079250.P2966385655662477176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079250.P2966385655662477176

namespace A079250

/-- `∩[2*n, A079000(n+1)]` -/
def P2966385655662477176.Spec : Prop :=
  ∀ n, (P2966385655662477176.a n : ℤ) = A079250 (n + 1)

end A079250

/-! ## A079250.P5373252316140361829

`∩[2*n, A079253(n)+1]`
-/

namespace A079250.P5373252316140361829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079253 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079250.P5373252316140361829

namespace A079250

/-- `∩[2*n, A079253(n)+1]` -/
def P5373252316140361829.Spec : Prop :=
  ∀ n, (P5373252316140361829.a n : ℤ) = A079250 (n + 1)

end A079250

/-! ## A079250.P12973547232657765960

`∩[2*n, A080639(n+2)-1]`
-/

namespace A079250.P12973547232657765960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080639 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079250.P12973547232657765960

namespace A079250

/-- `∩[2*n, A080639(n+2)-1]` -/
def P12973547232657765960.Spec : Prop :=
  ∀ n, (P12973547232657765960.a n : ℤ) = A079250 (n + 1)

end A079250

/-! ## A079250.P1018604220373157724

`∩[n+1+n, A079253(n+1)]+1`
-/

namespace A079250.P1018604220373157724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A079250.P1018604220373157724

namespace A079250

/-- `∩[n+1+n, A079253(n+1)]+1` -/
def P1018604220373157724.Spec : Prop :=
  ∀ n, (P1018604220373157724.a n : ℤ) = A079250 (n + 1)

end A079250

/-! ## A079250.P5733896308021432234

`A079000(A079251(n+1))`
-/

namespace A079250.P5733896308021432234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (A079251 (n + 1)).toNat

end

end A079250.P5733896308021432234

namespace A079250

/-- `A079000(A079251(n+1))` -/
def P5733896308021432234.Spec : Prop :=
  ∀ n, P5733896308021432234.a n = A079250 (n + 1)

end A079250

/-! ## A079250.P10321685343166332910

`A079253(comp[A079253(n)])+1`
-/

namespace A079250.P10321685343166332910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079253 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079253 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) + 1

end

end A079250.P10321685343166332910

namespace A079250

/-- `A079253(comp[A079253(n)])+1` -/
def P10321685343166332910.Spec : Prop :=
  ∀ n, P10321685343166332910.a n = A079250 (n + 1)

end A079250

/-! ## A079250.P125813895123287206

`∩[A079000(n+1), A005843(n)]`
-/

namespace A079250.P125813895123287206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079250.P125813895123287206

namespace A079250

/-- `∩[A079000(n+1), A005843(n)]` -/
def P125813895123287206.Spec : Prop :=
  ∀ n, (P125813895123287206.a n : ℤ) = A079250 (n + 1)

end A079250

/-! ## A079250.P13949469784628864001

`∩[A079000(n+1), A163300(n+1)]`
-/

namespace A079250.P13949469784628864001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079250.P13949469784628864001

namespace A079250

/-- `∩[A079000(n+1), A163300(n+1)]` -/
def P13949469784628864001.Spec : Prop :=
  ∀ n, (P13949469784628864001.a n : ℤ) = A079250 (n + 1)

end A079250

/-! ## A079250.P16107456332015677654

`∩[A079000(n+1), A317440(n+1)]`
-/

namespace A079250.P16107456332015677654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079250.P16107456332015677654

namespace A079250

/-- `∩[A079000(n+1), A317440(n+1)]` -/
def P16107456332015677654.Spec : Prop :=
  ∀ n, (P16107456332015677654.a n : ℤ) = A079250 (n + 1)

end A079250

/-! ## A079250.P12103851883263776123

`∩[A079000(n+1), A051755(n+2)]`
-/

namespace A079250.P12103851883263776123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051755 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079250.P12103851883263776123

namespace A079250

/-- `∩[A079000(n+1), A051755(n+2)]` -/
def P12103851883263776123.Spec : Prop :=
  ∀ n, (P12103851883263776123.a n : ℤ) = A079250 (n + 1)

end A079250

/-! ## A079250.P16651706781411245638

`filter[A079000(n+2), A135528(#)]`
-/

namespace A079250.P16651706781411245638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A079250.P16651706781411245638

namespace A079250

/-- `filter[A079000(n+2), A135528(#)]` -/
def P16651706781411245638.Spec : Prop :=
  ∀ n, P16651706781411245638.a n = A079250 (n + 1)

end A079250

/-! ## A079250.P4596000122389028118

`record[A038608(A079000(n+2))]`
-/

namespace A079250.P4596000122389028118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (A079000 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079250.P4596000122389028118

namespace A079250

/-- `record[A038608(A079000(n+2))]` -/
def P4596000122389028118.Spec : Prop :=
  ∀ n, P4596000122389028118.a n = A079250 (n + 1)

end A079250

/-! ## A079250.P15771703280997376666

`filter[A079000(n+1), A059841(#)]`
-/

namespace A079250.P15771703280997376666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A079250.P15771703280997376666

namespace A079250

/-- `filter[A079000(n+1), A059841(#)]` -/
def P15771703280997376666.Spec : Prop :=
  ∀ n, P15771703280997376666.a n = A079250 (n + 1)

end A079250

/-! ## A079250.P15010638167164131089

`filter[A079000(n+1), A267043(#)]`
-/

namespace A079250.P15010638167164131089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A079250.P15010638167164131089

namespace A079250

/-- `filter[A079000(n+1), A267043(#)]` -/
def P15010638167164131089.Spec : Prop :=
  ∀ n, P15010638167164131089.a n = A079250 (n + 1)

end A079250

/-! ## A079250.P9454487361737353184

`filter[A079000(n+2), A266591(#)]`
-/

namespace A079250.P9454487361737353184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A079250.P9454487361737353184

namespace A079250

/-- `filter[A079000(n+2), A266591(#)]` -/
def P9454487361737353184.Spec : Prop :=
  ∀ n, P9454487361737353184.a n = A079250 (n + 1)

end A079250

/-!
# A079251: Complement of A079000.

The programs for A079251, the canonical program `A079251.P10366369306939895838` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079251 has offset 1).

The definition of A079251 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079251.P11885894828736553091

`∪[A079252(n+1), A357323(n+1)]`
-/

namespace A079251.P11885894828736553091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357323 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079251.P11885894828736553091

namespace A079251

/-- `∪[A079252(n+1), A357323(n+1)]` -/
def P11885894828736553091.Spec : Prop :=
  ∀ n, (P11885894828736553091.a n : ℤ) = A079251 (n + 1)

end A079251

/-! ## A079251.P10366369306939895838

`∑[A166517(A048298(A006068(n)))]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A079251

/-- `∑[A166517(A048298(A006068(n)))]` -/
def P10366369306939895838.Spec : Prop :=
  ∀ n, P10366369306939895838.a n = A079251 (n + 1)

theorem P10366369306939895838.correct : P10366369306939895838.Spec := by
  intro n
  simp only [A079251, Nat.add_sub_cancel]

end A079251

/-! ## A079251.P12820570318424134949

`comp[A079253(n)]+1`
-/

namespace A079251.P12820570318424134949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079253 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079251.P12820570318424134949

namespace A079251

/-- `comp[A079253(n)]+1` -/
def P12820570318424134949.Spec : Prop :=
  ∀ n, (P12820570318424134949.a n : ℤ) = A079251 (n + 1)

end A079251

/-! ## A079251.P18285147452241103766

`comp[A079000(n+1)-1]+1`
-/

namespace A079251.P18285147452241103766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079251.P18285147452241103766

namespace A079251

/-- `comp[A079000(n+1)-1]+1` -/
def P18285147452241103766.Spec : Prop :=
  ∀ n, (P18285147452241103766.a n : ℤ) = A079251 (n + 1)

end A079251

/-! ## A079251.P4350891533695290293

`comp[A080639(n+1)-1]`
-/

namespace A079251.P4350891533695290293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080639 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079251.P4350891533695290293

namespace A079251

/-- `comp[A080639(n+1)-1]` -/
def P4350891533695290293.Spec : Prop :=
  ∀ n, (P4350891533695290293.a n : ℤ) = A079251 (n + 1)

end A079251

/-! ## A079251.P1770131580087810695

`comp[A023443(A080639(n+1))]`
-/

namespace A079251.P1770131580087810695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A080639 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079251.P1770131580087810695

namespace A079251

/-- `comp[A023443(A080639(n+1))]` -/
def P1770131580087810695.Spec : Prop :=
  ∀ n, (P1770131580087810695.a n : ℤ) = A079251 (n + 1)

end A079251

/-! ## A079251.P4512330380733674623

`comp[A023443(A079000(n+1))]+1`
-/

namespace A079251.P4512330380733674623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A079000 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079251.P4512330380733674623

namespace A079251

/-- `comp[A023443(A079000(n+1))]+1` -/
def P4512330380733674623.Spec : Prop :=
  ∀ n, (P4512330380733674623.a n : ℤ) = A079251 (n + 1)

end A079251

/-! ## A079251.P18300772476087311237

`lt[2, A020639(A079000(n+1)+1)]+1`
-/

namespace A079251.P18300772476087311237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A079000 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A079251.P18300772476087311237

namespace A079251

/-- `lt[2, A020639(A079000(n+1)+1)]+1` -/
def P18300772476087311237.Spec : Prop :=
  ∀ n, (P18300772476087311237.a n : ℤ) = A079251 (n + 1)

end A079251

/-! ## A079251.P12540012928911464215

`record[A131732(A080587(2*n)+1)]`
-/

namespace A079251.P12540012928911464215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131732 (A080587 (2 * n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079251.P12540012928911464215

namespace A079251

/-- `record[A131732(A080587(2*n)+1)]` -/
def P12540012928911464215.Spec : Prop :=
  ∀ n, P12540012928911464215.a n = A079251 (n + 1)

end A079251

/-! ## A079251.P4346593817380423620

`record[A260429(A080587(2*n)+1)]`
-/

namespace A079251.P4346593817380423620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260429 (A080587 (2 * n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079251.P4346593817380423620

namespace A079251

/-- `record[A260429(A080587(2*n)+1)]` -/
def P4346593817380423620.Spec : Prop :=
  ∀ n, P4346593817380423620.a n = A079251 (n + 1)

end A079251

/-! ## A079251.P11894751113431211199

`record[A057979(A080587(2*n)+4)]`
-/

namespace A079251.P11894751113431211199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A080587 (2 * n) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079251.P11894751113431211199

namespace A079251

/-- `record[A057979(A080587(2*n)+4)]` -/
def P11894751113431211199.Spec : Prop :=
  ∀ n, P11894751113431211199.a n = A079251 (n + 1)

end A079251

/-! ## A079251.P15539367185711507429

`A014682(eq[2, A001511(A080587(n))])`
-/

namespace A079251.P15539367185711507429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A080587 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A079251.P15539367185711507429

namespace A079251

/-- `A014682(eq[2, A001511(A080587(n))])` -/
def P15539367185711507429.Spec : Prop :=
  ∀ n, P15539367185711507429.a n = A079251 (n + 1)

end A079251

/-!
# A079252: Even numbers not in A079000.

The programs for A079252, the canonical program `A079252.P4830589645948950356` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079252 has offset 1).

The definition of A079252 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079252.P66219316728175212

`∩[2*n, A079251(n+1)]`
-/

namespace A079252.P66219316728175212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P66219316728175212

namespace A079252

/-- `∩[2*n, A079251(n+1)]` -/
def P66219316728175212.Spec : Prop :=
  ∀ n, (P66219316728175212.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P11972598060745915422

`A079251((n+3)^ceil(sin(n)²))`
-/

namespace A079252.P11972598060745915422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (SequenceMachineLib.roundAway ((n + 3 : ℚ) ^ (⌈Real.sin (n : ℝ) ^ 2⌉ : ℤ))).toNat

end

end A079252.P11972598060745915422

namespace A079252

/-- `A079251((n+3)^ceil(sin(n)²))` -/
def P11972598060745915422.Spec : Prop :=
  ∀ n, P11972598060745915422.a n = A079252 (n + 1)

end A079252

/-! ## A079252.P7752669724651645799

`A079251(n+3)-3*floor(acot(n))`
-/

namespace A079252.P7752669724651645799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 3) - 3 * ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A079252.P7752669724651645799

namespace A079252

/-- `A079251(n+3)-3*floor(acot(n))` -/
def P7752669724651645799.Spec : Prop :=
  ∀ n, P7752669724651645799.a n = A079252 (n + 1)

end A079252

/-! ## A079252.P9237621999288694947

`filter[A079251(n+1), A178226(#)]`
-/

namespace A079252.P9237621999288694947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178226 (f1 j).toNat = 1) n)

end

end A079252.P9237621999288694947

namespace A079252

/-- `filter[A079251(n+1), A178226(#)]` -/
def P9237621999288694947.Spec : Prop :=
  ∀ n, P9237621999288694947.a n = A079252 (n + 1)

end A079252

/-! ## A079252.P2315741260330205598

`filter[A079251(n+1), A327532(#)]`
-/

namespace A079252.P2315741260330205598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327532 (f1 j).toNat = 1) n)

end

end A079252.P2315741260330205598

namespace A079252

/-- `filter[A079251(n+1), A327532(#)]` -/
def P2315741260330205598.Spec : Prop :=
  ∀ n, P2315741260330205598.a n = A079252 (n + 1)

end A079252

/-! ## A079252.P4830589645948950356

`filter[A079251(n+1), A354034(#)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A079252

/-- `filter[A079251(n+1), A354034(#)]` -/
def P4830589645948950356.Spec : Prop :=
  ∀ n, P4830589645948950356.a n = A079252 (n + 1)

theorem P4830589645948950356.correct : P4830589645948950356.Spec := by
  intro n
  simp only [A079252, Nat.add_sub_cancel]

end A079252

/-! ## A079252.P5649655341736658554

`filter[A079251(n+1), A374048(#)]`
-/

namespace A079252.P5649655341736658554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374048 (f1 j).toNat = 1) n)

end

end A079252.P5649655341736658554

namespace A079252

/-- `filter[A079251(n+1), A374048(#)]` -/
def P5649655341736658554.Spec : Prop :=
  ∀ n, P5649655341736658554.a n = A079252 (n + 1)

end A079252

/-! ## A079252.P9521203825632056707

`∩[A079251(n+1), A004275(n)]`
-/

namespace A079252.P9521203825632056707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P9521203825632056707

namespace A079252

/-- `∩[A079251(n+1), A004275(n)]` -/
def P9521203825632056707.Spec : Prop :=
  ∀ n, (P9521203825632056707.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P13583398336337069008

`∩[A079251(n+1), A004277(n)]`
-/

namespace A079252.P13583398336337069008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P13583398336337069008

namespace A079252

/-- `∩[A079251(n+1), A004277(n)]` -/
def P13583398336337069008.Spec : Prop :=
  ∀ n, (P13583398336337069008.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P3155767310019976038

`∩[A079251(n+1), A005843(n)]`
-/

namespace A079252.P3155767310019976038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P3155767310019976038

namespace A079252

/-- `∩[A079251(n+1), A005843(n)]` -/
def P3155767310019976038.Spec : Prop :=
  ∀ n, (P3155767310019976038.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P6312477663121157907

`∩[A079251(n+1), A119432(n+1)]`
-/

namespace A079252.P6312477663121157907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119432 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P6312477663121157907

namespace A079252

/-- `∩[A079251(n+1), A119432(n+1)]` -/
def P6312477663121157907.Spec : Prop :=
  ∀ n, (P6312477663121157907.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P8993460753985724533

`∩[A079251(n+1), A118672(n+1)]`
-/

namespace A079252.P8993460753985724533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P8993460753985724533

namespace A079252

/-- `∩[A079251(n+1), A118672(n+1)]` -/
def P8993460753985724533.Spec : Prop :=
  ∀ n, (P8993460753985724533.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P4812406549631309523

`lcm(2, A009531(A079251(n+3)))`
-/

namespace A079252.P4812406549631309523
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A009531 (A079251 (n + 3)).toNat)

end

end A079252.P4812406549631309523

namespace A079252

/-- `lcm(2, A009531(A079251(n+3)))` -/
def P4812406549631309523.Spec : Prop :=
  ∀ n, (P4812406549631309523.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P12110380620975510207

`∩[A079251(n+1), A092451(n)]`
-/

namespace A079252.P12110380620975510207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092451 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P12110380620975510207

namespace A079252

/-- `∩[A079251(n+1), A092451(n)]` -/
def P12110380620975510207.Spec : Prop :=
  ∀ n, (P12110380620975510207.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P7030531837932190264

`∩[A079251(n+1), A121538(n+1)]`
-/

namespace A079252.P7030531837932190264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121538 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P7030531837932190264

namespace A079252

/-- `∩[A079251(n+1), A121538(n+1)]` -/
def P7030531837932190264.Spec : Prop :=
  ∀ n, (P7030531837932190264.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P4390164606283220236

`∩[A079251(n+1), A080645(n+1)]`
-/

namespace A079252.P4390164606283220236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080645 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079252.P4390164606283220236

namespace A079252

/-- `∩[A079251(n+1), A080645(n+1)]` -/
def P4390164606283220236.Spec : Prop :=
  ∀ n, (P4390164606283220236.a n : ℤ) = A079252 (n + 1)

end A079252

/-! ## A079252.P8411196115260586918

`filter[A079251(n+1), A059841(#)]`
-/

namespace A079252.P8411196115260586918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A079252.P8411196115260586918

namespace A079252

/-- `filter[A079251(n+1), A059841(#)]` -/
def P8411196115260586918.Spec : Prop :=
  ∀ n, P8411196115260586918.a n = A079252 (n + 1)

end A079252

/-! ## A079252.P16170488535411258852

`filter[A079251(n+1), A135528(#)]`
-/

namespace A079252.P16170488535411258852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A079252.P16170488535411258852

namespace A079252

/-- `filter[A079251(n+1), A135528(#)]` -/
def P16170488535411258852.Spec : Prop :=
  ∀ n, P16170488535411258852.a n = A079252 (n + 1)

end A079252

/-! ## A079252.P12310424656267086241

`filter[A079251(n+1), A266591(#)]`
-/

namespace A079252.P12310424656267086241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A079252.P12310424656267086241

namespace A079252

/-- `filter[A079251(n+1), A266591(#)]` -/
def P12310424656267086241.Spec : Prop :=
  ∀ n, P12310424656267086241.a n = A079252 (n + 1)

end A079252

/-! ## A079252.P632942333940438937

`filter[A079251(n+1), A267704(#)]`
-/

namespace A079252.P632942333940438937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267704 (f1 j).toNat = 1) n)

end

end A079252.P632942333940438937

namespace A079252

/-- `filter[A079251(n+1), A267704(#)]` -/
def P632942333940438937.Spec : Prop :=
  ∀ n, P632942333940438937.a n = A079252 (n + 1)

end A079252

/-!
# A079253: a(n) is taken to be the smallest positive integer greater than a(n-1) which is consistent with the condition "n is a member of the sequence if and only if a(n) is even".

The programs for A079253, the canonical program `A079253.P15242631493155660978` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079253 has offset 0).

The definition of A079253 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079253.P15242631493155660978

`A079000(1+n)-1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A079253

/-- `A079000(1+n)-1` -/
def P15242631493155660978.Spec : Prop :=
  ∀ n, P15242631493155660978.a n = A079253 n

theorem P15242631493155660978.correct : P15242631493155660978.Spec := by
  intro n
  simp only [A079253]

end A079253

/-! ## A079253.P4520348242670718375

`comp[A079251(n+1)-1]`
-/

namespace A079253.P4520348242670718375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079251 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079253.P4520348242670718375

namespace A079253

/-- `comp[A079251(n+1)-1]` -/
def P4520348242670718375.Spec : Prop :=
  ∀ n, (P4520348242670718375.a n : ℤ) = A079253 n

end A079253

/-! ## A079253.P16018738738289732688

`row(C(A079000(n+1), 2))`
-/

namespace A079253.P16018738738289732688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A079000 (n + 1)).toNat 2)

end

end A079253.P16018738738289732688

namespace A079253

/-- `row(C(A079000(n+1), 2))` -/
def P16018738738289732688.Spec : Prop :=
  ∀ n, (P16018738738289732688.a n : ℤ) = A079253 n

end A079253

/-! ## A079253.P14760144653735874761

`A079948(n)+a(n-1)` with `a(0)=0`
-/

namespace A079253.P14760144653735874761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A079948 n + a (n - 1)

end

end A079253.P14760144653735874761

namespace A079253

/-- `A079948(n)+a(n-1)` -/
def P14760144653735874761.Spec : Prop :=
  ∀ n, P14760144653735874761.a n = A079253 n

end A079253

/-! ## A079253.P4846420196075912593

`abs(1-A079000(ϕ²-(ϕ-n)))`
-/

namespace A079253.P4846420196075912593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A079000 (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))).toNat|

end

end A079253.P4846420196075912593

namespace A079253

/-- `abs(1-A079000(ϕ²-(ϕ-n)))` -/
def P4846420196075912593.Spec : Prop :=
  ∀ n, P4846420196075912593.a n = A079253 n

end A079253

/-! ## A079253.P9003553422294898022

`∪[∑[A079948(n+1)], A002943(n)]`
-/

namespace A079253.P9003553422294898022
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079948 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002943 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A079253.P9003553422294898022

namespace A079253

/-- `∪[∑[A079948(n+1)], A002943(n)]` -/
def P9003553422294898022.Spec : Prop :=
  ∀ n, (P9003553422294898022.a n : ℤ) = A079253 n

end A079253

/-! ## A079253.P16805179229648406125

`A001478(n+1)+A079000(n+1)+n`
-/

namespace A079253.P16805179229648406125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A079000 (n + 1) + (n : ℤ))

end

end A079253.P16805179229648406125

namespace A079253

/-- `A001478(n+1)+A079000(n+1)+n` -/
def P16805179229648406125.Spec : Prop :=
  ∀ n, P16805179229648406125.a n = A079253 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16805179229648406125.correct : P16805179229648406125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079253] [A079253.P16805179229648406125.a, A079253.P15242631493155660978.a] [A001478, A001478.P11279598861711037921.a, A079000, A079000.P1314353409810898066.a, A079948, A079948.P13030321842741128819.a]

end A079253

/-! ## A079253.P12626319956337966979

`A080639(n+2)-2`
-/

namespace A079253.P12626319956337966979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080639 (n + 2) - 2

end

end A079253.P12626319956337966979

namespace A079253

/-- `A080639(n+2)-2` -/
def P12626319956337966979.Spec : Prop :=
  ∀ n, P12626319956337966979.a n = A079253 n

end A079253

/-! ## A079253.P7311924432583173403

`eq[2, A020639(A079000(n+1)+1)]`
-/

namespace A079253.P7311924432583173403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A079000 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A079253.P7311924432583173403

namespace A079253

/-- `eq[2, A020639(A079000(n+1)+1)]` -/
def P7311924432583173403.Spec : Prop :=
  ∀ n, (P7311924432583173403.a n : ℤ) = A079253 n

end A079253

/-! ## A079253.P1674458142879301448

`lt[2, A322312(A079000(n+1)+1)]`
-/

namespace A079253.P1674458142879301448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322312 (A079000 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A079253.P1674458142879301448

namespace A079253

/-- `lt[2, A322312(A079000(n+1)+1)]` -/
def P1674458142879301448.Spec : Prop :=
  ∀ n, (P1674458142879301448.a n : ℤ) = A079253 n

end A079253

/-! ## A079253.P5506741574105308103

`lt[2, A020639(A079000(n+1)+2)]`
-/

namespace A079253.P5506741574105308103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A079000 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A079253.P5506741574105308103

namespace A079253

/-- `lt[2, A020639(A079000(n+1)+2)]` -/
def P5506741574105308103.Spec : Prop :=
  ∀ n, (P5506741574105308103.a n : ℤ) = A079253 n

end A079253

/-! ## A079253.P13715077095459719290

`A023443(A079000(n+1))`
-/

namespace A079253.P13715077095459719290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A079000 (n + 1)).toNat

end

end A079253.P13715077095459719290

namespace A079253

/-- `A023443(A079000(n+1))` -/
def P13715077095459719290.Spec : Prop :=
  ∀ n, P13715077095459719290.a n = A079253 n

end A079253

/-! ## A079253.P3547898470059335568

`A023444(A080639(n+2))`
-/

namespace A079253.P3547898470059335568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A080639 (n + 2)).toNat

end

end A079253.P3547898470059335568

namespace A079253

/-- `A023444(A080639(n+2))` -/
def P3547898470059335568.Spec : Prop :=
  ∀ n, P3547898470059335568.a n = A079253 n

end A079253

/-!
# A079255: a(n) is taken to be the smallest positive integer greater than a(n-1) such that the condition "n is in the sequence if and only if a(n) is odd and a(n+1) is even" can be satisfied.

The programs for A079255, the canonical program `A079255.P4224529867862457493` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079255 has offset 1).

The definition of A079255 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A026363, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A079255.P4224529867862457493

`A026363(2*n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079255

/-- `A026363(2*n+1)` -/
def P4224529867862457493.Spec : Prop :=
  ∀ n, P4224529867862457493.a n = A079255 (n + 1)

theorem P4224529867862457493.correct : P4224529867862457493.Spec := by
  intro n
  simp only [A079255, Nat.add_sub_cancel]

end A079255

/-! ## A079255.P16336664967849800378

`A080428(n)+a(n-1)` with `a(0)=1`
-/

namespace A079255.P16336664967849800378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A080428 n + a (n - 1)

end

end A079255.P16336664967849800378

namespace A079255

/-- `A080428(n)+a(n-1)` -/
def P16336664967849800378.Spec : Prop :=
  ∀ n, P16336664967849800378.a n = A079255 (n + 1)

end A079255

/-! ## A079255.P12130808219272906112

`A080902(n+2)-3`
-/

namespace A079255.P12130808219272906112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080902 (n + 2) - 3

end

end A079255.P12130808219272906112

namespace A079255

/-- `A080902(n+2)-3` -/
def P12130808219272906112.Spec : Prop :=
  ∀ n, P12130808219272906112.a n = A079255 (n + 1)

end A079255

/-! ## A079255.P1603807973088339924

`A284753(Δ[n²])/2`
-/

namespace A079255.P1603807973088339924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284753 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A079255.P1603807973088339924

namespace A079255

/-- `A284753(Δ[n²])/2` -/
def P1603807973088339924.Spec : Prop :=
  ∀ n, P1603807973088339924.a n = (A079255 (n + 1) : ℚ)

end A079255

/-! ## A079255.P9363258798451321690

`ceil(A080903(2*n+1)/2)`
-/

namespace A079255.P9363258798451321690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A080903 (2 * n + 1) : ℚ) / 2⌉

end

end A079255.P9363258798451321690

namespace A079255

/-- `ceil(A080903(2*n+1)/2)` -/
def P9363258798451321690.Spec : Prop :=
  ∀ n, P9363258798451321690.a n = A079255 (n + 1)

end A079255

/-! ## A079255.P16130542713365179886

`ceil(A086398(2*n+1)/2)`
-/

namespace A079255.P16130542713365179886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A086398 (2 * n + 1) : ℚ) / 2⌉

end

end A079255.P16130542713365179886

namespace A079255

/-- `ceil(A086398(2*n+1)/2)` -/
def P16130542713365179886.Spec : Prop :=
  ∀ n, P16130542713365179886.a n = A079255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16130542713365179886.correct : P16130542713365179886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079255] [A079255.P16130542713365179886.a, A079255.P4224529867862457493.a] [A026363, A026363.P14993341173863048355.a, A086398, A086398.P7357814214744844564.a, A284753, A284753.P14921659165875602772.a]

end A079255

/-! ## A079255.P8984128500847585619

`A023445(A080902(n+2))`
-/

namespace A079255.P8984128500847585619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A080902 (n + 2)).toNat

end

end A079255.P8984128500847585619

namespace A079255

/-- `A023445(A080902(n+2))` -/
def P8984128500847585619.Spec : Prop :=
  ∀ n, P8984128500847585619.a n = A079255 (n + 1)

end A079255

/-! ## A079255.P2924210370214354244

`A004526(A284753(2*n+1))`
-/

namespace A079255.P2924210370214354244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A284753 (2 * n + 1)).toNat

end

end A079255.P2924210370214354244

namespace A079255

/-- `A004526(A284753(2*n+1))` -/
def P2924210370214354244.Spec : Prop :=
  ∀ n, P2924210370214354244.a n = A079255 (n + 1)

end A079255

/-! ## A079255.P11961354816371619591

`A004526(A026364(2*n+1))-n`
-/

namespace A079255.P11961354816371619591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A026364 (2 * n + 1)).toNat - (n : ℤ)

end

end A079255.P11961354816371619591

namespace A079255

/-- `A004526(A026364(2*n+1))-n` -/
def P11961354816371619591.Spec : Prop :=
  ∀ n, P11961354816371619591.a n = A079255 (n + 1)

end A079255

/-!
# A079256: a(n) is taken to be the smallest positive integer greater than a(n-1) which is consistent with the condition "n is a member of the sequence if and only if a(n) is a power of 2".

The programs for A079256, there is no canonical definition to state claims against.
-/

/-! ## A079256.P4393995824072668753

`∑[gcd(A291868(2*n+1), A291891(2*(n+4)))]`
-/

namespace A079256.P4393995824072668753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A291868 (2 * n + 1)) (A291891 (2 * (n + 4)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079256.P4393995824072668753

/-! ## A079256.P16219697062257478004

`lt[A079944(2*(n+2)), A079944(A001597(3*n+4))]`
-/

namespace A079256.P16219697062257478004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079944 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079944 (A001597 (3 * n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079256.P16219697062257478004

/-! ## A079256.P11426707158613307761

`∑[gcd(A116469(2*(n+2)), A344467(n+1))]`
-/

namespace A079256.P11426707158613307761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A116469 (2 * (n + 2))) (A344467 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079256.P11426707158613307761

/-! ## A079256.P14558377389269867220

`lt[A124774(n), A124758(A093772(n+1))]`
-/

namespace A079256.P14558377389269867220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124774 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124758 (A093772 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079256.P14558377389269867220

/-! ## A079256.P13459504117878521264

`lt[A072376(A339809(n)), A035327(n+3)]`
-/

namespace A079256.P13459504117878521264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072376 (A339809 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035327 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079256.P13459504117878521264

/-!
# A079259: a(n) is taken to be the smallest positive integer greater than a(n-1) such that the condition "n is in the sequence if and only if a(n) and a(n+1) are both odd" can be satisfied.

The programs for A079259, the canonical program `A079259.P2631864347333458662` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079259 has offset 1).

The definition of A079259 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079259.P2631864347333458662

`∑[(char[A283965(1+n)]+1)²]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A079259

/-- `∑[(char[A283965(1+n)]+1)²]` -/
def P2631864347333458662.Spec : Prop :=
  ∀ n, (P2631864347333458662.a n : ℤ) = A079259 (n + 1)

theorem P2631864347333458662.correct : P2631864347333458662.Spec := by
  intro n
  simp only [A079259, Nat.add_sub_cancel]

end A079259

/-! ## A079259.P15038810420675370593

`3*A284773(n+1)-2*(n+1)`
-/

namespace A079259.P15038810420675370593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A284773 (n + 1) - (2 * (n + 1) : ℤ)

end

end A079259.P15038810420675370593

namespace A079259

/-- `3*A284773(n+1)-2*(n+1)` -/
def P15038810420675370593.Spec : Prop :=
  ∀ n, P15038810420675370593.a n = A079259 (n + 1)

end A079259

/-! ## A079259.P17147787832982898877

`record[A038608(A286389(n))+n+1]`
-/

namespace A079259.P17147787832982898877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (A286389 n).toNat + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079259.P17147787832982898877

namespace A079259

/-- `record[A038608(A286389(n))+n+1]` -/
def P17147787832982898877.Spec : Prop :=
  ∀ n, P17147787832982898877.a n = A079259 (n + 1)

end A079259

/-! ## A079259.P111778089145933467

`A283965(A284773(n+1))`
-/

namespace A079259.P111778089145933467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283965 (A284773 (n + 1)).toNat

end

end A079259.P111778089145933467

namespace A079259

/-- `A283965(A284773(n+1))` -/
def P111778089145933467.Spec : Prop :=
  ∀ n, P111778089145933467.a n = A079259 (n + 1)

end A079259

/-! ## A079259.P4297888479098973094

`A016789(A284773(n+1))-A103517(n+1)`
-/

namespace A079259.P4297888479098973094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A284773 (n + 1)).toNat - A103517 (n + 1)

end

end A079259.P4297888479098973094

namespace A079259

/-- `A016789(A284773(n+1))-A103517(n+1)` -/
def P4297888479098973094.Spec : Prop :=
  ∀ n, P4297888479098973094.a n = A079259 (n + 1)

end A079259

/-! ## A079259.P16305628009935649633

`A016777(A284773(n+1))-A144396(n+1)`
-/

namespace A079259.P16305628009935649633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A284773 (n + 1)).toNat - A144396 (n + 1)

end

end A079259.P16305628009935649633

namespace A079259

/-- `A016777(A284773(n+1))-A144396(n+1)` -/
def P16305628009935649633.Spec : Prop :=
  ∀ n, P16305628009935649633.a n = A079259 (n + 1)

end A079259

/-!
# A079260: Characteristic function of primes of form 4n+1 (1 if n is prime of form 4n+1, 0 otherwise).

The programs for A079260, the canonical program `A079260.P10932770060488628179` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079260 has offset 1).

The definition of A079260 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079260.P5271077363629739729

`char[p?[4*n+1]-1]`
-/

namespace A079260.P5271077363629739729
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079260.P5271077363629739729

namespace A079260

/-- `char[p?[4*n+1]-1]` -/
def P5271077363629739729.Spec : Prop :=
  ∀ n, (P5271077363629739729.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P10932770060488628179

`∑{p}[and(-3, n+1), val(#, n+1)]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079260

/-- `∑{p}[and(-3, n+1), val(#, n+1)]` -/
def P10932770060488628179.Spec : Prop :=
  ∀ n, (P10932770060488628179.a n : ℤ) = A079260 (n + 1)

theorem P10932770060488628179.correct : P10932770060488628179.Spec := by
  intro n
  simp only [A079260, Nat.add_sub_cancel]

end A079260

/-! ## A079260.P9012949582416324030

`Δ[fp[p?[2*n+2*n+1]]]`
-/

namespace A079260.P9012949582416324030
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A079260.P9012949582416324030

namespace A079260

/-- `Δ[fp[p?[2*n+2*n+1]]]` -/
def P9012949582416324030.Spec : Prop :=
  ∀ n, P9012949582416324030.a n = A079260 (n + 1)

end A079260

/-! ## A079260.P9681892686848562112

`char[xor(1, p?[2*n+2*n+1])]`
-/

namespace A079260.P9681892686848562112
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A079260.P9681892686848562112

namespace A079260

/-- `char[xor(1, p?[2*n+2*n+1])]` -/
def P9681892686848562112.Spec : Prop :=
  ∀ n, (P9681892686848562112.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P3376104830146081075

`∑{p}[and(3, n+1)+n, val(#, n+1)]`
-/

namespace A079260.P3376104830146081075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 3 (n + 1) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p (n + 1)

end

end A079260.P3376104830146081075

namespace A079260

/-- `∑{p}[and(3, n+1)+n, val(#, n+1)]` -/
def P3376104830146081075.Spec : Prop :=
  ∀ n, (P3376104830146081075.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P8979004015123316880

`C(∑{p}[n+1, #%or(2, #)], n+1)`
-/

namespace A079260.P8979004015123316880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), p % Nat.lor 2 p) (n + 1)

end

end A079260.P8979004015123316880

namespace A079260

/-- `C(∑{p}[n+1, #%or(2, #)], n+1)` -/
def P8979004015123316880.Spec : Prop :=
  ∀ n, (P8979004015123316880.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P5426048184756947129

`C(C(2, ∑{e}[n+1, #]), 2)*char[4*n]`
-/

namespace A079260.P5426048184756947129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 * (if ∃ j, f2 j = n then 1 else 0)

end

end A079260.P5426048184756947129

namespace A079260

/-- `C(C(2, ∑{e}[n+1, #]), 2)*char[4*n]` -/
def P5426048184756947129.Spec : Prop :=
  ∀ n, (P5426048184756947129.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P9661855129743486998

`1-and(1, ∑[n])^∑{p}[1+n, C(#, n)]`
-/

namespace A079260.P9661855129743486998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n) : ℤ)

end

end A079260.P9661855129743486998

namespace A079260

/-- `1-and(1, ∑[n])^∑{p}[1+n, C(#, n)]` -/
def P9661855129743486998.Spec : Prop :=
  ∀ n, P9661855129743486998.a n = A079260 (n + 1)

end A079260

/-! ## A079260.P12816394231373012057

`C(C(C(2, ∑{e}[n+1, #]), 2), 1+n%4)`
-/

namespace A079260.P12816394231373012057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2) (1 + n % 4)

end

end A079260.P12816394231373012057

namespace A079260

/-- `C(C(C(2, ∑{e}[n+1, #]), 2), 1+n%4)` -/
def P12816394231373012057.Spec : Prop :=
  ∀ n, (P12816394231373012057.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P15391228596475199215

`ceil(val(ceil((n+1)*∏{p}[n+1, #/(n+3)]), 4)/(n+2))`
-/

namespace A079260.P15391228596475199215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.valuation ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (n + 3 : ℚ))⌉.toNat 4 : ℚ) / (n + 2 : ℚ)⌉

end

end A079260.P15391228596475199215

namespace A079260

/-- `ceil(val(ceil((n+1)*∏{p}[n+1, #/(n+3)]), 4)/(n+2))` -/
def P15391228596475199215.Spec : Prop :=
  ∀ n, P15391228596475199215.a n = A079260 (n + 1)

end A079260

/-! ## A079260.P14683133807493263264

`char[A152680(n+1)]`
-/

namespace A079260.P14683133807493263264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152680 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079260.P14683133807493263264

namespace A079260

/-- `char[A152680(n+1)]` -/
def P14683133807493263264.Spec : Prop :=
  ∀ n, (P14683133807493263264.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P4175041924385332540

`char[A250069(n+2)]`
-/

namespace A079260.P4175041924385332540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250069 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079260.P4175041924385332540

namespace A079260

/-- `char[A250069(n+2)]` -/
def P4175041924385332540.Spec : Prop :=
  ∀ n, (P4175041924385332540.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P412419679271113385

`A353479(3*(n+1))`
-/

namespace A079260.P412419679271113385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353479 (3 * (n + 1))

end

end A079260.P412419679271113385

namespace A079260

/-- `A353479(3*(n+1))` -/
def P412419679271113385.Spec : Prop :=
  ∀ n, P412419679271113385.a n = A079260 (n + 1)

end A079260

/-! ## A079260.P231937272232897271

`A353477(5*(n+1))`
-/

namespace A079260.P231937272232897271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353477 (5 * (n + 1))

end

end A079260.P231937272232897271

namespace A079260

/-- `A353477(5*(n+1))` -/
def P231937272232897271.Spec : Prop :=
  ∀ n, P231937272232897271.a n = A079260 (n + 1)

end A079260

/-! ## A079260.P15968286146376911055

`C(A055029(n+1), 2)`
-/

namespace A079260.P15968286146376911055
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A055029 (n + 1)).toNat 2

end

end A079260.P15968286146376911055

namespace A079260

/-- `C(A055029(n+1), 2)` -/
def P15968286146376911055.Spec : Prop :=
  ∀ n, (P15968286146376911055.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P6732344232022451245

`C(A055028(n+1), 8)`
-/

namespace A079260.P6732344232022451245
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A055028 (n + 1)).toNat 8

end

end A079260.P6732344232022451245

namespace A079260

/-- `C(A055028(n+1), 8)` -/
def P6732344232022451245.Spec : Prop :=
  ∀ n, (P6732344232022451245.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P9152355143776723671

`char[record[A163366(n+3)]]`
-/

namespace A079260.P9152355143776723671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163366 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079260.P9152355143776723671

namespace A079260

/-- `char[record[A163366(n+3)]]` -/
def P9152355143776723671.Spec : Prop :=
  ∀ n, (P9152355143776723671.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P1235288097579305857

`Δ[fp[A002144(n+1)]]`
-/

namespace A079260.P1235288097579305857
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A079260.P1235288097579305857

namespace A079260

/-- `Δ[fp[A002144(n+1)]]` -/
def P1235288097579305857.Spec : Prop :=
  ∀ n, P1235288097579305857.a n = A079260 (n + 1)

end A079260

/-! ## A079260.P10105594524203378101

`char[A280084(n+2)-1]`
-/

namespace A079260.P10105594524203378101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280084 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079260.P10105594524203378101

namespace A079260

/-- `char[A280084(n+2)-1]` -/
def P10105594524203378101.Spec : Prop :=
  ∀ n, (P10105594524203378101.a n : ℤ) = A079260 (n + 1)

end A079260

/-! ## A079260.P15079091356669742769

`C(A151763(n+1)+1, 2)`
-/

namespace A079260.P15079091356669742769
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A151763 (n + 1) + 1).toNat 2

end

end A079260.P15079091356669742769

namespace A079260

/-- `C(A151763(n+1)+1, 2)` -/
def P15079091356669742769.Spec : Prop :=
  ∀ n, (P15079091356669742769.a n : ℤ) = A079260 (n + 1)

end A079260

/-!
# A079261: Characteristic function of primes of form 4n+3 (1 if n is prime of form 4n+3, 0 otherwise).

The programs for A079261, the canonical program `A079261.P4898007176424435965` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079261 has offset 1).

The definition of A079261 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079261.P3540290188458804850

`∑{p}[or(3, n-1), val(#, n+1)]`
-/

namespace A079261.P3540290188458804850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, SequenceMachineLib.valuation p (n + 1)

end

end A079261.P3540290188458804850

namespace A079261

/-- `∑{p}[or(3, n-1), val(#, n+1)]` -/
def P3540290188458804850.Spec : Prop :=
  ∀ n, (P3540290188458804850.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P10324731221252085939

`C(∏{p}[1+n, #-1], or(2, n))`
-/

namespace A079261.P10324731221252085939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)).toNat (Nat.lor 2 n)

end

end A079261.P10324731221252085939

namespace A079261

/-- `C(∏{p}[1+n, #-1], or(2, n))` -/
def P10324731221252085939.Spec : Prop :=
  ∀ n, (P10324731221252085939.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P3139778849132361938

`C(n%4, 2^∑{e}[1+n, #])`
-/

namespace A079261.P3139778849132361938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n % 4) (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p))

end

end A079261.P3139778849132361938

namespace A079261

/-- `C(n%4, 2^∑{e}[1+n, #])` -/
def P3139778849132361938.Spec : Prop :=
  ∀ n, (P3139778849132361938.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P13217625871162737024

`and(∏{p}[1+n, C(#, n)]%2, ∑[n])`
-/

namespace A079261.P13217625871162737024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land ((∏ p ∈ Nat.primeFactors (f1 n), Nat.choose p n) % 2) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A079261.P13217625871162737024

namespace A079261

/-- `and(∏{p}[1+n, C(#, n)]%2, ∑[n])` -/
def P13217625871162737024.Spec : Prop :=
  ∀ n, (P13217625871162737024.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P6950804380299532124

`char[record[∏{p}[a(n-1)+4, #-1]]]` with `a(0)=3`
-/

namespace A079261.P6950804380299532124
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f3 =>
  f3 (n - 1) + 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079261.P6950804380299532124

namespace A079261

/-- `char[record[∏{p}[a(n-1)+4, #-1]]]` -/
def P6950804380299532124.Spec : Prop :=
  ∀ n, (P6950804380299532124.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P12618503452153059194

`val(gcd(n, ∏{p}[n+1, 1-#]), or(2, n))`
-/

namespace A079261.P12618503452153059194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Int.gcd (n : ℤ) (∏ p ∈ Nat.primeFactors (f1 n), (1 - (p : ℤ)))) (Nat.lor 2 n)

end

end A079261.P12618503452153059194

namespace A079261

/-- `val(gcd(n, ∏{p}[n+1, 1-#]), or(2, n))` -/
def P12618503452153059194.Spec : Prop :=
  ∀ n, (P12618503452153059194.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P7766486217497471300

`col((n*∑{e}[1+n, #]!%2)%4)`
-/

namespace A079261.P7766486217497471300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (n * (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) % 2) % 4)

end

end A079261.P7766486217497471300

namespace A079261

/-- `col((n*∑{e}[1+n, #]!%2)%4)` -/
def P7766486217497471300.Spec : Prop :=
  ∀ n, (P7766486217497471300.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P174712961928062208

`and(floor(n/2), ∏{p}[n+1, C(#, n)%2])`
-/

namespace A079261.P174712961928062208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌊(n : ℚ) / 2⌋ ((∏ p ∈ Nat.primeFactors (f1 n), Nat.choose p n % 2 : ℕ) : ℤ)

end

end A079261.P174712961928062208

namespace A079261

/-- `and(floor(n/2), ∏{p}[n+1, C(#, n)%2])` -/
def P174712961928062208.Spec : Prop :=
  ∀ n, P174712961928062208.a n = A079261 (n + 1)

end A079261

/-! ## A079261.P1620357964187667044

`C(C(2, ∑{e}[n+1, #]), 2)*char[4*n+2]`
-/

namespace A079261.P1620357964187667044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 * (if ∃ j, f2 j = n then 1 else 0)

end

end A079261.P1620357964187667044

namespace A079261

/-- `C(C(2, ∑{e}[n+1, #]), 2)*char[4*n+2]` -/
def P1620357964187667044.Spec : Prop :=
  ∀ n, (P1620357964187667044.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P4898007176424435965

`C(∑{e}[n+1, #], ∑{d}[n+1, #%or(3, #)]²)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079261

/-- `C(∑{e}[n+1, #], ∑{d}[n+1, #%or(3, #)]²)` -/
def P4898007176424435965.Spec : Prop :=
  ∀ n, (P4898007176424435965.a n : ℤ) = A079261 (n + 1)

theorem P4898007176424435965.correct : P4898007176424435965.Spec := by
  intro n
  simp only [A079261, Nat.add_sub_cancel]

end A079261

/-! ## A079261.P7148003992973173131

`C(floor((5*n+1)/4)%5, ∑{d}[n+1, gcd(2, #)])`
-/

namespace A079261.P7148003992973173131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.tmod ⌊(5 * n + 1 : ℚ) / 4⌋ 5).toNat (∑ d ∈ Nat.divisors (f1 n), Nat.gcd 2 d)

end

end A079261.P7148003992973173131

namespace A079261

/-- `C(floor((5*n+1)/4)%5, ∑{d}[n+1, gcd(2, #)])` -/
def P7148003992973173131.Spec : Prop :=
  ∀ n, (P7148003992973173131.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P5449431801623678288

`floor(∑{e}[n+1, #]^(4-n))*char[or(n, n-1)+n]`
-/

namespace A079261.P5449431801623678288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) ((n : ℤ) - 1) + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℚ) ^ (4 - (n : ℤ) : ℤ)⌋ * ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A079261.P5449431801623678288

namespace A079261

/-- `floor(∑{e}[n+1, #]^(4-n))*char[or(n, n-1)+n]` -/
def P5449431801623678288.Spec : Prop :=
  ∀ n, P5449431801623678288.a n = A079261 (n + 1)

end A079261

/-! ## A079261.P7020337654591544674

`char[A281664(n+2)]`
-/

namespace A079261.P7020337654591544674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281664 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079261.P7020337654591544674

namespace A079261

/-- `char[A281664(n+2)]` -/
def P7020337654591544674.Spec : Prop :=
  ∀ n, (P7020337654591544674.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P5401283380530995782

`A353477(3*(n+1))`
-/

namespace A079261.P5401283380530995782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353477 (3 * (n + 1))

end

end A079261.P5401283380530995782

namespace A079261

/-- `A353477(3*(n+1))` -/
def P5401283380530995782.Spec : Prop :=
  ∀ n, P5401283380530995782.a n = A079261 (n + 1)

end A079261

/-! ## A079261.P3596738062178199515

`A353479(5*(n+1))`
-/

namespace A079261.P3596738062178199515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353479 (5 * (n + 1))

end

end A079261.P3596738062178199515

namespace A079261

/-- `A353479(5*(n+1))` -/
def P3596738062178199515.Spec : Prop :=
  ∀ n, P3596738062178199515.a n = A079261 (n + 1)

end A079261

/-! ## A079261.P18328668675791205826

`char[record[A211173(n+1)]]`
-/

namespace A079261.P18328668675791205826
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211173 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079261.P18328668675791205826

namespace A079261

/-- `char[record[A211173(n+1)]]` -/
def P18328668675791205826.Spec : Prop :=
  ∀ n, (P18328668675791205826.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P10673162971602891262

`char[record[A177863(n+2)]]`
-/

namespace A079261.P10673162971602891262
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177863 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079261.P10673162971602891262

namespace A079261

/-- `char[record[A177863(n+2)]]` -/
def P10673162971602891262.Spec : Prop :=
  ∀ n, (P10673162971602891262.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P15879802837124615218

`char[record[A326047(n+3)]]`
-/

namespace A079261.P15879802837124615218
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326047 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079261.P15879802837124615218

namespace A079261

/-- `char[record[A326047(n+3)]]` -/
def P15879802837124615218.Spec : Prop :=
  ∀ n, (P15879802837124615218.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P17014539935606840935

`char[record[A000010(or(3, n))]]`
-/

namespace A079261.P17014539935606840935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Nat.lor 3 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079261.P17014539935606840935

namespace A079261

/-- `char[record[A000010(or(3, n))]]` -/
def P17014539935606840935.Spec : Prop :=
  ∀ n, (P17014539935606840935.a n : ℤ) = A079261 (n + 1)

end A079261

/-! ## A079261.P14762773659259195921

`Δ[fp[A002145(n+1)]]`
-/

namespace A079261.P14762773659259195921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A079261.P14762773659259195921

namespace A079261

/-- `Δ[fp[A002145(n+1)]]` -/
def P14762773659259195921.Spec : Prop :=
  ∀ n, P14762773659259195921.a n = A079261 (n + 1)

end A079261

/-!
# A079262: Octanacci numbers: a(0)=a(1)=...=a(6)=0, a(7)=1; for n >= 8, a(n) = Sum_{i=1..8} a(n-i).

The programs for A079262, the canonical program `A079262.P2136821458848240640` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079262 has offset 0).

The definition of A079262 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079262.P11578108489418376053

`ogf(x^7/(1-x-x^2-x^3-x^4-x^5-x^6-x^7-x^8))`
-/

namespace A079262.P11578108489418376053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 0, 1] [1, -1, -1, -1, -1, -1, -1, -1, -1] n

end

end A079262.P11578108489418376053

namespace A079262

/-- `ogf(x^7/(1-x-x^2-x^3-x^4-x^5-x^6-x^7-x^8))` -/
def P11578108489418376053.Spec : Prop :=
  ∀ n, P11578108489418376053.a n = A079262 n

/-- Found by the tactic `generating_function`. -/
theorem P11578108489418376053.correct : P11578108489418376053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079262, Nat.add_sub_cancel, A079262.P11578108489418376053.a, A079262.P2136821458848240640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079262

/-! ## A079262.P2136821458848240640

`2*a(n-1)-a(n-9)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=0, a(7)=1, a(8)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079262

/-- `2*a(n-1)-a(n-9)` -/
def P2136821458848240640.Spec : Prop :=
  ∀ n, P2136821458848240640.a n = A079262 n

theorem P2136821458848240640.correct : P2136821458848240640.Spec := by
  intro n
  simp only [A079262]

end A079262

/-! ## A079262.P17826622180353506573

`∑[A251672(abs(1-n))]`
-/

namespace A079262.P17826622180353506573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251672 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079262.P17826622180353506573

namespace A079262

/-- `∑[A251672(abs(1-n))]` -/
def P17826622180353506573.Spec : Prop :=
  ∀ n, P17826622180353506573.a n = A079262 n

end A079262

/-! ## A079262.P1508399381565045200

`A251745(n+1)-a(n-1)` with `a(0)=0`
-/

namespace A079262.P1508399381565045200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A251745 (n + 1) - a (n - 1)

end

end A079262.P1508399381565045200

namespace A079262

/-- `A251745(n+1)-a(n-1)` -/
def P1508399381565045200.Spec : Prop :=
  ∀ n, P1508399381565045200.a n = A079262 n

end A079262

/-! ## A079262.P686948826726993226

`∑[A251672(n)]-A251672(n)`
-/

namespace A079262.P686948826726993226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251672 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A251672 n

end

end A079262.P686948826726993226

namespace A079262

/-- `∑[A251672(n)]-A251672(n)` -/
def P686948826726993226.Spec : Prop :=
  ∀ n, P686948826726993226.a n = A079262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P686948826726993226.correct : P686948826726993226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079262] [A079262.P686948826726993226.f1, A079262.P686948826726993226.a, A079262.P2136821458848240640.a] [A251672, A251672.P9400077849588543496.a]

end A079262

/-! ## A079262.P15924687798747481504

`A251672(n+1)-A251740(n)`
-/

namespace A079262.P15924687798747481504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251672 (n + 1) - A251740 n

end

end A079262.P15924687798747481504

namespace A079262

/-- `A251672(n+1)-A251740(n)` -/
def P15924687798747481504.Spec : Prop :=
  ∀ n, P15924687798747481504.a n = A079262 n

/-- Found by the tactic `unfold_references`. -/
theorem P15924687798747481504.correct : P15924687798747481504.Spec := by
  intro n
  simp only [A079262, Nat.add_sub_cancel, A079262.P15924687798747481504.a, A079262.P2136821458848240640.a, A251672, A251672.P9400077849588543496.a, A251740, A251740.P8481188142973137277.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079262

/-! ## A079262.P11028340654500658260

`A251740(n+1)-A251741(n)`
-/

namespace A079262.P11028340654500658260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251740 (n + 1) - A251741 n

end

end A079262.P11028340654500658260

namespace A079262

/-- `A251740(n+1)-A251741(n)` -/
def P11028340654500658260.Spec : Prop :=
  ∀ n, P11028340654500658260.a n = A079262 n

end A079262

/-! ## A079262.P4009462523854872312

`A251741(n+1)-A251742(n)`
-/

namespace A079262.P4009462523854872312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251741 (n + 1) - A251742 n

end

end A079262.P4009462523854872312

namespace A079262

/-- `A251741(n+1)-A251742(n)` -/
def P4009462523854872312.Spec : Prop :=
  ∀ n, P4009462523854872312.a n = A079262 n

end A079262

/-! ## A079262.P7405577528642832883

`A251742(n+1)-A251744(n)`
-/

namespace A079262.P7405577528642832883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251742 (n + 1) - A251744 n

end

end A079262.P7405577528642832883

namespace A079262

/-- `A251742(n+1)-A251744(n)` -/
def P7405577528642832883.Spec : Prop :=
  ∀ n, P7405577528642832883.a n = A079262 n

end A079262

/-! ## A079262.P11147581317640027341

`A251744(n+1)-A251745(n)`
-/

namespace A079262.P11147581317640027341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251744 (n + 1) - A251745 n

end

end A079262.P11147581317640027341

namespace A079262

/-- `A251744(n+1)-A251745(n)` -/
def P11147581317640027341.Spec : Prop :=
  ∀ n, P11147581317640027341.a n = A079262 n

end A079262

/-! ## A079262.P9678006085722472513

`Δ[A123526(n+1)/7]`
-/

namespace A079262.P9678006085722472513
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123526 (n + 1) : ℚ) / 7

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079262.P9678006085722472513

namespace A079262

/-- `Δ[A123526(n+1)/7]` -/
def P9678006085722472513.Spec : Prop :=
  ∀ n, P9678006085722472513.a n = (A079262 n : ℚ)

end A079262

/-!
# A079263: Number of constrained mixed models with n factors.

The programs for A079263, there is no canonical definition to state claims against.
-/

/-! ## A079263.P3859565430783408973

`A261231(8^n)+∑{d}[n+1, #]`
-/

namespace A079263.P3859565430783408973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261231 (8 ^ n) + ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A079263.P3859565430783408973

/-!
# A079265: Number of antisymmetric transitive binary relations on n unlabeled points.

The programs for A079265, there is no canonical definition to state claims against.
-/

/-! ## A079265.P11095057636163478350

`∑[A278288((2*n+1)*a(n-1))+n]` with `a(0)=1, a(1)=1`
-/

namespace A079265.P11095057636163478350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A278288 ((2 * n + 1 : ℤ) * f1 (n - 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079265.P11095057636163478350

/-! ## A079265.P17355198731662935112

`A003601(A144272(n))+A000045(n)`
-/

namespace A079265.P17355198731662935112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (A144272 n).toNat + A000045 n

end

end A079265.P17355198731662935112

/-!
# A079266: Subprimorials, extrapolation from primorials by analogy with subfactorials.

The programs for A079266, there is no canonical definition to state claims against.
-/

/-! ## A079266.P5170631332883212425

`round(∏[eq[n, ∏{d}[n, #]]]/e)`
-/

namespace A079266.P5170631332883212425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.exp 1)

end

end A079266.P5170631332883212425

/-! ## A079266.P10294603943187640825

`round(A002110(n)/e)`
-/

namespace A079266.P10294603943187640825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A002110 n : ℝ) / Real.exp 1)

end

end A079266.P10294603943187640825

/-! ## A079266.P2845432842177328150

`round(∏[A008578(n+1)]/e)`
-/

namespace A079266.P2845432842177328150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ) / Real.exp 1)

end

end A079266.P2845432842177328150

/-!
# A079267: d(n,s) = number of perfect matchings on {1, 2, ..., 2*n} with s short pairs.

The programs for A079267, there is no canonical definition to state claims against.
-/

/-! ## A079267.P7716124508863524055

`A193639(n)/A000165(∑[char[∑[n+1]]])`
-/

namespace A079267.P7716124508863524055
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193639 n : ℚ) / (A000165 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A079267.P7716124508863524055

/-!
# A079268: Triangle read by rows: d(n,k) = number of decreasing labeled trees with n nodes and largest leaf <= k, for 1 <= k <= n.

The programs for A079268, there is no canonical definition to state claims against.
-/

/-! ## A079268.P13046711842042756902

`or(1, A025682(A348622(n)))`
-/

namespace A079268.P13046711842042756902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A025682 (A348622 n).toNat)

end

end A079268.P13046711842042756902

/-! ## A079268.P8880374435433155261

`or(A059718(n), A059753(A059718(n)))`
-/

namespace A079268.P8880374435433155261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A059718 n) (A059753 (A059718 n).toNat)

end

end A079268.P8880374435433155261

/-! ## A079268.P2145876979993973376

`or(A172049(A193560(n)), A193560(n))`
-/

namespace A079268.P2145876979993973376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A172049 (A193560 n).toNat) (A193560 n)

end

end A079268.P2145876979993973376

/-!
# A079269: Define b by b(1) = 1 and for n>1, b(n) = b(n-1)+1/(1+1/b(n-1)); sequence gives numerator of b(n).

The programs for A079269, there is no canonical definition to state claims against.
-/

/-! ## A079269.P14962262142454648066

`A080582(n+1)-A079278(n+1)`
-/

namespace A079269.P14962262142454648066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080582 (n + 1) - A079278 (n + 1)

end

end A079269.P14962262142454648066

/-! ## A079269.P11907033260772627531

`A080581(n+1)-(A079278(n+1)+A079278(n+1))`
-/

namespace A079269.P11907033260772627531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080581 (n + 1) - (A079278 (n + 1) + A079278 (n + 1))

end

end A079269.P11907033260772627531

/-! ## A079269.P1355710118578032952

`∏[A080581(n+1)]/A080581(n+1)`
-/

namespace A079269.P1355710118578032952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080581 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A080581 (n + 1) : ℚ)

end

end A079269.P1355710118578032952

/-!
# A079271: a(n) = 4 * a(n-1) * (3^(2^(n-1))-a(n-1)) with a(0)=1.

The programs for A079271, the canonical program `A079271.P7618526179527269187` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079271 has offset 0).

The definition of A079271 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079271.P7618526179527269187

`4*a(n-1)*(3^2^(n-1)-a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079271

/-- `4*a(n-1)*(3^2^(n-1)-a(n-1))` -/
def P7618526179527269187.Spec : Prop :=
  ∀ n, P7618526179527269187.a n = (A079271 n : ℝ)

end A079271

/-!
# A079272: a(n) = ((2n+1)*3^n - 1)/2.

The programs for A079272, the canonical program `A079272.P9604116405784123362` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079272 has offset 1).

The definition of A079272 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((2*(n+1)+1)*3^(n+1)-1)/2` (program `A079272.P10630378898295888850`, by `A079272.P10630378898295888850.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079272.P4802434304309254318

`ogf((4-6x)/(1-7x+15x^2-9x^3))`
-/

namespace A079272.P4802434304309254318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -6] [1, -7, 15, -9] n

end

end A079272.P4802434304309254318

namespace A079272

/-- `ogf((4-6x)/(1-7x+15x^2-9x^3))` -/
def P4802434304309254318.Spec : Prop :=
  ∀ n, P4802434304309254318.a n = A079272 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4802434304309254318.correct : P4802434304309254318.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079272, Nat.add_sub_cancel, A079272.P4802434304309254318.a, A079272.P9604116405784123362.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079272

/-! ## A079272.P10630378898295888850

`((2*(n+1)+1)*3^(n+1)-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A079272.P10630378898295888850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) + 1) * 3 ^ (n + 1) : ℤ) - 1 : ℚ) / 2

end

end A079272.P10630378898295888850

namespace A079272

/-- `((2*(n+1)+1)*3^(n+1)-1)/2` -/
def P10630378898295888850.Spec : Prop :=
  ∀ n, P10630378898295888850.a n = (A079272 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10630378898295888850.correct : P10630378898295888850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A079272, Nat.add_sub_cancel, A079272.P10630378898295888850.a, A079272.P9604116405784123362.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A079272, Nat.add_sub_cancel, A079272.P10630378898295888850.a, A079272.P9604116405784123362.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A079272

/-! ## A079272.P9604116405784123362

`7*a(n-1)-15*a(n-2)+9*a(n-3)` with `a(0)=4, a(1)=22, a(2)=94`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079272

/-- `7*a(n-1)-15*a(n-2)+9*a(n-3)` -/
def P9604116405784123362.Spec : Prop :=
  ∀ n, P9604116405784123362.a n = A079272 (n + 1)

theorem P9604116405784123362.correct : P9604116405784123362.Spec := by
  intro n
  simp only [A079272, Nat.add_sub_cancel]

end A079272

/-! ## A079272.P17654179395752536971

`∑[ogf((4-6x)/(1-6x+9x^2))]`
-/

namespace A079272.P17654179395752536971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -6] [1, -6, 9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P17654179395752536971

namespace A079272

/-- `∑[ogf((4-6x)/(1-6x+9x^2))]` -/
def P17654179395752536971.Spec : Prop :=
  ∀ n, P17654179395752536971.a n = A079272 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17654179395752536971.correct : P17654179395752536971.Spec := by
  sequence_tactic Tactics.keepers_merged [A079272] [A079272.P17654179395752536971.f1, A079272.P17654179395752536971.a, A079272.P9604116405784123362.a] []

end A079272

/-! ## A079272.P10062790455522089485

`∑[(n+2)*lcm(2, 3^n)]`
-/

namespace A079272.P10062790455522089485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * Nat.lcm 2 (3 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P10062790455522089485

namespace A079272

/-- `∑[(n+2)*lcm(2, 3^n)]` -/
def P10062790455522089485.Spec : Prop :=
  ∀ n, (P10062790455522089485.a n : ℤ) = A079272 (n + 1)

end A079272

/-! ## A079272.P13636863569557187733

`Δ[n*∑[3*a(n-1)]]` with `a(0)=1`
-/

namespace A079272.P13636863569557187733
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A079272.P13636863569557187733

namespace A079272

/-- `Δ[n*∑[3*a(n-1)]]` -/
def P13636863569557187733.Spec : Prop :=
  ∀ n, P13636863569557187733.a n = A079272 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13636863569557187733.correct : P13636863569557187733.Spec := by
  sequence_tactic Tactics.keepers_merged [A079272] [A079272.P13636863569557187733.f2, A079272.P13636863569557187733.f1, A079272.P13636863569557187733.a, A079272.P9604116405784123362.a] []

end A079272

/-! ## A079272.P5390775336044013561

`∑{#}[n, 3^#+3^(n+1)]`
-/

namespace A079272.P5390775336044013561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 ^ k + 3 ^ (n + 1))

end

end A079272.P5390775336044013561

namespace A079272

/-- `∑{#}[n, 3^#+3^(n+1)]` -/
def P5390775336044013561.Spec : Prop :=
  ∀ n, (P5390775336044013561.a n : ℤ) = A079272 (n + 1)

end A079272

/-! ## A079272.P2388268962071766481

`∑[(n+2)*2*or(1, 3^n)]`
-/

namespace A079272.P2388268962071766481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (2 * Nat.lor 1 (3 ^ n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P2388268962071766481

namespace A079272

/-- `∑[(n+2)*2*or(1, 3^n)]` -/
def P2388268962071766481.Spec : Prop :=
  ∀ n, (P2388268962071766481.a n : ℤ) = A079272 (n + 1)

end A079272

/-! ## A079272.P5144814512083929296

`∑[(n+2)*3^n/tan(acot(2))]`
-/

namespace A079272.P5144814512083929296
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℝ) * ((3 ^ n : ℝ) / Real.tan (SequenceMachineLib.acot (2 : ℝ)))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P5144814512083929296

namespace A079272

/-- `∑[(n+2)*3^n/tan(acot(2))]` -/
def P5144814512083929296.Spec : Prop :=
  ∀ n, P5144814512083929296.a n = (A079272 (n + 1) : ℝ)

end A079272

/-! ## A079272.P6668415682359979382

`3*(a(n-1)+3^n)+1` with `a(0)=4`
-/

namespace A079272.P6668415682359979382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  3 * (a (n - 1) + 3 ^ n) + 1

end

end A079272.P6668415682359979382

namespace A079272

/-- `3*(a(n-1)+3^n)+1` -/
def P6668415682359979382.Spec : Prop :=
  ∀ n, (P6668415682359979382.a n : ℤ) = A079272 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6668415682359979382.correct : P6668415682359979382.Spec := by
  sequence_tactic Tactics.keepers_merged [A079272] [A079272.P6668415682359979382.a, A079272.P9604116405784123362.a] []

end A079272

/-! ## A079272.P10944851098060834479

`∑[(n+2)*xor(1, 2*3^n+1)]`
-/

namespace A079272.P10944851098060834479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * Nat.xor 1 (2 * 3 ^ n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P10944851098060834479

namespace A079272

/-- `∑[(n+2)*xor(1, 2*3^n+1)]` -/
def P10944851098060834479.Spec : Prop :=
  ∀ n, (P10944851098060834479.a n : ℤ) = A079272 (n + 1)

end A079272

/-! ## A079272.P7980012659626405525

`∑[(3/(n+1)+3)*a(n-1)]` with `a(0)=4`
-/

namespace A079272.P7980012659626405525
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [4] fun n f1 =>
  (3 / (n + 1 : ℚ) + 3) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P7980012659626405525

namespace A079272

/-- `∑[(3/(n+1)+3)*a(n-1)]` -/
def P7980012659626405525.Spec : Prop :=
  ∀ n, P7980012659626405525.a n = (A079272 (n + 1) : ℚ)

end A079272

/-! ## A079272.P11677049345868665628

`∑[A027261(n+1)]`
-/

namespace A079272.P11677049345868665628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027261 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P11677049345868665628

namespace A079272

/-- `∑[A027261(n+1)]` -/
def P11677049345868665628.Spec : Prop :=
  ∀ n, P11677049345868665628.a n = A079272 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11677049345868665628.correct : P11677049345868665628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079272] [A079272.P11677049345868665628.f1, A079272.P11677049345868665628.a, A079272.P9604116405784123362.a] [A027261, A027261.P6808650977396239567.a]

end A079272

/-! ## A079272.P5555707220433626986

`∑[A159715(n+2)]`
-/

namespace A079272.P5555707220433626986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159715 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P5555707220433626986

namespace A079272

/-- `∑[A159715(n+2)]` -/
def P5555707220433626986.Spec : Prop :=
  ∀ n, P5555707220433626986.a n = A079272 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5555707220433626986.correct : P5555707220433626986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079272] [A079272.P5555707220433626986.f1, A079272.P5555707220433626986.a, A079272.P9604116405784123362.a] [A159715, A159715.P7674003241616951973.a]

end A079272

/-! ## A079272.P2075642716714686351

`floor(A124647(n+1)/2)`
-/

namespace A079272.P2075642716714686351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A124647 (n + 1) : ℚ) / 2⌋

end

end A079272.P2075642716714686351

namespace A079272

/-- `floor(A124647(n+1)/2)` -/
def P2075642716714686351.Spec : Prop :=
  ∀ n, P2075642716714686351.a n = A079272 (n + 1)

end A079272

/-! ## A079272.P16017801239415889525

`∑[2*A288834(n+1)]`
-/

namespace A079272.P16017801239415889525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288834 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P16017801239415889525

namespace A079272

/-- `∑[2*A288834(n+1)]` -/
def P16017801239415889525.Spec : Prop :=
  ∀ n, P16017801239415889525.a n = A079272 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16017801239415889525.correct : P16017801239415889525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079272] [A079272.P16017801239415889525.f1, A079272.P16017801239415889525.a, A079272.P9604116405784123362.a] [A288834, A288834.P11438510228507860857.a]

end A079272

/-! ## A079272.P11190046082714770009

`∑[A212697(n+2)/3]`
-/

namespace A079272.P11190046082714770009
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212697 (n + 2) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P11190046082714770009

namespace A079272

/-- `∑[A212697(n+2)/3]` -/
def P11190046082714770009.Spec : Prop :=
  ∀ n, P11190046082714770009.a n = (A079272 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11190046082714770009.correct : P11190046082714770009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079272] [A079272.P11190046082714770009.f1, A079272.P11190046082714770009.a, A079272.P9604116405784123362.a] [A212697, A212697.P17163374785619925015.a]

end A079272

/-! ## A079272.P4151222090429434339

`Δ[n*A003462(n+1)]`
-/

namespace A079272.P4151222090429434339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A003462 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079272.P4151222090429434339

namespace A079272

/-- `Δ[n*A003462(n+1)]` -/
def P4151222090429434339.Spec : Prop :=
  ∀ n, P4151222090429434339.a n = A079272 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4151222090429434339.correct : P4151222090429434339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079272] [A079272.P4151222090429434339.f1, A079272.P4151222090429434339.a, A079272.P9604116405784123362.a] [A003462, A003462.P13985754852886705544.a]

end A079272

/-! ## A079272.P8556192670384758057

`∑[(n+2)*A008776(n)]`
-/

namespace A079272.P8556192670384758057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A008776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079272.P8556192670384758057

namespace A079272

/-- `∑[(n+2)*A008776(n)]` -/
def P8556192670384758057.Spec : Prop :=
  ∀ n, P8556192670384758057.a n = A079272 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8556192670384758057.correct : P8556192670384758057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079272] [A079272.P8556192670384758057.f1, A079272.P8556192670384758057.a, A079272.P9604116405784123362.a] [A008776, A008776.P11088121667404015999.a]

end A079272

/-! ## A079272.P15795691230277925398

`Δ[n*A261547(n+1)]`
-/

namespace A079272.P15795691230277925398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A261547 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079272.P15795691230277925398

namespace A079272

/-- `Δ[n*A261547(n+1)]` -/
def P15795691230277925398.Spec : Prop :=
  ∀ n, P15795691230277925398.a n = A079272 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15795691230277925398.correct : P15795691230277925398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079272] [A079272.P15795691230277925398.f1, A079272.P15795691230277925398.a, A079272.P9604116405784123362.a] [A261547, A261547.P10609432847933636692.a]

end A079272

/-!
# A079273: Octo numbers (a polygonal sequence): a(n) = 5*n^2 - 6*n + 2 = (n-1)^2 + (2*n-1)^2.

The programs for A079273, the canonical program `A079273.P5421003371963778323` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079273 has offset 1).

The definition of A079273 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²+(2*(n+1)-1)²` (program `A079273.P5421003371963778323`, by `A079273.P5421003371963778323.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079273.P16101276216318280814

`ogf((1+7x+2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A079273.P16101276216318280814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 2] [1, -3, 3, -1] n

end

end A079273.P16101276216318280814

namespace A079273

/-- `ogf((1+7x+2x^2)/(1-3x+3x^2-x^3))` -/
def P16101276216318280814.Spec : Prop :=
  ∀ n, P16101276216318280814.a n = A079273 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16101276216318280814.correct : P16101276216318280814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079273, Nat.add_sub_cancel, A079273.P16101276216318280814.a, A079273.P5421003371963778323.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079273

/-! ## A079273.P16204996973899306994

`10*n+a(n-1)-1` with `a(0)=1`
-/

namespace A079273.P16204996973899306994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (10 * n : ℤ) + a (n - 1) - 1

end

end A079273.P16204996973899306994

namespace A079273

/-- `10*n+a(n-1)-1` -/
def P16204996973899306994.Spec : Prop :=
  ∀ n, P16204996973899306994.a n = A079273 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P16204996973899306994.correct : P16204996973899306994.Spec := by
  intro n
  induction n with
  | zero => simp [A079273, A079273.P16204996973899306994.a, A079273.P5421003371963778323.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A079273, Nat.add_sub_cancel, A079273.P16204996973899306994.a, A079273.P5421003371963778323.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A079273

/-! ## A079273.P5421003371963778323

`n²+(2*(n+1)-1)²`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079273

/-- `n²+(2*(n+1)-1)²` -/
def P5421003371963778323.Spec : Prop :=
  ∀ n, P5421003371963778323.a n = A079273 (n + 1)

theorem P5421003371963778323.correct : P5421003371963778323.Spec := by
  intro n
  simp only [A079273, Nat.add_sub_cancel]

end A079273

/-! ## A079273.P3557209431374853797

`5*(n+1)²-6*(n+1)+2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A079273.P3557209431374853797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) ^ 2 : ℤ) - (6 * (n + 1) : ℤ) + 2

end

end A079273.P3557209431374853797

namespace A079273

/-- `5*(n+1)²-6*(n+1)+2` -/
def P3557209431374853797.Spec : Prop :=
  ∀ n, P3557209431374853797.a n = A079273 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3557209431374853797.correct : P3557209431374853797.Spec := by
  intro n
  simp only [A079273, Nat.add_sub_cancel, A079273.P3557209431374853797.a, A079273.P5421003371963778323.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A079273

/-! ## A079273.P17190478312457811217

`or(1, ∑[10*n])-n`
-/

namespace A079273.P17190478312457811217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - (n : ℤ)

end

end A079273.P17190478312457811217

namespace A079273

/-- `or(1, ∑[10*n])-n` -/
def P17190478312457811217.Spec : Prop :=
  ∀ n, P17190478312457811217.a n = A079273 (n + 1)

end A079273

/-! ## A079273.P6048236478109769241

`xor(1, ∑[10*n])-n`
-/

namespace A079273.P6048236478109769241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - (n : ℤ)

end

end A079273.P6048236478109769241

namespace A079273

/-- `xor(1, ∑[10*n])-n` -/
def P6048236478109769241.Spec : Prop :=
  ∀ n, P6048236478109769241.a n = A079273 (n + 1)

end A079273

/-! ## A079273.P8199066501270934755

`record[xor(1, n)²]+n²`
-/

namespace A079273.P8199066501270934755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + n ^ 2

end

end A079273.P8199066501270934755

namespace A079273

/-- `record[xor(1, n)²]+n²` -/
def P8199066501270934755.Spec : Prop :=
  ∀ n, (P8199066501270934755.a n : ℤ) = A079273 (n + 1)

end A079273

/-! ## A079273.P578338181580267966

`∑[a(n-1)+10]` with `a(0)=1, a(1)=9`
-/

namespace A079273.P578338181580267966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079273.P578338181580267966

namespace A079273

/-- `∑[a(n-1)+10]` -/
def P578338181580267966.Spec : Prop :=
  ∀ n, (P578338181580267966.a n : ℤ) = A079273 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P578338181580267966.correct : P578338181580267966.Spec := by
  sequence_tactic Tactics.keepers_merged [A079273] [A079273.P578338181580267966.f1, A079273.P578338181580267966.a, A079273.P5421003371963778323.a] []

end A079273

/-! ## A079273.P7823952292111595473

`or(1, 2*n)²+n²`
-/

namespace A079273.P7823952292111595473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * n) ^ 2 + n ^ 2

end

end A079273.P7823952292111595473

namespace A079273

/-- `or(1, 2*n)²+n²` -/
def P7823952292111595473.Spec : Prop :=
  ∀ n, (P7823952292111595473.a n : ℤ) = A079273 (n + 1)

end A079273

/-! ## A079273.P4368472921348536893

`xor(1, 2*n)²+n²`
-/

namespace A079273.P4368472921348536893
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * n) ^ 2 + n ^ 2

end

end A079273.P4368472921348536893

namespace A079273

/-- `xor(1, 2*n)²+n²` -/
def P4368472921348536893.Spec : Prop :=
  ∀ n, (P4368472921348536893.a n : ℤ) = A079273 (n + 1)

end A079273

/-! ## A079273.P9629976416883208768

`∑[ogf((1+7x+2x^2)/(1-2x+x^2))]`
-/

namespace A079273.P9629976416883208768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079273.P9629976416883208768

namespace A079273

/-- `∑[ogf((1+7x+2x^2)/(1-2x+x^2))]` -/
def P9629976416883208768.Spec : Prop :=
  ∀ n, P9629976416883208768.a n = A079273 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9629976416883208768.correct : P9629976416883208768.Spec := by
  sequence_tactic Tactics.keepers_merged [A079273] [A079273.P9629976416883208768.f1, A079273.P9629976416883208768.a, A079273.P5421003371963778323.a] []

end A079273

/-! ## A079273.P4163392370274620936

`2-∑[a(n-1)-10]` with `a(0)=1`
-/

namespace A079273.P4163392370274620936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079273.P4163392370274620936

namespace A079273

/-- `2-∑[a(n-1)-10]` -/
def P4163392370274620936.Spec : Prop :=
  ∀ n, P4163392370274620936.a n = A079273 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4163392370274620936.correct : P4163392370274620936.Spec := by
  sequence_tactic Tactics.keepers_merged [A079273] [A079273.P4163392370274620936.f1, A079273.P4163392370274620936.a, A079273.P5421003371963778323.a] []

end A079273

/-! ## A079273.P9324305932114129804

`10*C(n+1, 2)-(n-1)`
-/

namespace A079273.P9324305932114129804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 * Nat.choose (n + 1) 2 : ℤ) - ((n : ℤ) - 1)

end

end A079273.P9324305932114129804

namespace A079273

/-- `10*C(n+1, 2)-(n-1)` -/
def P9324305932114129804.Spec : Prop :=
  ∀ n, P9324305932114129804.a n = A079273 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9324305932114129804.correct : P9324305932114129804.Spec := by
  intro n
  simp only [A079273, Nat.add_sub_cancel, A079273.P9324305932114129804.a, A079273.P5421003371963778323.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A079273

/-! ## A079273.P5155061969105214719

`abs(5*lcm(n, n+1)-(n-1))`
-/

namespace A079273.P5155061969105214719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(5 * Nat.lcm n (n + 1) : ℤ) - ((n : ℤ) - 1)|

end

end A079273.P5155061969105214719

namespace A079273

/-- `abs(5*lcm(n, n+1)-(n-1))` -/
def P5155061969105214719.Spec : Prop :=
  ∀ n, P5155061969105214719.a n = A079273 (n + 1)

end A079273

/-! ## A079273.P14987211111265818799

`(A016874(n)+1)/5`
-/

namespace A079273.P14987211111265818799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016874 n + 1 : ℚ) / 5

end

end A079273.P14987211111265818799

namespace A079273

/-- `(A016874(n)+1)/5` -/
def P14987211111265818799.Spec : Prop :=
  ∀ n, P14987211111265818799.a n = (A079273 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14987211111265818799.correct : P14987211111265818799.Spec := by
  intro n
  simp only [A079273, Nat.add_sub_cancel, A079273.P14987211111265818799.a, A079273.P5421003371963778323.a, A016874, A016874.P17500456718272948104.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079273

/-! ## A079273.P16666073160798521502

`A027849(n)/(n+1)`
-/

namespace A079273.P16666073160798521502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027849 n : ℚ) / (n + 1 : ℚ)

end

end A079273.P16666073160798521502

namespace A079273

/-- `A027849(n)/(n+1)` -/
def P16666073160798521502.Spec : Prop :=
  ∀ n, P16666073160798521502.a n = (A079273 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16666073160798521502.correct : P16666073160798521502.Spec := by
  intro n
  simp only [A079273, Nat.add_sub_cancel, A079273.P16666073160798521502.a, A079273.P5421003371963778323.a, A027849, A027849.P11589793859807254720.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079273

/-! ## A079273.P10403714982814281799

`A195029(n)%A001504(n)`
-/

namespace A079273.P10403714982814281799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195029 n) (A001504 n)

end

end A079273.P10403714982814281799

namespace A079273

/-- `A195029(n)%A001504(n)` -/
def P10403714982814281799.Spec : Prop :=
  ∀ n, P10403714982814281799.a n = A079273 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10403714982814281799.correct : P10403714982814281799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079273] [A079273.P10403714982814281799.a, A079273.P5421003371963778323.a] [A001504, A001504.P13639601878872911563.a, A195029, A195029.P17234173253790920458.a]

end A079273

/-! ## A079273.P8419110983046126676

`xor(A010684(n), A135705(n))`
-/

namespace A079273.P8419110983046126676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010684 n) (A135705 n)

end

end A079273.P8419110983046126676

namespace A079273

/-- `xor(A010684(n), A135705(n))` -/
def P8419110983046126676.Spec : Prop :=
  ∀ n, P8419110983046126676.a n = A079273 (n + 1)

end A079273

/-! ## A079273.P5060296014352158814

`A062938(n)%A229013(n+1)`
-/

namespace A079273.P5060296014352158814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062938 n) (A229013 (n + 1))

end

end A079273.P5060296014352158814

namespace A079273

/-- `A062938(n)%A229013(n+1)` -/
def P5060296014352158814.Spec : Prop :=
  ∀ n, P5060296014352158814.a n = A079273 (n + 1)

end A079273

/-! ## A079273.P15958885870929312818

`A175110(n)%A157914(n+1)`
-/

namespace A079273.P15958885870929312818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175110 n) (A157914 (n + 1))

end

end A079273.P15958885870929312818

namespace A079273

/-- `A175110(n)%A157914(n+1)` -/
def P15958885870929312818.Spec : Prop :=
  ∀ n, P15958885870929312818.a n = A079273 (n + 1)

end A079273

/-!
# A079274: Number of divisors associated with the cyclic cases within the n-th group of least prime signatures.

The programs for A079274, there is no canonical definition to state claims against.
-/

/-! ## A079274.P14047869995500830928

`A079308(∑[n+1]+2)/3`
-/

namespace A079274.P14047869995500830928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079308 (∑ j ∈ Finset.range (n + 1), f1 j + 2) : ℚ) / 3

end

end A079274.P14047869995500830928

/-!
# A079275: Number of divisors of n that are semiprimes with distinct factors.

The programs for A079275, the canonical program `A079275.P13384608062085188173` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079275 has offset 1).

The definition of A079275 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079275.P13384608062085188173

`C(A001221(n+1), 2)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079275

/-- `C(A001221(n+1), 2)` -/
def P13384608062085188173.Spec : Prop :=
  ∀ n, (P13384608062085188173.a n : ℤ) = A079275 (n + 1)

theorem P13384608062085188173.correct : P13384608062085188173.Spec := by
  intro n
  simp only [A079275, Nat.add_sub_cancel]

end A079275

/-! ## A079275.P6430200692939863206

`∑{d}[n+1, A280710(#)]`
-/

namespace A079275.P6430200692939863206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A280710 d

end

end A079275.P6430200692939863206

namespace A079275

/-- `∑{d}[n+1, A280710(#)]` -/
def P6430200692939863206.Spec : Prop :=
  ∀ n, P6430200692939863206.a n = A079275 (n + 1)

end A079275

/-! ## A079275.P5594670519178728943

`A001221(n+1)*(A001221(n+1)-1)/2`
-/

namespace A079275.P5594670519178728943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001221 (n + 1) * (A001221 (n + 1) - 1) : ℚ) / 2

end

end A079275.P5594670519178728943

namespace A079275

/-- `A001221(n+1)*(A001221(n+1)-1)/2` -/
def P5594670519178728943.Spec : Prop :=
  ∀ n, P5594670519178728943.a n = (A079275 (n + 1) : ℚ)

end A079275

/-! ## A079275.P17923990517227910735

`C(∑{p}[1+n, gcd(n, #)], 2)`
-/

namespace A079275.P17923990517227910735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p) 2

end

end A079275.P17923990517227910735

namespace A079275

/-- `C(∑{p}[1+n, gcd(n, #)], 2)` -/
def P17923990517227910735.Spec : Prop :=
  ∀ n, (P17923990517227910735.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P400181974426818344

`C(∑{e}[∏{p}[1+n, #], #], 2)`
-/

namespace A079275.P400181974426818344
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) 2

end

end A079275.P400181974426818344

namespace A079275

/-- `C(∑{e}[∏{p}[1+n, #], #], 2)` -/
def P400181974426818344.Spec : Prop :=
  ∀ n, (P400181974426818344.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P13186689908634936545

`C(∑{p}[n+1, ceil(1/#)], 2)`
-/

namespace A079275.P13186689908634936545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉).toNat 2

end

end A079275.P13186689908634936545

namespace A079275

/-- `C(∑{p}[n+1, ceil(1/#)], 2)` -/
def P13186689908634936545.Spec : Prop :=
  ∀ n, (P13186689908634936545.a n : ℤ) = A079275 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13186689908634936545.correct : P13186689908634936545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079275] [A079275.P13186689908634936545.f1, A079275.P13186689908634936545.a, A079275.P13384608062085188173.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a]

end A079275

/-! ## A079275.P6408814868880185148

`C(∑{e}[n+1, ceil(1/#)], 2)`
-/

namespace A079275.P6408814868880185148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (Nat.factorization (f1 n) p : ℚ)⌉).toNat 2

end

end A079275.P6408814868880185148

namespace A079275

/-- `C(∑{e}[n+1, ceil(1/#)], 2)` -/
def P6408814868880185148.Spec : Prop :=
  ∀ n, (P6408814868880185148.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P11827667914514770123

`C(floor(∑{p}[n+1, root(2, #)]), 2)`
-/

namespace A079275.P11827667914514770123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊∑ p ∈ Nat.primeFactors (f1 n), (2 : ℝ) ^ (1 / (p : ℝ))⌋.toNat 2

end

end A079275.P11827667914514770123

namespace A079275

/-- `C(floor(∑{p}[n+1, root(2, #)]), 2)` -/
def P11827667914514770123.Spec : Prop :=
  ∀ n, (P11827667914514770123.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P16647385698563418411

`C(dr(∑{e}[n+1, 10^#]), 2)`
-/

namespace A079275.P16647385698563418411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.digitalRoot ((∑ p ∈ Nat.primeFactors (f1 n), 10 ^ Nat.factorization (f1 n) p : ℕ) : ℤ)) 2

end

end A079275.P16647385698563418411

namespace A079275

/-- `C(dr(∑{e}[n+1, 10^#]), 2)` -/
def P16647385698563418411.Spec : Prop :=
  ∀ n, (P16647385698563418411.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P12620426772668515358

`C(ceil(∑{p}[n+1, root(γ, #)]), 2)`
-/

namespace A079275.P12620426772668515358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈∑ p ∈ Nat.primeFactors (f1 n), Real.eulerMascheroniConstant ^ (1 / (p : ℝ))⌉.toNat 2

end

end A079275.P12620426772668515358

namespace A079275

/-- `C(ceil(∑{p}[n+1, root(γ, #)]), 2)` -/
def P12620426772668515358.Spec : Prop :=
  ∀ n, (P12620426772668515358.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P6089863584253829645

`∑{#}[floor(∑{p}[n+1, root(γ, #)]), #]`
-/

namespace A079275.P6089863584253829645
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ p ∈ Nat.primeFactors (f2 n), Real.eulerMascheroniConstant ^ (1 / (p : ℝ))⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k

end

end A079275.P6089863584253829645

namespace A079275

/-- `∑{#}[floor(∑{p}[n+1, root(γ, #)]), #]` -/
def P6089863584253829645.Spec : Prop :=
  ∀ n, (P6089863584253829645.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P1748059360875891738

`C(A087624(n+1), 2)`
-/

namespace A079275.P1748059360875891738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A087624 (n + 1)).toNat 2

end

end A079275.P1748059360875891738

namespace A079275

/-- `C(A087624(n+1), 2)` -/
def P1748059360875891738.Spec : Prop :=
  ∀ n, (P1748059360875891738.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P8351423413120125327

`A086971(∏{p}[n+1, #])`
-/

namespace A079275.P8351423413120125327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A079275.P8351423413120125327

namespace A079275

/-- `A086971(∏{p}[n+1, #])` -/
def P8351423413120125327.Spec : Prop :=
  ∀ n, P8351423413120125327.a n = A079275 (n + 1)

end A079275

/-! ## A079275.P3278218873326688557

`A345446(∏{p}[n+1, #])`
-/

namespace A079275.P3278218873326688557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345446 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A079275.P3278218873326688557

namespace A079275

/-- `A345446(∏{p}[n+1, #])` -/
def P3278218873326688557.Spec : Prop :=
  ∀ n, P3278218873326688557.a n = A079275 (n + 1)

end A079275

/-! ## A079275.P7050951766494087269

`A351416(∏{p}[n+1, #])`
-/

namespace A079275.P7050951766494087269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351416 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A079275.P7050951766494087269

namespace A079275

/-- `A351416(∏{p}[n+1, #])` -/
def P7050951766494087269.Spec : Prop :=
  ∀ n, P7050951766494087269.a n = A079275 (n + 1)

end A079275

/-! ## A079275.P6389149450742515728

`A367098(∏{p}[n+1, #])`
-/

namespace A079275.P6389149450742515728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367098 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A079275.P6389149450742515728

namespace A079275

/-- `A367098(∏{p}[n+1, #])` -/
def P6389149450742515728.Spec : Prop :=
  ∀ n, P6389149450742515728.a n = A079275 (n + 1)

end A079275

/-! ## A079275.P13798176680529467216

`C(A297155(n+1)+1, 2)`
-/

namespace A079275.P13798176680529467216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A297155 (n + 1) + 1).toNat 2

end

end A079275.P13798176680529467216

namespace A079275

/-- `C(A297155(n+1)+1, 2)` -/
def P13798176680529467216.Spec : Prop :=
  ∀ n, (P13798176680529467216.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P5213083962508327766

`C(A083399(n+1)-1, 2)`
-/

namespace A079275.P5213083962508327766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A083399 (n + 1) - 1).toNat 2

end

end A079275.P5213083962508327766

namespace A079275

/-- `C(A083399(n+1)-1, 2)` -/
def P5213083962508327766.Spec : Prop :=
  ∀ n, (P5213083962508327766.a n : ℤ) = A079275 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5213083962508327766.correct : P5213083962508327766.Spec := by
  intro n
  simp only [A079275, Nat.add_sub_cancel, A079275.P5213083962508327766.a, A079275.P13384608062085188173.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A083399, A083399.P16148020281325742632.a, A000005, A000005.P16091521709108585461.a, A055212, A055212.P14412881054625885538.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033273, A033273.P18420659424697249895.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A079275

/-! ## A079275.P4108034883938274288

`C(A001222(∏{p}[n+1, #]), 2)`
-/

namespace A079275.P4108034883938274288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001222 (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat 2

end

end A079275.P4108034883938274288

namespace A079275

/-- `C(A001222(∏{p}[n+1, #]), 2)` -/
def P4108034883938274288.Spec : Prop :=
  ∀ n, (P4108034883938274288.a n : ℤ) = A079275 (n + 1)

end A079275

/-! ## A079275.P15134608366693951785

`C(log2(A000005(∏{p}[n+1, #])), 2)`
-/

namespace A079275.P15134608366693951785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (Real.logb 2 (A000005 (∏ p ∈ Nat.primeFactors (f1 n), p) : ℝ))).toNat 2

end

end A079275.P15134608366693951785

namespace A079275

/-- `C(log2(A000005(∏{p}[n+1, #])), 2)` -/
def P15134608366693951785.Spec : Prop :=
  ∀ n, (P15134608366693951785.a n : ℤ) = A079275 (n + 1)

end A079275

/-!
# A079276: Multiplicative inverse in the finite field F(prime(n)) of the product of the first n-1 primes modulo prime(n).

The programs for A079276, there is no canonical definition to state claims against.
-/

/-! ## A079276.P7453095823247642848

`A000040(1+n)-A081617(A028310(n))`
-/

namespace A079276.P7453095823247642848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + n) - A081617 (A028310 n).toNat

end

end A079276.P7453095823247642848

/-! ## A079276.P2647972356679531092

`A000040(n+1)-A081617(A000007(n)+n)`
-/

namespace A079276.P2647972356679531092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A081617 (A000007 n + (n : ℤ)).toNat

end

end A079276.P2647972356679531092

/-! ## A079276.P4898521900231206375

`A000040(n+1)-A081617(A004273(n)+1-n)`
-/

namespace A079276.P4898521900231206375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A081617 (A004273 n + (1 - (n : ℤ))).toNat

end

end A079276.P4898521900231206375

/-! ## A079276.P13322770102453928824

`A008578(n+2)-A081617(A028310(n))`
-/

namespace A079276.P13322770102453928824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) - A081617 (A028310 n).toNat

end

end A079276.P13322770102453928824

/-! ## A079276.P9756661038335100875

`record[A006530(n+2)]-A081617(A028310(n))`
-/

namespace A079276.P9756661038335100875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A081617 (A028310 n).toNat

end

end A079276.P9756661038335100875

/-! ## A079276.P14501550074092520164

`record[A020639(n+2)]-A081617(A028310(n))`
-/

namespace A079276.P14501550074092520164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A081617 (A028310 n).toNat

end

end A079276.P14501550074092520164

/-! ## A079276.P7310491432571777044

`record[A006530(n+2)]-A081617(A000007(n)+n)`
-/

namespace A079276.P7310491432571777044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A081617 (A000007 n + (n : ℤ)).toNat

end

end A079276.P7310491432571777044

/-! ## A079276.P6648932511058228103

`record[A020639(n+2)]-A081617(A000007(n)+n)`
-/

namespace A079276.P6648932511058228103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A081617 (A000007 n + (n : ℤ)).toNat

end

end A079276.P6648932511058228103

/-! ## A079276.P1332675266630049290

`record[A014963(n+2)]-A081617(A028310(n))`
-/

namespace A079276.P1332675266630049290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A081617 (A028310 n).toNat

end

end A079276.P1332675266630049290

/-! ## A079276.P451708168361211940

`record[A014963(n+2)]-A081617(A000007(n)+n)`
-/

namespace A079276.P451708168361211940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A081617 (A000007 n + (n : ℤ)).toNat

end

end A079276.P451708168361211940

/-!
# A079277: Largest integer k < n such that any prime factor of k is also a prime factor of n.

The programs for A079277, there is no canonical definition to state claims against.
-/

/-! ## A079277.P12237638886490449878

`A387788(2+n)/(n+1)`
-/

namespace A079277.P12237638886490449878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A387788 (2 + n) : ℚ) / (n + 1 : ℚ)

end

end A079277.P12237638886490449878

/-! ## A079277.P10576538604740441533

`2-A285699(n+2)+n`
-/

namespace A079277.P10576538604740441533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A285699 (n + 2) + (n : ℤ)

end

end A079277.P10576538604740441533

/-! ## A079277.P4048518538863795270

`ceil(A206242(n+2)/(n+2))`
-/

namespace A079277.P4048518538863795270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A206242 (n + 2) : ℚ) / (n + 2 : ℚ)⌉

end

end A079277.P4048518538863795270

/-! ## A079277.P8020351455424130575

`A285709(n+2)+A051953(n+2)`
-/

namespace A079277.P8020351455424130575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285709 (n + 2) + A051953 (n + 2)

end

end A079277.P8020351455424130575

/-! ## A079277.P3259800852385993867

`n+2+A285709(n+2)-A000010(n+2)`
-/

namespace A079277.P3259800852385993867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) + (A285709 (n + 2) - A000010 (n + 2))

end

end A079277.P3259800852385993867

/-! ## A079277.P11586534726173535973

`A162306(∑[A010846(n+2)])`
-/

namespace A079277.P11586534726173535973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010846 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162306 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A079277.P11586534726173535973

/-! ## A079277.P3991467211443620432

`gcd(A038610(n+1), A206242(n+2))`
-/

namespace A079277.P3991467211443620432
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038610 (n + 1)) (A206242 (n + 2))

end

end A079277.P3991467211443620432

/-! ## A079277.P5455320138801531661

`A003557(A285328((n+2)*A007947(n+2)))`
-/

namespace A079277.P5455320138801531661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A285328 ((n + 2 : ℤ) * A007947 (n + 2)).toNat).toNat

end

end A079277.P5455320138801531661

/-!
# A079278: Define a rational sequence {b(n)} as b(1) = 1, b(n) = b(n-1) + 1/(1 + 1/b(n-1)) for n > 1; a(n) is the denominator of b(n).

The programs for A079278, there is no canonical definition to state claims against.
-/

/-! ## A079278.P12158269037929817000

`(A079269(n)+a(n-1))*a(n-1)` with `a(0)=1`
-/

namespace A079278.P12158269037929817000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A079269 n + a (n - 1)) * a (n - 1)

end

end A079278.P12158269037929817000

/-! ## A079278.P13346814956252565702

`A080582(n+1)-A079269(n+1)`
-/

namespace A079278.P13346814956252565702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080582 (n + 1) - A079269 (n + 1)

end

end A079278.P13346814956252565702

/-! ## A079278.P16265169457193737185

`A080581(n+1)-A080582(n+1)`
-/

namespace A079278.P16265169457193737185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080581 (n + 1) - A080582 (n + 1)

end

end A079278.P16265169457193737185

/-! ## A079278.P7810325965620483916

`(A080581(n+1)-A079269(n+1))/2`
-/

namespace A079278.P7810325965620483916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080581 (n + 1) - A079269 (n + 1) : ℚ) / 2

end

end A079278.P7810325965620483916

/-!
# A079279: a(n)=n for n<=3; for n>3, a(n) is next integer sharing common factors with 1 or 2 of previous 3 terms.

The programs for A079279, there is no canonical definition to state claims against.
-/

/-! ## A079279.P9099086678721546347

`eq[A010135(n), A020639(A035294(n))]`
-/

namespace A079279.P9099086678721546347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010135 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A035294 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079279.P9099086678721546347

/-! ## A079279.P17584071055894473598

`lt[A283726(A071202(2*(n+1))), A281862(n)]`
-/

namespace A079279.P17584071055894473598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283726 (A071202 (2 * (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281862 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079279.P17584071055894473598

/-! ## A079279.P11142643805859508148

`eq[Δ[A103221(n)!], A010894(n)]`
-/

namespace A079279.P11142643805859508148
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A103221 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010894 (n + 21)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A079279.P11142643805859508148

/-! ## A079279.P9737103338461091602

`lt[A272834(n), Δ[A231675(n)]]`
-/

namespace A079279.P9737103338461091602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272834 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231675 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079279.P9737103338461091602

/-! ## A079279.P8445025887071133290

`lt[A373485(A346077(n)), A281862(n)]`
-/

namespace A079279.P8445025887071133290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373485 (A346077 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281862 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079279.P8445025887071133290

/-!
# A079280: Number of log-concave paths of length n starting from the origin (0,0) with steps from {N=(0,1), E=(1,0) and S=(0,-1)} that stay in the second octant and never touch the line y=x except possibly at the beginning or the end.

The programs for A079280, the canonical program `A079280.P8190129218883570459` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079280 has offset 1).

The definition of A079280 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 335 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079280.P8190129218883570459

`A126869(xor(1, n))+A116406(n)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A079280

/-- `A126869(xor(1, n))+A116406(n)` -/
def P8190129218883570459.Spec : Prop :=
  ∀ n, P8190129218883570459.a n = A079280 (n + 1)

theorem P8190129218883570459.correct : P8190129218883570459.Spec := by
  intro n
  simp only [A079280, Nat.add_sub_cancel]

end A079280

/-! ## A079280.P17291010257202173159

`A126869(abs(1-n))+A116406(n)`
-/

namespace A079280.P17291010257202173159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 |1 - (n : ℤ)|.toNat + A116406 n

end

end A079280.P17291010257202173159

namespace A079280

/-- `A126869(abs(1-n))+A116406(n)` -/
def P17291010257202173159.Spec : Prop :=
  ∀ n, P17291010257202173159.a n = A079280 (n + 1)

end A079280

/-! ## A079280.P10962711304114548078

`A126869(abs(1-n))+A008949(A007590(n))`
-/

namespace A079280.P10962711304114548078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 |1 - (n : ℤ)|.toNat + A008949 (A007590 n).toNat

end

end A079280.P10962711304114548078

namespace A079280

/-- `A126869(abs(1-n))+A008949(A007590(n))` -/
def P10962711304114548078.Spec : Prop :=
  ∀ n, P10962711304114548078.a n = A079280 (n + 1)

end A079280

/-!
# A079281: Number of compositions of 2^n into distinct parts.

The programs for A079281, there is no canonical definition to state claims against.
-/

/-! ## A079281.P7995581447786421984

`A032020(A000079(n))`
-/

namespace A079281.P7995581447786421984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 (A000079 n).toNat

end

end A079281.P7995581447786421984

/-! ## A079281.P12124285102742212675

`A032020(2^n)`
-/

namespace A079281.P12124285102742212675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 (2 ^ n)

end

end A079281.P12124285102742212675

/-! ## A079281.P2045088003165622326

`∑[A332004(2^n)]`
-/

namespace A079281.P2045088003165622326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332004 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079281.P2045088003165622326

/-! ## A079281.P15459969707994003219

`A216695(2^n)+1`
-/

namespace A079281.P15459969707994003219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216695 (2 ^ n) + 1

end

end A079281.P15459969707994003219

/-! ## A079281.P7432672209266980899

`A332003(2^(n+1))`
-/

namespace A079281.P7432672209266980899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332003 (2 ^ (n + 1))

end

end A079281.P7432672209266980899

/-!
# A079282: Diagonal sums of triangle A055249.

The programs for A079282, the canonical program `A079282.P9213534698011007782` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079282 has offset 0).

The definition of A079282 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079282.P15225132178789900681

`ogf((1-2x+x^2)/(1-5x+7x^2-4x^4))`
-/

namespace A079282.P15225132178789900681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -5, 7, 0, -4] n

end

end A079282.P15225132178789900681

namespace A079282

/-- `ogf((1-2x+x^2)/(1-5x+7x^2-4x^4))` -/
def P15225132178789900681.Spec : Prop :=
  ∀ n, P15225132178789900681.a n = A079282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15225132178789900681.correct : P15225132178789900681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079282] [A079282.P15225132178789900681.a, A079282.P9213534698011007782.a] [A000045, A000045.P11838749114346432762.a]

end A079282

/-! ## A079282.P9213534698011007782

`(n-1)*2^n+A000045(n+3)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079282

/-- `(n-1)*2^n+A000045(n+3)` -/
def P9213534698011007782.Spec : Prop :=
  ∀ n, P9213534698011007782.a n = A079282 n

theorem P9213534698011007782.correct : P9213534698011007782.Spec := by
  intro n
  simp only [A079282]

end A079282

/-! ## A079282.P15593958976058485119

`A099036(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A079282.P15593958976058485119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A099036 n + 2 * a (n - 1)

end

end A079282.P15593958976058485119

namespace A079282

/-- `A099036(n)+2*a(n-1)` -/
def P15593958976058485119.Spec : Prop :=
  ∀ n, P15593958976058485119.a n = A079282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15593958976058485119.correct : P15593958976058485119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079282] [A079282.P15593958976058485119.a, A079282.P9213534698011007782.a] [A000045, A000045.P11838749114346432762.a, A099036, A099036.P3170140726151309437.a]

end A079282

/-! ## A079282.P1145718917894271653

`2^n*(n+1)-A008466(n+1)`
-/

namespace A079282.P1145718917894271653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n * (n + 1) : ℤ) - A008466 (n + 1)

end

end A079282.P1145718917894271653

namespace A079282

/-- `2^n*(n+1)-A008466(n+1)` -/
def P1145718917894271653.Spec : Prop :=
  ∀ n, P1145718917894271653.a n = A079282 n

/-- Found by the tactic `unfold_references`. -/
theorem P1145718917894271653.correct : P1145718917894271653.Spec := by
  intro n
  simp only [A079282, Nat.add_sub_cancel, A079282.P1145718917894271653.a, A079282.P9213534698011007782.a, A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079282

/-! ## A079282.P5634311659995334567

`2*a(n-1)+2^n-A053602(2*n)` with `a(0)=1`
-/

namespace A079282.P5634311659995334567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (2 ^ n : ℤ) - A053602 (2 * n)

end

end A079282.P5634311659995334567

namespace A079282

/-- `2*a(n-1)+2^n-A053602(2*n)` -/
def P5634311659995334567.Spec : Prop :=
  ∀ n, P5634311659995334567.a n = A079282 n

end A079282

/-! ## A079282.P10578067573193272157

`A048495(n)+A001911(n)`
-/

namespace A079282.P10578067573193272157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048495 n + A001911 n

end

end A079282.P10578067573193272157

namespace A079282

/-- `A048495(n)+A001911(n)` -/
def P10578067573193272157.Spec : Prop :=
  ∀ n, P10578067573193272157.a n = A079282 n

/-- Found by the tactic `unfold_references`. -/
theorem P10578067573193272157.correct : P10578067573193272157.Spec := by
  intro n
  simp only [A079282, Nat.add_sub_cancel, A079282.P10578067573193272157.a, A079282.P9213534698011007782.a, A000045, A000045.P11838749114346432762.a, A001911, A001911.P2299546665043418976.a, A048495, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079282

/-! ## A079282.P13668187780603038924

`A002064(n)-A232580(n)`
-/

namespace A079282.P13668187780603038924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002064 n - A232580 n

end

end A079282.P13668187780603038924

namespace A079282

/-- `A002064(n)-A232580(n)` -/
def P13668187780603038924.Spec : Prop :=
  ∀ n, P13668187780603038924.a n = A079282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13668187780603038924.correct : P13668187780603038924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079282] [A079282.P13668187780603038924.a, A079282.P9213534698011007782.a] [A000045, A000045.P11838749114346432762.a, A002064, A002064.P16424863031535762998.a, A232580, A232580.P9618455496264222135.a]

end A079282

/-! ## A079282.P8755615683279045690

`A000337(n)+A001911(n)+1`
-/

namespace A079282.P8755615683279045690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 n + (A001911 n + 1)

end

end A079282.P8755615683279045690

namespace A079282

/-- `A000337(n)+A001911(n)+1` -/
def P8755615683279045690.Spec : Prop :=
  ∀ n, P8755615683279045690.a n = A079282 n

/-- Found by the tactic `unfold_references`. -/
theorem P8755615683279045690.correct : P8755615683279045690.Spec := by
  intro n
  simp only [A079282, Nat.add_sub_cancel, A079282.P8755615683279045690.a, A079282.P9213534698011007782.a, A000045, A000045.P11838749114346432762.a, A000337, A000337.P10298485350018343423.a, A001911, A001911.P2299546665043418976.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079282

/-! ## A079282.P2385818195785646650

`A099035(n+1)-A221719(n)`
-/

namespace A079282.P2385818195785646650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099035 (n + 1) - A221719 n

end

end A079282.P2385818195785646650

namespace A079282

/-- `A099035(n+1)-A221719(n)` -/
def P2385818195785646650.Spec : Prop :=
  ∀ n, P2385818195785646650.a n = A079282 n

/-- Found by the tactic `unfold_references`. -/
theorem P2385818195785646650.correct : P2385818195785646650.Spec := by
  intro n
  simp only [A079282, Nat.add_sub_cancel, A079282.P2385818195785646650.a, A079282.P9213534698011007782.a, A000045, A000045.P11838749114346432762.a, A099035, A099035.P6598920201532399146.a, A221719, A221719.P12211535061211735157.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079282

/-! ## A079282.P557577779078621967

`A001792(n+1)-A027934(n+2)`
-/

namespace A079282.P557577779078621967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 (n + 1) - A027934 (n + 2)

end

end A079282.P557577779078621967

namespace A079282

/-- `A001792(n+1)-A027934(n+2)` -/
def P557577779078621967.Spec : Prop :=
  ∀ n, P557577779078621967.a n = A079282 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P557577779078621967.correct : P557577779078621967.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079282] [A079282.P557577779078621967.a, A079282.P9213534698011007782.a] [A000045, A000045.P11838749114346432762.a, A001792, A001792.P8277491211121309808.a, A027934, A027934.P16798785412658734534.a]

end A079282

/-! ## A079282.P8034002346724650009

`∑[A000045(n+1)+n*A011782(n)]`
-/

namespace A079282.P8034002346724650009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (n : ℤ) * A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079282.P8034002346724650009

namespace A079282

/-- `∑[A000045(n+1)+n*A011782(n)]` -/
def P8034002346724650009.Spec : Prop :=
  ∀ n, P8034002346724650009.a n = A079282 n

end A079282

/-! ## A079282.P17401955182273819225

`A000045(n+1)+A036289(n)-A008466(n)`
-/

namespace A079282.P17401955182273819225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A036289 n - A008466 n)

end

end A079282.P17401955182273819225

namespace A079282

/-- `A000045(n+1)+A036289(n)-A008466(n)` -/
def P17401955182273819225.Spec : Prop :=
  ∀ n, P17401955182273819225.a n = A079282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17401955182273819225.correct : P17401955182273819225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079282] [A079282.P17401955182273819225.a, A079282.P9213534698011007782.a] [A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a, A036289, A036289.P13525419631139213940.a]

end A079282

/-! ## A079282.P3247733600274614857

`A001792(n+1)-(A008466(n+1)+A000079(n+1))`
-/

namespace A079282.P3247733600274614857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 (n + 1) - (A008466 (n + 1) + A000079 (n + 1))

end

end A079282.P3247733600274614857

namespace A079282

/-- `A001792(n+1)-(A008466(n+1)+A000079(n+1))` -/
def P3247733600274614857.Spec : Prop :=
  ∀ n, P3247733600274614857.a n = A079282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3247733600274614857.correct : P3247733600274614857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079282] [A079282.P3247733600274614857.a, A079282.P9213534698011007782.a] [A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, A001792, A001792.P8277491211121309808.a, A008466, A008466.P13225017953189168160.a]

end A079282

/-! ## A079282.P810732257736755208

`A020695(n)-A159964(n)`
-/

namespace A079282.P810732257736755208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A159964 n

end

end A079282.P810732257736755208

namespace A079282

/-- `A020695(n)-A159964(n)` -/
def P810732257736755208.Spec : Prop :=
  ∀ n, P810732257736755208.a n = A079282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P810732257736755208.correct : P810732257736755208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079282] [A079282.P810732257736755208.a, A079282.P9213534698011007782.a] [A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a, A159964, A159964.P12711502051530852782.a]

end A079282

/-!
# A079284: Diagonal sums of triangle A008949.

The programs for A079284, the canonical program `A079284.P1034267968442625288` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079284 has offset 0).

The definition of A079284 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079284.P1034267968442625288

`A000045(n+3)-2^floor((n+1)/2)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079284

/-- `A000045(n+3)-2^floor((n+1)/2)` -/
def P1034267968442625288.Spec : Prop :=
  ∀ n, P1034267968442625288.a n = (A079284 n : ℚ)

end A079284

/-! ## A079284.P8631724586831468055

`ogf((1-x^2)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A079284.P8631724586831468055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, -1, -3, 2, 2] n

end

end A079284.P8631724586831468055

namespace A079284

/-- `ogf((1-x^2)/(1-x-3x^2+2x^3+2x^4))` -/
def P8631724586831468055.Spec : Prop :=
  ∀ n, P8631724586831468055.a n = A079284 n

end A079284

/-! ## A079284.P9446283883727562693

`A079289(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A079284.P9446283883727562693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A079289 n + a (n - 2)

end

end A079284.P9446283883727562693

namespace A079284

/-- `A079289(n)+a(n-2)` -/
def P9446283883727562693.Spec : Prop :=
  ∀ n, P9446283883727562693.a n = A079284 n

end A079284

/-! ## A079284.P17237187782987752880

`A295724(n)+2^floor(n/2)`
-/

namespace A079284.P17237187782987752880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295724 n : ℚ) + (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A079284.P17237187782987752880

namespace A079284

/-- `A295724(n)+2^floor(n/2)` -/
def P17237187782987752880.Spec : Prop :=
  ∀ n, P17237187782987752880.a n = (A079284 n : ℚ)

end A079284

/-! ## A079284.P5801825066118825605

`A079285(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A079284.P5801825066118825605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A079285 (n - 1) + a (n - 1)

end

end A079284.P5801825066118825605

namespace A079284

/-- `A079285(n-1)+a(n-1)` -/
def P5801825066118825605.Spec : Prop :=
  ∀ n, P5801825066118825605.a n = A079284 n

end A079284

/-! ## A079284.P3745513152013179624

`A000045(n)+2*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A079284.P3745513152013179624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000045 n + 2 * a (n - 2)

end

end A079284.P3745513152013179624

namespace A079284

/-- `A000045(n)+2*a(n-2)` -/
def P3745513152013179624.Spec : Prop :=
  ∀ n, P3745513152013179624.a n = A079284 n

end A079284

/-! ## A079284.P12218722145719660931

`A174959(n)+A001595(n)`
-/

namespace A079284.P12218722145719660931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174959 n + A001595 n

end

end A079284.P12218722145719660931

namespace A079284

/-- `A174959(n)+A001595(n)` -/
def P12218722145719660931.Spec : Prop :=
  ∀ n, P12218722145719660931.a n = A079284 n

end A079284

/-! ## A079284.P8030509914820609093

`A192727(n)+A052952(n)`
-/

namespace A079284.P8030509914820609093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192727 n + A052952 n

end

end A079284.P8030509914820609093

namespace A079284

/-- `A192727(n)+A052952(n)` -/
def P8030509914820609093.Spec : Prop :=
  ∀ n, P8030509914820609093.a n = A079284 n

end A079284

/-! ## A079284.P6297281561023625651

`A295723(n)+A212804(n)`
-/

namespace A079284.P6297281561023625651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n + A212804 n

end

end A079284.P6297281561023625651

namespace A079284

/-- `A295723(n)+A212804(n)` -/
def P6297281561023625651.Spec : Prop :=
  ∀ n, P6297281561023625651.a n = A079284 n

end A079284

/-! ## A079284.P11634919328752664668

`A020695(n)-A060546(n)`
-/

namespace A079284.P11634919328752664668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A060546 n

end

end A079284.P11634919328752664668

namespace A079284

/-- `A020695(n)-A060546(n)` -/
def P11634919328752664668.Spec : Prop :=
  ∀ n, P11634919328752664668.a n = A079284 n

end A079284

/-! ## A079284.P16420525003602064541

`A295723(n)+Δ[A000045(n)]`
-/

namespace A079284.P16420525003602064541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n + (f1 (n + 1) - f1 n)

end

end A079284.P16420525003602064541

namespace A079284

/-- `A295723(n)+Δ[A000045(n)]` -/
def P16420525003602064541.Spec : Prop :=
  ∀ n, P16420525003602064541.a n = A079284 n

end A079284

/-! ## A079284.P4528520336792787606

`A052551(n)+A005673(n+1)`
-/

namespace A079284.P4528520336792787606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 n + A005673 (n + 1)

end

end A079284.P4528520336792787606

namespace A079284

/-- `A052551(n)+A005673(n+1)` -/
def P4528520336792787606.Spec : Prop :=
  ∀ n, P4528520336792787606.a n = A079284 n

end A079284

/-! ## A079284.P8735595642959678413

`A020695(n)-A016116(n+1)`
-/

namespace A079284.P8735595642959678413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A016116 (n + 1)

end

end A079284.P8735595642959678413

namespace A079284

/-- `A020695(n)-A016116(n+1)` -/
def P8735595642959678413.Spec : Prop :=
  ∀ n, P8735595642959678413.a n = A079284 n

end A079284

/-! ## A079284.P10300813447763066203

`A077957(n)+A005672(n+2)`
-/

namespace A079284.P10300813447763066203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 n + A005672 (n + 2)

end

end A079284.P10300813447763066203

namespace A079284

/-- `A077957(n)+A005672(n+2)` -/
def P10300813447763066203.Spec : Prop :=
  ∀ n, P10300813447763066203.a n = A079284 n

end A079284

/-! ## A079284.P16453948663624279951

`A048577(n)-A051032(n+1)`
-/

namespace A079284.P16453948663624279951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 n - A051032 (n + 1)

end

end A079284.P16453948663624279951

namespace A079284

/-- `A048577(n)-A051032(n+1)` -/
def P16453948663624279951.Spec : Prop :=
  ∀ n, P16453948663624279951.a n = A079284 n

end A079284

/-! ## A079284.P12307040027819915084

`A295727(n+2)+A295725(n)`
-/

namespace A079284.P12307040027819915084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 (n + 2) + A295725 n

end

end A079284.P12307040027819915084

namespace A079284

/-- `A295727(n+2)+A295725(n)` -/
def P12307040027819915084.Spec : Prop :=
  ∀ n, P12307040027819915084.a n = A079284 n

end A079284

/-! ## A079284.P15114385349031228985

`A295723(n)+A118658(n)/2`
-/

namespace A079284.P15114385349031228985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295723 n : ℚ) + (A118658 n : ℚ) / 2

end

end A079284.P15114385349031228985

namespace A079284

/-- `A295723(n)+A118658(n)/2` -/
def P15114385349031228985.Spec : Prop :=
  ∀ n, P15114385349031228985.a n = (A079284 n : ℚ)

end A079284

/-! ## A079284.P13126041410226385479

`∑[A028892(n+1)+A016116(n)]`
-/

namespace A079284.P13126041410226385479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079284.P13126041410226385479

namespace A079284

/-- `∑[A028892(n+1)+A016116(n)]` -/
def P13126041410226385479.Spec : Prop :=
  ∀ n, P13126041410226385479.a n = A079284 n

end A079284

/-! ## A079284.P11406022163105586271

`A005672(n+1)+A000045(n+1)`
-/

namespace A079284.P11406022163105586271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + A000045 (n + 1)

end

end A079284.P11406022163105586271

namespace A079284

/-- `A005672(n+1)+A000045(n+1)` -/
def P11406022163105586271.Spec : Prop :=
  ∀ n, P11406022163105586271.a n = A079284 n

end A079284

/-! ## A079284.P8256495724229769061

`A028892(n+1)+A000045(n+2)`
-/

namespace A079284.P8256495724229769061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + A000045 (n + 2)

end

end A079284.P8256495724229769061

namespace A079284

/-- `A028892(n+1)+A000045(n+2)` -/
def P8256495724229769061.Spec : Prop :=
  ∀ n, P8256495724229769061.a n = A079284 n

end A079284

/-!
# A079285: First differences of A079284.

The programs for A079285, the canonical program `A079285.P4557947125222313800` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079285 has offset 0).

The definition of A079285 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079285.P3049160687374287713

`A000045(n+2)-2^floor(n/2)*(1-(-1)^(n+1))/2`
-/

namespace A079285.P3049160687374287713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 2) : ℚ) - (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * (1 - (-1) ^ (n + 1) : ℚ) / 2

end

end A079285.P3049160687374287713

namespace A079285

/-- `A000045(n+2)-2^floor(n/2)*(1-(-1)^(n+1))/2` -/
def P3049160687374287713.Spec : Prop :=
  ∀ n, P3049160687374287713.a n = (A079285 n : ℚ)

end A079285

/-! ## A079285.P4557947125222313800

`ogf((2x-x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079285

/-- `ogf((2x-x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P4557947125222313800.Spec : Prop :=
  ∀ n, P4557947125222313800.a n = A079285 n

theorem P4557947125222313800.correct : P4557947125222313800.Spec := by
  intro n
  simp only [A079285]

end A079285

/-! ## A079285.P1716111026875183716

`Δ[A000045(n)]+2*a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A079285.P1716111026875183716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  f1 (n + 1) - f1 n + 2 * a (n - 2)

end

end A079285.P1716111026875183716

namespace A079285

/-- `Δ[A000045(n)]+2*a(n-2)` -/
def P1716111026875183716.Spec : Prop :=
  ∀ n, P1716111026875183716.a n = A079285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1716111026875183716.correct : P1716111026875183716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079285] [A079285.P1716111026875183716.f1, A079285.P1716111026875183716.a, A079285.P4557947125222313800.a] [A000045, A000045.P11838749114346432762.a]

end A079285

/-! ## A079285.P15835108557818701981

`A000045(n-1)+2*a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A079285.P15835108557818701981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  A000045 (n - 1) + 2 * a (n - 2)

end

end A079285.P15835108557818701981

namespace A079285

/-- `A000045(n-1)+2*a(n-2)` -/
def P15835108557818701981.Spec : Prop :=
  ∀ n, P15835108557818701981.a n = A079285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15835108557818701981.correct : P15835108557818701981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079285] [A079285.P15835108557818701981.a, A079285.P4557947125222313800.a] [A000045, A000045.P11838749114346432762.a]

end A079285

/-! ## A079285.P14305096280935891700

`A212804(n)+a(n-2)+a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A079285.P14305096280935891700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  A212804 n + a (n - 2) + a (n - 2)

end

end A079285.P14305096280935891700

namespace A079285

/-- `A212804(n)+a(n-2)+a(n-2)` -/
def P14305096280935891700.Spec : Prop :=
  ∀ n, P14305096280935891700.a n = A079285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14305096280935891700.correct : P14305096280935891700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079285] [A079285.P14305096280935891700.a, A079285.P4557947125222313800.a] [A212804, A212804.P11720252403142705008.a]

end A079285

/-! ## A079285.P10615300114602164929

`A097896(n+1)+A028892(n)`
-/

namespace A079285.P10615300114602164929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097896 (n + 1) + A028892 n

end

end A079285.P10615300114602164929

namespace A079285

/-- `A097896(n+1)+A028892(n)` -/
def P10615300114602164929.Spec : Prop :=
  ∀ n, P10615300114602164929.a n = A079285 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10615300114602164929.correct : P10615300114602164929.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079285, Nat.add_sub_cancel, A079285.P10615300114602164929.a, A079285.P4557947125222313800.a, A028892, A028892.P5173531447932648388.a, A097896, A097896.P18212603294401441639.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 2, -1, -2] [1, -1, -3, 2, 2] [1] [1, -1, -3, 2, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A079285

/-! ## A079285.P18128138354208076799

`A295725(n)+2*A000045(n)`
-/

namespace A079285.P18128138354208076799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295725 n + 2 * A000045 n

end

end A079285.P18128138354208076799

namespace A079285

/-- `A295725(n)+2*A000045(n)` -/
def P18128138354208076799.Spec : Prop :=
  ∀ n, P18128138354208076799.a n = A079285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18128138354208076799.correct : P18128138354208076799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079285] [A079285.P18128138354208076799.a, A079285.P4557947125222313800.a] [A000045, A000045.P11838749114346432762.a, A295725, A295725.P15870256712798276768.a]

end A079285

/-! ## A079285.P6967210686034276277

`A077957(n+1)+A005672(n+1)`
-/

namespace A079285.P6967210686034276277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 (n + 1) + A005672 (n + 1)

end

end A079285.P6967210686034276277

namespace A079285

/-- `A077957(n+1)+A005672(n+1)` -/
def P6967210686034276277.Spec : Prop :=
  ∀ n, P6967210686034276277.a n = A079285 n

end A079285

/-! ## A079285.P1088675160691996539

`A192727(n+1)+A106624(n+1)`
-/

namespace A079285.P1088675160691996539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192727 (n + 1) + A106624 (n + 1)

end

end A079285.P1088675160691996539

namespace A079285

/-- `A192727(n+1)+A106624(n+1)` -/
def P1088675160691996539.Spec : Prop :=
  ∀ n, P1088675160691996539.a n = A079285 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1088675160691996539.correct : P1088675160691996539.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079285] [A079285.P1088675160691996539.a, A079285.P4557947125222313800.a] [A106624, A106624.P14898792505523328215.a, A192727, A192727.P7756666034998923082.a, A000045, A000045.P11838749114346432762.a]

end A079285

/-! ## A079285.P16675125035836425191

`A028892(n+2)+A016116(n+1)`
-/

namespace A079285.P16675125035836425191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 2) + A016116 (n + 1)

end

end A079285.P16675125035836425191

namespace A079285

/-- `A028892(n+2)+A016116(n+1)` -/
def P16675125035836425191.Spec : Prop :=
  ∀ n, P16675125035836425191.a n = A079285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16675125035836425191.correct : P16675125035836425191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079285] [A079285.P16675125035836425191.a, A079285.P4557947125222313800.a] [A016116, A016116.P661627231399665482.a, A028892, A028892.P5173531447932648388.a]

end A079285

/-! ## A079285.P16358075796723502083

`Δ[A028892(n+1)]+A000045(n+1)`
-/

namespace A079285.P16358075796723502083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + A000045 (n + 1)

end

end A079285.P16358075796723502083

namespace A079285

/-- `Δ[A028892(n+1)]+A000045(n+1)` -/
def P16358075796723502083.Spec : Prop :=
  ∀ n, P16358075796723502083.a n = A079285 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16358075796723502083.correct : P16358075796723502083.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079285] [A079285.P16358075796723502083.f1, A079285.P16358075796723502083.a, A079285.P4557947125222313800.a] [A000045, A000045.P11838749114346432762.a, A028892, A028892.P5173531447932648388.a]

end A079285

/-! ## A079285.P18163340696530139000

`A005672(n+1)+A052551(n+1)-A052551(n)`
-/

namespace A079285.P18163340696530139000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A052551 (n + 1) - A052551 n)

end

end A079285.P18163340696530139000

namespace A079285

/-- `A005672(n+1)+A052551(n+1)-A052551(n)` -/
def P18163340696530139000.Spec : Prop :=
  ∀ n, P18163340696530139000.a n = A079285 n

end A079285

/-! ## A079285.P10650404433844465014

`A016116(n+1)+A192727(n+1)-A000035(n+1)`
-/

namespace A079285.P10650404433844465014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (n + 1) + (A192727 (n + 1) - A000035 (n + 1))

end

end A079285.P10650404433844465014

namespace A079285

/-- `A016116(n+1)+A192727(n+1)-A000035(n+1)` -/
def P10650404433844465014.Spec : Prop :=
  ∀ n, P10650404433844465014.a n = A079285 n

end A079285

/-! ## A079285.P11945865098700069742

`A295723(n)-A295725(n+1)`
-/

namespace A079285.P11945865098700069742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n - A295725 (n + 1)

end

end A079285.P11945865098700069742

namespace A079285

/-- `A295723(n)-A295725(n+1)` -/
def P11945865098700069742.Spec : Prop :=
  ∀ n, P11945865098700069742.a n = A079285 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11945865098700069742.correct : P11945865098700069742.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079285, Nat.add_sub_cancel, A079285.P11945865098700069742.a, A079285.P4557947125222313800.a, A295723, A295723.P13283734477630448909.a, A295725, A295725.P15870256712798276768.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 2, -1, -2] [1, -1, -3, 2, 2] [1] [1, -1, -3, 2, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A079285

/-! ## A079285.P18390269922426155912

`Δ[A079284(n)]`
-/

namespace A079285.P18390269922426155912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079284 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079285.P18390269922426155912

namespace A079285

/-- `Δ[A079284(n)]` -/
def P18390269922426155912.Spec : Prop :=
  ∀ n, P18390269922426155912.a n = A079285 n

end A079285

/-! ## A079285.P3724250601024189618

`Δ[A000045(n+3)-2^floor((n+1)/2)]`
-/

namespace A079285.P3724250601024189618
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 3) : ℚ) - (2 : ℚ) ^ (⌊(n + 1 : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079285.P3724250601024189618

namespace A079285

/-- `Δ[A000045(n+3)-2^floor((n+1)/2)]` -/
def P3724250601024189618.Spec : Prop :=
  ∀ n, P3724250601024189618.a n = (A079285 n : ℚ)

end A079285

/-! ## A079285.P7064490481450395854

`A079284(n+1)-A079284(n)`
-/

namespace A079285.P7064490481450395854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079284 (n + 1) - A079284 n

end

end A079285.P7064490481450395854

namespace A079285

/-- `A079284(n+1)-A079284(n)` -/
def P7064490481450395854.Spec : Prop :=
  ∀ n, P7064490481450395854.a n = A079285 n

end A079285

/-! ## A079285.P7114014642838821457

`Δ[A295723(n)+Δ[A000045(n)]]`
-/

namespace A079285.P7114014642838821457
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079285.P7114014642838821457

namespace A079285

/-- `Δ[A295723(n)+Δ[A000045(n)]]` -/
def P7114014642838821457.Spec : Prop :=
  ∀ n, P7114014642838821457.a n = A079285 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7114014642838821457.correct : P7114014642838821457.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079285] [A079285.P7114014642838821457.f2, A079285.P7114014642838821457.f1, A079285.P7114014642838821457.a, A079285.P4557947125222313800.a] [A000045, A000045.P11838749114346432762.a, A295723, A295723.P13283734477630448909.a]

end A079285

/-! ## A079285.P17654627987627184430

`Δ[A020695(n)-A016116(n+1)]`
-/

namespace A079285.P17654627987627184430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A016116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079285.P17654627987627184430

namespace A079285

/-- `Δ[A020695(n)-A016116(n+1)]` -/
def P17654627987627184430.Spec : Prop :=
  ∀ n, P17654627987627184430.a n = A079285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17654627987627184430.correct : P17654627987627184430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079285] [A079285.P17654627987627184430.f1, A079285.P17654627987627184430.a, A079285.P4557947125222313800.a] [A016116, A016116.P661627231399665482.a, A020695, A020695.P5292720263086745780.a]

end A079285

/-! ## A079285.P4730211265057324035

`A295728(n+1)+A000045(n)-A295729(n)`
-/

namespace A079285.P4730211265057324035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) + A000045 n - A295729 n

end

end A079285.P4730211265057324035

namespace A079285

/-- `A295728(n+1)+A000045(n)-A295729(n)` -/
def P4730211265057324035.Spec : Prop :=
  ∀ n, P4730211265057324035.a n = A079285 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4730211265057324035.correct : P4730211265057324035.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079285] [A079285.P4730211265057324035.a, A079285.P4557947125222313800.a] [A000045, A000045.P11838749114346432762.a, A295728, A295728.P2238248468902708364.a, A295729, A295729.P6866657277444082549.a]

end A079285

/-!
# A079289: For even n, a(n) = a(n-2) + a(n-1) + 2^(n/2-2), n>2. For odd n, a(n) = a(n-2) + a(n-1).

The programs for A079289, the canonical program `A079289.P5619972351746509760` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079289 has offset 0).

The definition of A079289 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079289.P5619972351746509760

`a(n-2)+a(n-1)+floor(2^(n/2-2))*(1-(-1)^(n+1))/2` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079289

/-- `a(n-2)+a(n-1)+floor(2^(n/2-2))*(1-(-1)^(n+1))/2` -/
def P5619972351746509760.Spec : Prop :=
  ∀ n, P5619972351746509760.a n = (A079289 n : ℚ)

end A079289

/-! ## A079289.P367761169980207101

`ogf((1-2x^2+x^4)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A079289.P367761169980207101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 0, 1] [1, -1, -3, 2, 2] n

end

end A079289.P367761169980207101

namespace A079289

/-- `ogf((1-2x^2+x^4)/(1-x-3x^2+2x^3+2x^4))` -/
def P367761169980207101.Spec : Prop :=
  ∀ n, P367761169980207101.a n = A079289 n

end A079289

/-! ## A079289.P14852316507333528184

`A000045(n-1)+2*a(n-2)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A079289.P14852316507333528184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A000045 (n - 1) + 2 * a (n - 2)

end

end A079289.P14852316507333528184

namespace A079289

/-- `A000045(n-1)+2*a(n-2)` -/
def P14852316507333528184.Spec : Prop :=
  ∀ n, P14852316507333528184.a n = A079289 n

end A079289

/-! ## A079289.P4994525180058807330

`record[A247309(n)]-A131577(A110654(n))`
-/

namespace A079289.P4994525180058807330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247309 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A131577 (A110654 n).toNat

end

end A079289.P4994525180058807330

namespace A079289

/-- `record[A247309(n)]-A131577(A110654(n))` -/
def P4994525180058807330.Spec : Prop :=
  ∀ n, P4994525180058807330.a n = A079289 n

end A079289

/-! ## A079289.P7900369128603858027

`A000045(n+2)-A131577(A110654(n))`
-/

namespace A079289.P7900369128603858027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - A131577 (A110654 n).toNat

end

end A079289.P7900369128603858027

namespace A079289

/-- `A000045(n+2)-A131577(A110654(n))` -/
def P7900369128603858027.Spec : Prop :=
  ∀ n, P7900369128603858027.a n = A079289 n

end A079289

/-! ## A079289.P4831802312147871678

`A212804(n+3)-A131577(A004526(n+1))`
-/

namespace A079289.P4831802312147871678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 3) - A131577 (A004526 (n + 1)).toNat

end

end A079289.P4831802312147871678

namespace A079289

/-- `A212804(n+3)-A131577(A004526(n+1))` -/
def P4831802312147871678.Spec : Prop :=
  ∀ n, P4831802312147871678.a n = A079289 n

end A079289

/-! ## A079289.P7334896569548605859

`Δ[A071679(n+1)-A029744(n+1)]`
-/

namespace A079289.P7334896569548605859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071679 (n + 1) - A029744 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079289.P7334896569548605859

namespace A079289

/-- `Δ[A071679(n+1)-A029744(n+1)]` -/
def P7334896569548605859.Spec : Prop :=
  ∀ n, P7334896569548605859.a n = A079289 n

end A079289

/-! ## A079289.P12280484408099116244

`Δ[A295724(n)+A131577(A110654(n))]`
-/

namespace A079289.P12280484408099116244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n + A131577 (A110654 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079289.P12280484408099116244

namespace A079289

/-- `Δ[A295724(n)+A131577(A110654(n))]` -/
def P12280484408099116244.Spec : Prop :=
  ∀ n, P12280484408099116244.a n = A079289 n

end A079289

/-! ## A079289.P15708666517380702394

`Δ[A001911(n)-A209726(A028310(n))]`
-/

namespace A079289.P15708666517380702394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 n - A209726 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079289.P15708666517380702394

namespace A079289

/-- `Δ[A001911(n)-A209726(A028310(n))]` -/
def P15708666517380702394.Spec : Prop :=
  ∀ n, P15708666517380702394.a n = A079289 n

end A079289

/-! ## A079289.P11526840381125193789

`Δ[A020695(n)]-A131577(A110654(n))`
-/

namespace A079289.P11526840381125193789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A131577 (A110654 n).toNat

end

end A079289.P11526840381125193789

namespace A079289

/-- `Δ[A020695(n)]-A131577(A110654(n))` -/
def P11526840381125193789.Spec : Prop :=
  ∀ n, P11526840381125193789.a n = A079289 n

end A079289

/-! ## A079289.P1378435945942764287

`Δ[A071679(n+1)]-A011782(A110654(n))`
-/

namespace A079289.P1378435945942764287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071679 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A011782 (A110654 n).toNat

end

end A079289.P1378435945942764287

namespace A079289

/-- `Δ[A071679(n+1)]-A011782(A110654(n))` -/
def P1378435945942764287.Spec : Prop :=
  ∀ n, P1378435945942764287.a n = A079289 n

end A079289

/-! ## A079289.P11458596500986408306

`A295724(log2(A011782(n)))+A016116(n)`
-/

namespace A079289.P11458596500986408306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat + A016116 n

end

end A079289.P11458596500986408306

namespace A079289

/-- `A295724(log2(A011782(n)))+A016116(n)` -/
def P11458596500986408306.Spec : Prop :=
  ∀ n, P11458596500986408306.a n = A079289 n

end A079289

/-! ## A079289.P8098914989645867400

`A354294(n)-A008466(n)`
-/

namespace A079289.P8098914989645867400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354294 n - A008466 n

end

end A079289.P8098914989645867400

namespace A079289

/-- `A354294(n)-A008466(n)` -/
def P8098914989645867400.Spec : Prop :=
  ∀ n, P8098914989645867400.a n = A079289 n

end A079289

/-! ## A079289.P16458120096900207647

`A005674(n)+A011782(n)-A005674(n+1)`
-/

namespace A079289.P16458120096900207647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005674 n + (A011782 n - A005674 (n + 1))

end

end A079289.P16458120096900207647

namespace A079289

/-- `A005674(n)+A011782(n)-A005674(n+1)` -/
def P16458120096900207647.Spec : Prop :=
  ∀ n, P16458120096900207647.a n = A079289 n

end A079289

/-!
# A079290: Composite numbers satisfying A073078(n)=(n+1)/2.

The programs for A079290, there is no canonical definition to state claims against.
-/

/-! ## A079290.P18229903883616390477

`A244623(abs(round((n-2)/a(n-1))-n)+1)` with `a(0)=9, a(1)=15`
-/

namespace A079290.P18229903883616390477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9, 15] fun n a =>
  A244623 (|SequenceMachineLib.roundAway (((n : ℤ) - 2 : ℚ) / (a (n - 1) : ℚ)) - (n : ℤ)| + 1).toNat

end

end A079290.P18229903883616390477

/-! ## A079290.P1017267432638434704

`max(A071904(n+1), A244623(n+1))`
-/

namespace A079290.P1017267432638434704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A071904 (n + 1)) (A244623 (n + 1))

end

end A079290.P1017267432638434704

/-! ## A079290.P4251303775727735051

`∪[A011379(A003369(n+1))+3, A244623(n+2)]`
-/

namespace A079290.P4251303775727735051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011379 (A003369 (n + 1)).toNat + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244623 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079290.P4251303775727735051

/-!
# A079291: Squares of Pell numbers.

The programs for A079291, the canonical program `A079291.P10024746228279506186` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079291 has offset 0).

The definition of A079291 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079291.P4338684471817281743

`ogf((x-x^2)/(1-5x-5x^2+x^3))`
-/

namespace A079291.P4338684471817281743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -5, -5, 1] n

end

end A079291.P4338684471817281743

namespace A079291

/-- `ogf((x-x^2)/(1-5x-5x^2+x^3))` -/
def P4338684471817281743.Spec : Prop :=
  ∀ n, P4338684471817281743.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4338684471817281743.correct : P4338684471817281743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P4338684471817281743.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a]

end A079291

/-! ## A079291.P10024746228279506186

`A000129(n)²`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079291

/-- `A000129(n)²` -/
def P10024746228279506186.Spec : Prop :=
  ∀ n, P10024746228279506186.a n = A079291 n

theorem P10024746228279506186.correct : P10024746228279506186.Spec := by
  intro n
  simp only [A079291]

end A079291

/-! ## A079291.P3171144663094944582

`1/8*(A002203(2*n)-2*(-1)^n)`
-/

namespace A079291.P3171144663094944582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 8 * (A002203 (2 * n) - 2 * (-1) ^ n : ℚ)

end

end A079291.P3171144663094944582

namespace A079291

/-- `1/8*(A002203(2*n)-2*(-1)^n)` -/
def P3171144663094944582.Spec : Prop :=
  ∀ n, P3171144663094944582.a n = (A079291 n : ℚ)

end A079291

/-! ## A079291.P13927380381624510019

`((-1)^(n+1)+A001109(n+1)-3*A001109(n))/4`
-/

namespace A079291.P13927380381624510019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ (n + 1) + A001109 (n + 1) - 3 * A001109 n : ℚ) / 4

end

end A079291.P13927380381624510019

namespace A079291

/-- `((-1)^(n+1)+A001109(n+1)-3*A001109(n))/4` -/
def P13927380381624510019.Spec : Prop :=
  ∀ n, P13927380381624510019.a n = (A079291 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13927380381624510019.correct : P13927380381624510019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P13927380381624510019.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A001109, A001109.P14455961844001046772.a]

end A079291

/-! ## A079291.P15575390770417288128

`Δ[floor((sqrt(2)+1)*a(n-1))]²` with `a(0)=1, a(1)=1`
-/

namespace A079291.P15575390770417288128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  ⌊(Real.sqrt (2 : ℝ) + 1) * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A079291.P15575390770417288128

namespace A079291

/-- `Δ[floor((sqrt(2)+1)*a(n-1))]²` -/
def P15575390770417288128.Spec : Prop :=
  ∀ n, P15575390770417288128.a n = A079291 n

end A079291

/-! ## A079291.P3903362776638231818

`∑[a(n-2)+2*a(n-1)]²` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A079291.P3903362776638231818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  f1 (n - 2) + 2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A079291.P3903362776638231818

namespace A079291

/-- `∑[a(n-2)+2*a(n-1)]²` -/
def P3903362776638231818.Spec : Prop :=
  ∀ n, (P3903362776638231818.a n : ℤ) = A079291 n

end A079291

/-! ## A079291.P9000760267505840572

`∑[a(n-2)+lcm(2, a(n-1))]²` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A079291.P9000760267505840572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  f1 (n - 2) + Nat.lcm 2 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A079291.P9000760267505840572

namespace A079291

/-- `∑[a(n-2)+lcm(2, a(n-1))]²` -/
def P9000760267505840572.Spec : Prop :=
  ∀ n, (P9000760267505840572.a n : ℤ) = A079291 n

end A079291

/-! ## A079291.P9620428279858524893

`5*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A079291.P9620428279858524893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  5 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A079291.P9620428279858524893

namespace A079291

/-- `5*(a(n-1)+a(n-2))-a(n-3)` -/
def P9620428279858524893.Spec : Prop :=
  ∀ n, P9620428279858524893.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9620428279858524893.correct : P9620428279858524893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P9620428279858524893.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a]

end A079291

/-! ## A079291.P6213178484871835985

`∑[a(n-1)+a(n-1)+a(n-2)]²` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A079291.P6213178484871835985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A079291.P6213178484871835985

namespace A079291

/-- `∑[a(n-1)+a(n-1)+a(n-2)]²` -/
def P6213178484871835985.Spec : Prop :=
  ∀ n, (P6213178484871835985.a n : ℤ) = A079291 n

end A079291

/-! ## A079291.P17603407272045849560

`∑[a(n-2)-a(n-1)-a(n-1)]²` with `a(0)=0, a(1)=-1, a(2)=3`
-/

namespace A079291.P17603407272045849560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 3] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A079291.P17603407272045849560

namespace A079291

/-- `∑[a(n-2)-a(n-1)-a(n-1)]²` -/
def P17603407272045849560.Spec : Prop :=
  ∀ n, P17603407272045849560.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17603407272045849560.correct : P17603407272045849560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P17603407272045849560.f1, A079291.P17603407272045849560.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a]

end A079291

/-! ## A079291.P6311344426395482184

`6*a(n-1)-a(n-2)-2*(-1)^n` with `a(0)=0, a(1)=1`
-/

namespace A079291.P6311344426395482184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  6 * a (n - 1) - a (n - 2) - 2 * (-1) ^ n

end

end A079291.P6311344426395482184

namespace A079291

/-- `6*a(n-1)-a(n-2)-2*(-1)^n` -/
def P6311344426395482184.Spec : Prop :=
  ∀ n, P6311344426395482184.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6311344426395482184.correct : P6311344426395482184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P6311344426395482184.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a]

end A079291

/-! ## A079291.P3613843400555639453

`((((1-sqrt(2))^n+(1+sqrt(2))^n)/2)²+(-1)^(n+1))/2`
-/

namespace A079291.P3613843400555639453
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((((1 - Real.sqrt (2 : ℝ)) ^ n + (1 + Real.sqrt (2 : ℝ)) ^ n) / 2) ^ 2 + ((-1) ^ (n + 1) : ℝ)) / 2

end

end A079291.P3613843400555639453

namespace A079291

/-- `((((1-sqrt(2))^n+(1+sqrt(2))^n)/2)²+(-1)^(n+1))/2` -/
def P3613843400555639453.Spec : Prop :=
  ∀ n, P3613843400555639453.a n = (A079291 n : ℝ)

end A079291

/-! ## A079291.P10006350963630546621

`Δ[A171842(n)]²`
-/

namespace A079291.P10006350963630546621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171842 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A079291.P10006350963630546621

namespace A079291

/-- `Δ[A171842(n)]²` -/
def P10006350963630546621.Spec : Prop :=
  ∀ n, P10006350963630546621.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10006350963630546621.correct : P10006350963630546621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P10006350963630546621.f1, A079291.P10006350963630546621.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A171842, A171842.P6024485262244088132.a]

end A079291

/-! ## A079291.P3332928051237511533

`A176981(n+1)²`
-/

namespace A079291.P3332928051237511533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176981 (n + 1) ^ 2

end

end A079291.P3332928051237511533

namespace A079291

/-- `A176981(n+1)²` -/
def P3332928051237511533.Spec : Prop :=
  ∀ n, P3332928051237511533.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3332928051237511533.correct : P3332928051237511533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P3332928051237511533.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A176981, A176981.P6976193817335462170.a]

end A079291

/-! ## A079291.P1223910218041668312

`(1-A174191(n))²`
-/

namespace A079291.P1223910218041668312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A174191 n) ^ 2

end

end A079291.P1223910218041668312

namespace A079291

/-- `(1-A174191(n))²` -/
def P1223910218041668312.Spec : Prop :=
  ∀ n, P1223910218041668312.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1223910218041668312.correct : P1223910218041668312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P1223910218041668312.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A174191, A174191.P2126176400558335772.a]

end A079291

/-! ## A079291.P8260655670955257467

`A215936(n+2)²`
-/

namespace A079291.P8260655670955257467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215936 (n + 2) ^ 2

end

end A079291.P8260655670955257467

namespace A079291

/-- `A215936(n+2)²` -/
def P8260655670955257467.Spec : Prop :=
  ∀ n, P8260655670955257467.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8260655670955257467.correct : P8260655670955257467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P8260655670955257467.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A215936, A215936.P2239609118540211987.a]

end A079291

/-! ## A079291.P2212093551272141426

`A002965(2*n)²`
-/

namespace A079291.P2212093551272141426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (2 * n) ^ 2

end

end A079291.P2212093551272141426

namespace A079291

/-- `A002965(2*n)²` -/
def P2212093551272141426.Spec : Prop :=
  ∀ n, P2212093551272141426.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2212093551272141426.correct : P2212093551272141426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P2212093551272141426.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A002965, A002965.P15097078351005189053.a]

end A079291

/-! ## A079291.P8730001742961464764

`A116558(2*n)²`
-/

namespace A079291.P8730001742961464764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116558 (2 * n) ^ 2

end

end A079291.P8730001742961464764

namespace A079291

/-- `A116558(2*n)²` -/
def P8730001742961464764.Spec : Prop :=
  ∀ n, P8730001742961464764.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8730001742961464764.correct : P8730001742961464764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P8730001742961464764.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A116558, A116558.P11988201399129338597.a]

end A079291

/-! ## A079291.P1118232972750844025

`A135153(2*n)²`
-/

namespace A079291.P1118232972750844025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135153 (2 * n) ^ 2

end

end A079291.P1118232972750844025

namespace A079291

/-- `A135153(2*n)²` -/
def P1118232972750844025.Spec : Prop :=
  ∀ n, P1118232972750844025.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1118232972750844025.correct : P1118232972750844025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P1118232972750844025.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A135153, A135153.P17321168764094808209.a]

end A079291

/-! ## A079291.P8772424043049994619

`A249576(3*n)²`
-/

namespace A079291.P8772424043049994619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (3 * n) ^ 2

end

end A079291.P8772424043049994619

namespace A079291

/-- `A249576(3*n)²` -/
def P8772424043049994619.Spec : Prop :=
  ∀ n, P8772424043049994619.a n = A079291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8772424043049994619.correct : P8772424043049994619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079291] [A079291.P8772424043049994619.a, A079291.P10024746228279506186.a] [A000129, A000129.P3563729298025900801.a, A249576, A249576.P1518874828092032459.a]

end A079291

/-!
# A079292: Near twin primes of order 12: twin primes p,p+2 such that p+12 and p+14 are primes.

The programs for A079292, there is no canonical definition to state claims against.
-/

/-! ## A079292.P15157030555046116524

`∩[A046135(n+1), A153417(n+1)]`
-/

namespace A079292.P15157030555046116524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046135 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079292.P15157030555046116524

/-! ## A079292.P9237298591425678832

`∩[A046133(n+1)-2, A046133(n+1)]`
-/

namespace A079292.P9237298591425678832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046133 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046133 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079292.P9237298591425678832

/-! ## A079292.P1548536438950523041

`A140564(1+4*n)`
-/

namespace A079292.P1548536438950523041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (1 + 4 * n)

end

end A079292.P1548536438950523041

/-! ## A079292.P16004588661026622161

`A140564(record[xor(3, n)])-12`
-/

namespace A079292.P16004588661026622161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) - 12

end

end A079292.P16004588661026622161

/-! ## A079292.P7068658329161044833

`A140564(xor(2, 4*n))-2`
-/

namespace A079292.P7068658329161044833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (Nat.xor 2 (4 * n)) - 2

end

end A079292.P7068658329161044833

/-! ## A079292.P12145010786246436588

`p?[A140564(n+1)-n%4]`
-/

namespace A079292.P12145010786246436588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (n + 1) - ((n % 4 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079292.P12145010786246436588

/-! ## A079292.P4801603208177478852

`record[A140564(A086970(n))]`
-/

namespace A079292.P4801603208177478852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (A086970 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079292.P4801603208177478852

/-! ## A079292.P3370867417524472423

`A140564(A016825(n))-2`
-/

namespace A079292.P3370867417524472423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (A016825 n).toNat - 2

end

end A079292.P3370867417524472423

/-! ## A079292.P8711873411261667054

`p?[A140564(n+1)-A007877(n)]`
-/

namespace A079292.P8711873411261667054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (n + 1) - A007877 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079292.P8711873411261667054

/-! ## A079292.P2045331658032714210

`p?[A140564(n+1)-A010873(n)]`
-/

namespace A079292.P2045331658032714210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (n + 1) - A010873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079292.P2045331658032714210

/-! ## A079292.P17159621685959166282

`p?[A140564(n+1)-A126773(n+1)]`
-/

namespace A079292.P17159621685959166282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (n + 1) - A126773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079292.P17159621685959166282

/-! ## A079292.P2402899849529057462

`p?[A140564(n+1)-A277698(n+1)]`
-/

namespace A079292.P2402899849529057462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140564 (n + 1) - A277698 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A079292.P2402899849529057462

/-!
# A079295: (D(p)-6)/(12p) where D(p) denotes the denominator of the 2p-th Bernoulli number and p runs through the primes.

The programs for A079295, the canonical program `A079295.P17127191197915102483` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079295 has offset 1).

The definition of A079295 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079295.P17127191197915102483

`A101264(A000040(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A079295

/-- `A101264(A000040(n+1))` -/
def P17127191197915102483.Spec : Prop :=
  ∀ n, P17127191197915102483.a n = A079295 (n + 1)

theorem P17127191197915102483.correct : P17127191197915102483.Spec := by
  intro n
  simp only [A079295, Nat.add_sub_cancel]

end A079295

/-! ## A079295.P3266444132068979146

`col(A058888(1+n))`
-/

namespace A079295.P3266444132068979146
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A058888 (1 + n)).toNat

end

end A079295.P3266444132068979146

namespace A079295

/-- `col(A058888(1+n))` -/
def P3266444132068979146.Spec : Prop :=
  ∀ n, (P3266444132068979146.a n : ℤ) = A079295 (n + 1)

end A079295

/-! ## A079295.P17951186300941413836

`A248597(1+n)%2`
-/

namespace A079295.P17951186300941413836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248597 (1 + n)) 2

end

end A079295.P17951186300941413836

namespace A079295

/-- `A248597(1+n)%2` -/
def P17951186300941413836.Spec : Prop :=
  ∀ n, P17951186300941413836.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P11429251052695576311

`val(A248596(n+1), 2)`
-/

namespace A079295.P11429251052695576311
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A248596 (n + 1)).toNat 2

end

end A079295.P11429251052695576311

namespace A079295

/-- `val(A248596(n+1), 2)` -/
def P11429251052695576311.Spec : Prop :=
  ∀ n, (P11429251052695576311.a n : ℤ) = A079295 (n + 1)

end A079295

/-! ## A079295.P9938361343080340522

`C(2, A072056(n+1))`
-/

namespace A079295.P9938361343080340522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A072056 (n + 1)).toNat

end

end A079295.P9938361343080340522

namespace A079295

/-- `C(2, A072056(n+1))` -/
def P9938361343080340522.Spec : Prop :=
  ∀ n, (P9938361343080340522.a n : ℤ) = A079295 (n + 1)

end A079295

/-! ## A079295.P7736378853391309863

`C(2, A266225(n+1))`
-/

namespace A079295.P7736378853391309863
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A266225 (n + 1)).toNat

end

end A079295.P7736378853391309863

namespace A079295

/-- `C(2, A266225(n+1))` -/
def P7736378853391309863.Spec : Prop :=
  ∀ n, (P7736378853391309863.a n : ℤ) = A079295 (n + 1)

end A079295

/-! ## A079295.P1013184886339519063

`C(2, A278230(n+1))`
-/

namespace A079295.P1013184886339519063
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A278230 (n + 1)).toNat

end

end A079295.P1013184886339519063

namespace A079295

/-- `C(2, A278230(n+1))` -/
def P1013184886339519063.Spec : Prop :=
  ∀ n, (P1013184886339519063.a n : ℤ) = A079295 (n + 1)

end A079295

/-! ## A079295.P11984151919018299540

`61%A181697(n+1)`
-/

namespace A079295.P11984151919018299540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 61 (A181697 (n + 1))

end

end A079295.P11984151919018299540

namespace A079295

/-- `61%A181697(n+1)` -/
def P11984151919018299540.Spec : Prop :=
  ∀ n, P11984151919018299540.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P14942974148411633922

`Δ[fp[A072192(n+1)]]`
-/

namespace A079295.P14942974148411633922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072192 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A079295.P14942974148411633922

namespace A079295

/-- `Δ[fp[A072192(n+1)]]` -/
def P14942974148411633922.Spec : Prop :=
  ∀ n, P14942974148411633922.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P4240371300104259765

`floor(1/A023595(n+1))`
-/

namespace A079295.P4240371300104259765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A023595 (n + 1) : ℚ)⌋

end

end A079295.P4240371300104259765

namespace A079295

/-- `floor(1/A023595(n+1))` -/
def P4240371300104259765.Spec : Prop :=
  ∀ n, P4240371300104259765.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P11115039233236702877

`floor(1/A059787(n+1))`
-/

namespace A079295.P11115039233236702877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A059787 (n + 1) : ℚ)⌋

end

end A079295.P11115039233236702877

namespace A079295

/-- `floor(1/A059787(n+1))` -/
def P11115039233236702877.Spec : Prop :=
  ∀ n, P11115039233236702877.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P15528562103439889587

`round(1/A035096(n+1))`
-/

namespace A079295.P15528562103439889587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A035096 (n + 1) : ℚ))

end

end A079295.P15528562103439889587

namespace A079295

/-- `round(1/A035096(n+1))` -/
def P15528562103439889587.Spec : Prop :=
  ∀ n, P15528562103439889587.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P14928694627057581789

`round(A071629(n+1)/5)`
-/

namespace A079295.P14928694627057581789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A071629 (n + 1) : ℚ) / 5)

end

end A079295.P14928694627057581789

namespace A079295

/-- `round(A071629(n+1)/5)` -/
def P14928694627057581789.Spec : Prop :=
  ∀ n, P14928694627057581789.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P9773906611630559939

`A011662(A071630(n+1))`
-/

namespace A079295.P9773906611630559939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011662 (A071630 (n + 1)).toNat

end

end A079295.P9773906611630559939

namespace A079295

/-- `A011662(A071630(n+1))` -/
def P9773906611630559939.Spec : Prop :=
  ∀ n, P9773906611630559939.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P17127564505432787728

`A000089(A219433(n+1))`
-/

namespace A079295.P17127564505432787728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000089 (A219433 (n + 1)).toNat

end

end A079295.P17127564505432787728

namespace A079295

/-- `A000089(A219433(n+1))` -/
def P17127564505432787728.Spec : Prop :=
  ∀ n, P17127564505432787728.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P11569699891192093799

`A000035(A248597(n+1))`
-/

namespace A079295.P11569699891192093799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A248597 (n + 1)).toNat

end

end A079295.P11569699891192093799

namespace A079295

/-- `A000035(A248597(n+1))` -/
def P11569699891192093799.Spec : Prop :=
  ∀ n, P11569699891192093799.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P13421343648948248239

`A005369(A248596(n+1))`
-/

namespace A079295.P13421343648948248239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 (A248596 (n + 1)).toNat

end

end A079295.P13421343648948248239

namespace A079295

/-- `A005369(A248596(n+1))` -/
def P13421343648948248239.Spec : Prop :=
  ∀ n, P13421343648948248239.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P8543371958572773374

`A208575(A248596(n+1)+1)`
-/

namespace A079295.P8543371958572773374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208575 (A248596 (n + 1) + 1).toNat

end

end A079295.P8543371958572773374

namespace A079295

/-- `A208575(A248596(n+1)+1)` -/
def P8543371958572773374.Spec : Prop :=
  ∀ n, P8543371958572773374.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P15250407141516616036

`and(A016760(n), A248597(n+1))`
-/

namespace A079295.P15250407141516616036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016760 n) (A248597 (n + 1))

end

end A079295.P15250407141516616036

namespace A079295

/-- `and(A016760(n), A248597(n+1))` -/
def P15250407141516616036.Spec : Prop :=
  ∀ n, P15250407141516616036.a n = A079295 (n + 1)

end A079295

/-! ## A079295.P3308120489753430909

`and(A016820(n), A248597(n+1))`
-/

namespace A079295.P3308120489753430909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016820 n) (A248597 (n + 1))

end

end A079295.P3308120489753430909

namespace A079295

/-- `and(A016820(n), A248597(n+1))` -/
def P3308120489753430909.Spec : Prop :=
  ∀ n, P3308120489753430909.a n = A079295 (n + 1)

end A079295

/-!
# A079297: Triangle read by rows: the k-th column is an arithmetic progression with difference 2k-1 and the top entry is the hexagonal number k*(2*k-1) (A000384).

The programs for A079297, the canonical program `A079297.P2773243461611558512` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079297 has offset 1).

The definition of A079297 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079297.P2773243461611558512

`(row(n)+1)*(2*(col(n)+1)-1)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079297

/-- `(row(n)+1)*(2*(col(n)+1)-1)` -/
def P2773243461611558512.Spec : Prop :=
  ∀ n, P2773243461611558512.a n = A079297 (n + 1)

theorem P2773243461611558512.correct : P2773243461611558512.Spec := by
  intro n
  simp only [A079297, Nat.add_sub_cancel]

end A079297

/-! ## A079297.P12540691458404460218

`(1+2*col(n))*∑[char[∑[n]]]`
-/

namespace A079297.P12540691458404460218
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + 2 * SequenceMachineLib.triCol n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A079297.P12540691458404460218

namespace A079297

/-- `(1+2*col(n))*∑[char[∑[n]]]` -/
def P12540691458404460218.Spec : Prop :=
  ∀ n, (P12540691458404460218.a n : ℤ) = A079297 (n + 1)

end A079297

/-! ## A079297.P2280958865541166535

`(2*col(n)+1)*(row(n)+1)`
-/

namespace A079297.P2280958865541166535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triRow n + 1)

end

end A079297.P2280958865541166535

namespace A079297

/-- `(2*col(n)+1)*(row(n)+1)` -/
def P2280958865541166535.Spec : Prop :=
  ∀ n, (P2280958865541166535.a n : ℤ) = A079297 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P2280958865541166535.correct : P2280958865541166535.Spec := by
  intro n
  simp only [A079297, Nat.add_sub_cancel, A079297.P2280958865541166535.a, A079297.P2773243461611558512.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A079297

/-! ## A079297.P10087540439353548373

`(2*(n-C(∑[char[∑[n]]], 2))+1)*∑[char[∑[n]]]`
-/

namespace A079297.P10087540439353548373
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)) + 1) * ((∑ j ∈ Finset.range (n + 1), f4 j : ℕ) : ℤ)

end

end A079297.P10087540439353548373

namespace A079297

/-- `(2*(n-C(∑[char[∑[n]]], 2))+1)*∑[char[∑[n]]]` -/
def P10087540439353548373.Spec : Prop :=
  ∀ n, P10087540439353548373.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P8811725692591801520

`A244418(n+1)+col(n)`
-/

namespace A079297.P8811725692591801520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244418 (n + 1) + (SequenceMachineLib.triCol n : ℤ)

end

end A079297.P8811725692591801520

namespace A079297

/-- `A244418(n+1)+col(n)` -/
def P8811725692591801520.Spec : Prop :=
  ∀ n, P8811725692591801520.a n = A079297 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8811725692591801520.correct : P8811725692591801520.Spec := by
  intro n
  simp only [A079297, Nat.add_sub_cancel, A079297.P8811725692591801520.a, A079297.P2773243461611558512.a, A244418, A244418.P1954470972308758329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079297

/-! ## A079297.P16763045191374674997

`(row(n)+1)*A005408(col(n))`
-/

namespace A079297.P16763045191374674997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1 : ℤ) * A005408 (SequenceMachineLib.triCol n)

end

end A079297.P16763045191374674997

namespace A079297

/-- `(row(n)+1)*A005408(col(n))` -/
def P16763045191374674997.Spec : Prop :=
  ∀ n, P16763045191374674997.a n = A079297 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16763045191374674997.correct : P16763045191374674997.Spec := by
  intro n
  simp only [A079297, Nat.add_sub_cancel, A079297.P16763045191374674997.a, A079297.P2773243461611558512.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079297

/-! ## A079297.P4766152275898265008

`∑[char[∑[n]]]*A158405(n+1)`
-/

namespace A079297.P4766152275898265008
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A158405 (n + 1)

end

end A079297.P4766152275898265008

namespace A079297

/-- `∑[char[∑[n]]]*A158405(n+1)` -/
def P4766152275898265008.Spec : Prop :=
  ∀ n, P4766152275898265008.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P10712420874417732936

`2*A075362(n+1)-∑[char[∑[n]]]`
-/

namespace A079297.P10712420874417732936
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A075362 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A079297.P10712420874417732936

namespace A079297

/-- `2*A075362(n+1)-∑[char[∑[n]]]` -/
def P10712420874417732936.Spec : Prop :=
  ∀ n, P10712420874417732936.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P11173314186290117455

`(2*A002262(n)+1)*∑[char[∑[n]]]`
-/

namespace A079297.P11173314186290117455
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A002262 n + 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A079297.P11173314186290117455

namespace A079297

/-- `(2*A002262(n)+1)*∑[char[∑[n]]]` -/
def P11173314186290117455.Spec : Prop :=
  ∀ n, P11173314186290117455.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P18389843083038880635

`A151890(n)+A002260(n+1)`
-/

namespace A079297.P18389843083038880635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151890 n + A002260 (n + 1)

end

end A079297.P18389843083038880635

namespace A079297

/-- `A151890(n)+A002260(n+1)` -/
def P18389843083038880635.Spec : Prop :=
  ∀ n, P18389843083038880635.a n = A079297 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18389843083038880635.correct : P18389843083038880635.Spec := by
  intro n
  simp only [A079297, Nat.add_sub_cancel, A079297.P18389843083038880635.a, A079297.P2773243461611558512.a, A002260, A002260.P9170571874073898642.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079297

/-! ## A079297.P16804812511347376262

`A244418(n+1)+A002262(n)`
-/

namespace A079297.P16804812511347376262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244418 (n + 1) + A002262 n

end

end A079297.P16804812511347376262

namespace A079297

/-- `A244418(n+1)+A002262(n)` -/
def P16804812511347376262.Spec : Prop :=
  ∀ n, P16804812511347376262.a n = A079297 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16804812511347376262.correct : P16804812511347376262.Spec := by
  intro n
  simp only [A079297, Nat.add_sub_cancel, A079297.P16804812511347376262.a, A079297.P2773243461611558512.a, A002262, A002262.P17823619022233514403.a, A244418, A244418.P1954470972308758329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079297

/-! ## A079297.P10670509673057376048

`A127780(n+1)-A025581(n)`
-/

namespace A079297.P10670509673057376048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127780 (n + 1) - A025581 n

end

end A079297.P10670509673057376048

namespace A079297

/-- `A127780(n+1)-A025581(n)` -/
def P10670509673057376048.Spec : Prop :=
  ∀ n, P10670509673057376048.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P1980440826011195500

`(A127948(n)+A003056(n))*A002024(n+1)`
-/

namespace A079297.P1980440826011195500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A127948 n + A003056 n) * A002024 (n + 1)

end

end A079297.P1980440826011195500

namespace A079297

/-- `(A127948(n)+A003056(n))*A002024(n+1)` -/
def P1980440826011195500.Spec : Prop :=
  ∀ n, P1980440826011195500.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P11111860499941960438

`A158405(n+1)+A003056(n)*A158405(n+1)`
-/

namespace A079297.P11111860499941960438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158405 (n + 1) + A003056 n * A158405 (n + 1)

end

end A079297.P11111860499941960438

namespace A079297

/-- `A158405(n+1)+A003056(n)*A158405(n+1)` -/
def P11111860499941960438.Spec : Prop :=
  ∀ n, P11111860499941960438.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P6121704452226125705

`A002024(n+1)*A143218(n+1)/A131507(n)`
-/

namespace A079297.P6121704452226125705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002024 (n + 1) * A143218 (n + 1) : ℚ) / (A131507 n : ℚ)

end

end A079297.P6121704452226125705

namespace A079297

/-- `A002024(n+1)*A143218(n+1)/A131507(n)` -/
def P6121704452226125705.Spec : Prop :=
  ∀ n, P6121704452226125705.a n = (A079297 (n + 1) : ℚ)

end A079297

/-! ## A079297.P6281748653679653808

`A075362(n+1)+A075362(n+1)-A002024(n+1)`
-/

namespace A079297.P6281748653679653808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075362 (n + 1) + (A075362 (n + 1) - A002024 (n + 1))

end

end A079297.P6281748653679653808

namespace A079297

/-- `A075362(n+1)+A075362(n+1)-A002024(n+1)` -/
def P6281748653679653808.Spec : Prop :=
  ∀ n, P6281748653679653808.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P2635689168594181413

`A215631(n+1)-(A215630(n+1)+A002024(n+1))`
-/

namespace A079297.P2635689168594181413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215631 (n + 1) - (A215630 (n + 1) + A002024 (n + 1))

end

end A079297.P2635689168594181413

namespace A079297

/-- `A215631(n+1)-(A215630(n+1)+A002024(n+1))` -/
def P2635689168594181413.Spec : Prop :=
  ∀ n, P2635689168594181413.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P13598595468672547578

`(A014132(n+1)-A038722(n+1))*A002024(n+1)`
-/

namespace A079297.P13598595468672547578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014132 (n + 1) - A038722 (n + 1)) * A002024 (n + 1)

end

end A079297.P13598595468672547578

namespace A079297

/-- `(A014132(n+1)-A038722(n+1))*A002024(n+1)` -/
def P13598595468672547578.Spec : Prop :=
  ∀ n, P13598595468672547578.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P18350138827498134700

`A327724(A001614(n+1))`
-/

namespace A079297.P18350138827498134700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327724 (A001614 (n + 1)).toNat

end

end A079297.P18350138827498134700

namespace A079297

/-- `A327724(A001614(n+1))` -/
def P18350138827498134700.Spec : Prop :=
  ∀ n, P18350138827498134700.a n = A079297 (n + 1)

end A079297

/-! ## A079297.P17871878832885403626

`∑[char[∑[n]]]*A074294(2*n+1)`
-/

namespace A079297.P17871878832885403626
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A074294 (2 * n + 1)

end

end A079297.P17871878832885403626

namespace A079297

/-- `∑[char[∑[n]]]*A074294(2*n+1)` -/
def P17871878832885403626.Spec : Prop :=
  ∀ n, P17871878832885403626.a n = A079297 (n + 1)

end A079297

/-!
# A079298: Binomial numbers: of the form a^k +- b^k for k >= 2.

The programs for A079298, there is no canonical definition to state claims against.
-/

/-! ## A079298.P4950621284678760715

`comp[A079299(1+n)]`
-/

namespace A079298.P4950621284678760715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079299 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079298.P4950621284678760715

/-! ## A079298.P10787318846958510857

`comp[A007947(A081593(n+2)+1)]`
-/

namespace A079298.P10787318846958510857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A081593 (n + 2) + 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079298.P10787318846958510857

/-! ## A079298.P14968047134348957500

`comp[A007947(A077591(2*(n+1)))]`
-/

namespace A079298.P14968047134348957500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A077591 (2 * (n + 1))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079298.P14968047134348957500

/-! ## A079298.P15308503132805004904

`comp[A062316(A084453(n+1)*A286520(3*n+5))]`
-/

namespace A079298.P15308503132805004904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062316 (A084453 (n + 1) * A286520 (3 * n + 5)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079298.P15308503132805004904

/-! ## A079298.P71177756802317999

`comp[2*∏{p}[n+A367580(n+3), #]]`
-/

namespace A079298.P71177756802317999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A367580 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∏ p ∈ Nat.primeFactors (f2 n).natAbs, p)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A079298.P71177756802317999

/-! ## A079298.P3541222061569459990

`comp[A007947(A296910(2*(n+1))²)]`
-/

namespace A079298.P3541222061569459990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A296910 (2 * (n + 1)) ^ 2).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079298.P3541222061569459990

/-! ## A079298.P15282873616017657620

`lt[A001479(A006562(n+1)), A000118(2*(n+2))]`
-/

namespace A079298.P15282873616017657620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001479 (A006562 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (2 * (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079298.P15282873616017657620

/-! ## A079298.P17813679486949640240

`comp[A197127(A266213(n+3)+n)]`
-/

namespace A079298.P17813679486949640240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197127 (A266213 (n + 3) + (n : ℤ)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079298.P17813679486949640240

/-!
# A079299: Not a binomial number: not of form a^k +- b^k for k >= 2.

The programs for A079299, there is no canonical definition to state claims against.
-/

/-! ## A079299.P10660472002868436597

`comp[A079298(1+n)]`
-/

namespace A079299.P10660472002868436597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079298 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079299.P10660472002868436597

/-! ## A079299.P6889272943665714026

`eq[A010686(A033638(n)), A260728(n)]`
-/

namespace A079299.P6889272943665714026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010686 (A033638 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079299.P6889272943665714026

/-! ## A079299.P10781133760237818402

`eq[A165326(A002620(n)), A260728(n)]`
-/

namespace A079299.P10781133760237818402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 (A002620 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079299.P10781133760237818402

/-! ## A079299.P174561762821618856

`eq[A010686(A004116(n+1)), A260728(n)]`
-/

namespace A079299.P174561762821618856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010686 (A004116 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079299.P174561762821618856

/-! ## A079299.P9552579546491346886

`A005843(eq[A020639(n+1), A260728(n²)])`
-/

namespace A079299.P9552579546491346886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260728 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A079299.P9552579546491346886

