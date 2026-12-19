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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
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
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C052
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A192700: Number of 2X5 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 2 zero-sum 5-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192700, there is no canonical definition to state claims against.
-/

/-! ## A192700.P797603868176539240

`A192710(n+11+A000292(n+5))`
-/

namespace A192700.P797603868176539240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192710 ((n + 11 : ℤ) + A000292 (n + 5)).toNat

end

end A192700.P797603868176539240

/-!
# A192701: Number of 3X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 3 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192701, there is no canonical definition to state claims against.
-/

/-! ## A192701.P5727234442608700596

`A396333(1+n)+A016727(n+1)`
-/

namespace A192701.P5727234442608700596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396333 (1 + n) + A016727 (n + 1)

end

end A192701.P5727234442608700596

/-! ## A192701.P14614708113273148282

`A192710(A000292(n+2)+Δ[A000292(n+4)])`
-/

namespace A192701.P14614708113273148282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192710 (A000292 (n + 2) + (f1 (n + 1) - f1 n)).toNat

end

end A192701.P14614708113273148282

/-! ## A192701.P3465867930335162256

`∑[A287636(n+1)+A287619(A297196(n))]`
-/

namespace A192701.P3465867930335162256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287636 (n + 1) + A287619 (A297196 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192701.P3465867930335162256

/-! ## A192701.P11396528530734738260

`∑[A287636(n+1)+A010054(A287644(n+1))]`
-/

namespace A192701.P11396528530734738260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287636 (n + 1) + A010054 (A287644 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192701.P11396528530734738260

/-! ## A192701.P16692171846321515052

`∑[A287636(n+1)+A287619(A287645(n+1))]`
-/

namespace A192701.P16692171846321515052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287636 (n + 1) + A287619 (A287645 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192701.P16692171846321515052

/-!
# A192702: Number of 3X3 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 3 zero-sum 3-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192702, there is no canonical definition to state claims against.
-/

/-! ## A192702.P8064115534822344015

`A192710(A255993(n+3)+4)`
-/

namespace A192702.P8064115534822344015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192710 (A255993 (n + 3) + 4).toNat

end

end A192702.P8064115534822344015

/-!
# A192703: Number of 4X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 4 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192703, there is no canonical definition to state claims against.
-/

/-! ## A192703.P13495237403799378921

`A192710(A000217(n+7)+∑[A000217(n+3)])`
-/

namespace A192703.P13495237403799378921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192710 (A000217 (n + 7) + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A192703.P13495237403799378921

/-! ## A192703.P3832380480992277178

`∑[A003174(2*n+1)-∏{p}[n+1, (n+1)/#]%(n+1)]`
-/

namespace A192703.P3832380480992277178
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003174 (2 * n + 1) - Int.tmod (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f2 n), (n + 1 : ℚ) / (p : ℚ))) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192703.P3832380480992277178

/-! ## A192703.P3695971543921081541

`∑[Δ[A055642(A162172(n))]+n²+2]`
-/

namespace A192703.P3695971543921081541
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A162172 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + (n ^ 2 : ℤ) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192703.P3695971543921081541

/-! ## A192703.P4067707711794630282

`A049480(n+1)+A001227(A008514(n))`
-/

namespace A192703.P4067707711794630282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049480 (n + 1) + A001227 (A008514 n).toNat

end

end A192703.P4067707711794630282

/-!
# A192704: Number of 4X3 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 4 zero-sum 3-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192704, there is no canonical definition to state claims against.
-/

/-! ## A192704.P4667660236447457606

`A192710(A000096(n+8)+∑[A000096(n+3)])`
-/

namespace A192704.P4667660236447457606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192710 (A000096 (n + 8) + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A192704.P4667660236447457606

/-!
# A192705: Number of 5X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 5 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192705, there is no canonical definition to state claims against.
-/

/-! ## A192705.P15582188739595038939

`A192710(A000217(n+9)+∑[A000217(n+4)])`
-/

namespace A192705.P15582188739595038939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192710 (A000217 (n + 9) + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A192705.P15582188739595038939

/-! ## A192705.P847978165954983234

`A185195(A062478(n+2))`
-/

namespace A192705.P847978165954983234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185195 (A062478 (n + 2)).toNat

end

end A192705.P847978165954983234

/-! ## A192705.P2438289372872589366

`∑[A113220(∑[A398231(2*n+3)+1])+1]`
-/

namespace A192705.P2438289372872589366
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398231 (2 * n + 3) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113220 (∑ j ∈ Finset.range (n + 1), f2 j).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192705.P2438289372872589366

/-!
# A192706: Number of 6X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 6 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192706, there is no canonical definition to state claims against.
-/

/-! ## A192706.P6515382879337585759

`∑{#}[(n+1)², A000177(#)]`
-/

namespace A192706.P6515382879337585759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000177 k

end

end A192706.P6515382879337585759

/-! ## A192706.P2277688466194509457

`A192710(A002061(n+9)+∑[A000217(n+4)])`
-/

namespace A192706.P2277688466194509457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192710 (A002061 (n + 9) + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A192706.P2277688466194509457

/-!
# A192707: Number of 7X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 7 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192707, there is no canonical definition to state claims against.
-/

/-! ## A192707.P11145778782901549745

`A342742(2^n)+A342735(n+1)`
-/

namespace A192707.P11145778782901549745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342742 (2 ^ n) + A342735 (n + 1)

end

end A192707.P11145778782901549745

/-!
# A192708: Number of 8X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 8 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192708, there is no canonical definition to state claims against.
-/

/-! ## A192708.P16208153205171625143

`A083382(A268347(3*n+2)-1)+1`
-/

namespace A192708.P16208153205171625143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083382 (A268347 (3 * n + 2) - 1).toNat + 1

end

end A192708.P16208153205171625143

/-!
# A192709: Number of 9X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 9 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192709, there is no canonical definition to state claims against.
-/

/-! ## A192709.P1320795791439117841

`A247618(n)+A001221(A119906(n))`
-/

namespace A192709.P1320795791439117841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247618 n + A001221 (A119906 n).toNat

end

end A192709.P1320795791439117841

/-! ## A192709.P17325873318421643743

`A247618(n)+A001222(A365995(n+1)+1)`
-/

namespace A192709.P17325873318421643743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247618 n + A001222 (A365995 (n + 1) + 1).toNat

end

end A192709.P17325873318421643743

/-!
# A192710: T(i,j,k) = Number of i X j integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*k^2 (number of sets of i zero-sum j-vectors with total modulus squared not more than 2*k^2, ignoring vector and component permutations), 3d array by constant coordinate sum planes: (((T(i+1,j+1,s-i-j+1), j=0..s-i), i=0..s), s=0..infinity).

The programs for A192710, there is no canonical definition to state claims against.
-/

/-! ## A192710.P17485014067302501305

`gcd(A093653(A156146(n+1)), A097477(n+1))`
-/

namespace A192710.P17485014067302501305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A093653 (A156146 (n + 1)).toNat) (A097477 (n + 1))

end

end A192710.P17485014067302501305

/-! ## A192710.P2182191485243744861

`gcd(A047417(A189953(n+1)), A298597(n+1))`
-/

namespace A192710.P2182191485243744861
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A047417 (A189953 (n + 1)).toNat) (A298597 (n + 1))

end

end A192710.P2182191485243744861

/-! ## A192710.P4501253344983845306

`gcd(A071562(n+1), A243288(A034878(n+1)))`
-/

namespace A192710.P4501253344983845306
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071562 (n + 1)) (A243288 (A034878 (n + 1)).toNat)

end

end A192710.P4501253344983845306

/-! ## A192710.P1383635180004050510

`gcd(A067595(A195232(n+1)), A273071(n+1))`
-/

namespace A192710.P1383635180004050510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A067595 (A195232 (n + 1)).toNat) (A273071 (n + 1))

end

end A192710.P1383635180004050510

/-! ## A192710.P3229941596785843258

`A089309(∑[A290311(2*(n+2))]+1)`
-/

namespace A192710.P3229941596785843258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290311 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A192710.P3229941596785843258

/-!
# A192711: Number of 10 X 2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 10 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192711, there is no canonical definition to state claims against.
-/

/-! ## A192711.P13399501649089853452

`A194439(3*n+2)+∑[A000041(2*n)]`
-/

namespace A192711.P13399501649089853452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194439 (3 * n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192711.P13399501649089853452

/-! ## A192711.P7318571269209541136

`A201509(n)+A000006(A073381(n))`
-/

namespace A192711.P7318571269209541136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201509 n + A000006 (A073381 n).toNat

end

end A192711.P7318571269209541136

/-!
# A192712: Number of 11X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 11 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192712, there is no canonical definition to state claims against.
-/

/-! ## A192712.P6767040568739326616

`A194439(3*n+4)-A046746(n)`
-/

namespace A192712.P6767040568739326616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194439 (3 * n + 4) - A046746 n

end

end A192712.P6767040568739326616

/-! ## A192712.P17141548957059932462

`A370593(3*n+2)+A010054(A001541(n))`
-/

namespace A192712.P17141548957059932462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370593 (3 * n + 2) + A010054 (A001541 n).toNat

end

end A192712.P17141548957059932462

/-!
# A192713: Number of 12X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 12 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192713, there is no canonical definition to state claims against.
-/

/-! ## A192713.P949451932746793430

`∑[A297531(∑[A002478(n)])]`
-/

namespace A192713.P949451932746793430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002478 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297531 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192713.P949451932746793430

/-! ## A192713.P6617504798390464657

`A028846(n+1)+∑[A194439(3*n+2)]`
-/

namespace A192713.P6617504798390464657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194439 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028846 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192713.P6617504798390464657

/-!
# A192714: Number of 13X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 13 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192714, there is no canonical definition to state claims against.
-/

/-! ## A192714.P6229656464366309757

`∑[A051952(2*n+1)]-floor((n-1)/2)`
-/

namespace A192714.P6229656464366309757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051952 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ⌊((n : ℤ) - 1 : ℚ) / 2⌋

end

end A192714.P6229656464366309757

/-!
# A192715: Number of 14X2 integer matrices with each row summing to zero, row elements in nondecreasing order, rows in lexicographically nondecreasing order, and the sum of squares of the elements <= 2*n^2 (number of collections of 14 zero-sum 2-vectors with total modulus squared not more than 2*n^2, ignoring vector and component permutations).

The programs for A192715, there is no canonical definition to state claims against.
-/

/-! ## A192715.P6208589835654167253

`A335838(A337854(n))+∏{p}[n+1, #^val(n+1, #²)]`
-/

namespace A192715.P6208589835654167253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335838 (A337854 n).toNat + ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℤ)

end

end A192715.P6208589835654167253

/-! ## A192715.P8533847459278747137

`A276064(A099152(n))+A001936(2*n)`
-/

namespace A192715.P8533847459278747137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276064 (A099152 n).toNat + A001936 (2 * n)

end

end A192715.P8533847459278747137

/-!
# A192716: Divisors of 10^9.

The programs for A192716, there is no canonical definition to state claims against.
-/

/-! ## A192716.P15681876105024267822

`∩[A003592(n+1), A067942(n+1)]`
-/

namespace A192716.P15681876105024267822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067942 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192716.P15681876105024267822

/-! ## A192716.P15835699208943995446

`∩[A067942(n+1), A067943(n+1)]`
-/

namespace A192716.P15835699208943995446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067943 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192716.P15835699208943995446

/-! ## A192716.P13721093735096349625

`∩[A067942(n+1), A108513(n+1)]`
-/

namespace A192716.P13721093735096349625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192716.P13721093735096349625

/-! ## A192716.P8241325298785930196

`A003592(lt[A346632(2*n+1), comp[2*(n+1)]])`
-/

namespace A192716.P8241325298785930196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346632 (2 * n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003592 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A192716.P8241325298785930196

/-!
# A192717: Positive integers of the form (p^e)(k^2) for p prime congruent to 3 (mod 8), e congruent to 1 (mod 4), and k an odd integer coprime to p.

The programs for A192717, there is no canonical definition to state claims against.
-/

/-! ## A192717.P13440122001139331288

`eq[A023919(A169783(2*n)), A169783(n)]`
-/

namespace A192717.P13440122001139331288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (A169783 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169783 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A192717.P13440122001139331288

/-! ## A192717.P6909760423405958221

`eq[A213384(2*n+1)², A023919(A213384(2*n))]`
-/

namespace A192717.P6909760423405958221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213384 (2 * n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (A213384 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A192717.P6909760423405958221

/-! ## A192717.P11741499465959064890

`eq[A010221(n), A040218(A320193(n))]`
-/

namespace A192717.P11741499465959064890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010221 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040218 (A320193 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A192717.P11741499465959064890

/-! ## A192717.P3960947954247004237

`eq[A040218(n)+1, A040218(A320193(n))]`
-/

namespace A192717.P3960947954247004237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040218 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040218 (A320193 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A192717.P3960947954247004237

/-! ## A192717.P8539137464607010435

`eq[A010221(n), A040218(A320149(n))]`
-/

namespace A192717.P8539137464607010435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010221 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040218 (A320149 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A192717.P8539137464607010435

/-! ## A192717.P7508457650852817296

`eq[A040218(n)+1, A040218(A320149(n))]`
-/

namespace A192717.P7508457650852817296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040218 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040218 (A320149 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A192717.P7508457650852817296

/-! ## A192717.P11381061425816563545

`8*A210449(n+1)+3`
-/

namespace A192717.P11381061425816563545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A210449 (n + 1) + 3

end

end A192717.P11381061425816563545

/-! ## A192717.P4411943011729812512

`A017101(A210449(n+1))`
-/

namespace A192717.P4411943011729812512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017101 (A210449 (n + 1)).toNat

end

end A192717.P4411943011729812512

/-!
# A192718: Elements of A192628 which are congruent to 7 (mod 8) (equivalently, 7 (mod 16)).

The programs for A192718, there is no canonical definition to state claims against.
-/

/-! ## A192718.P12346320141143999804

`A004771(2*A210450(n+1))`
-/

namespace A192718.P12346320141143999804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 (2 * A210450 (n + 1)).toNat

end

end A192718.P12346320141143999804

/-! ## A192718.P5816221540723006905

`A017137(2*A210450(n+1))+1`
-/

namespace A192718.P5816221540723006905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017137 (2 * A210450 (n + 1)).toNat + 1

end

end A192718.P5816221540723006905

/-! ## A192718.P418739846400664851

`A017101(2*A210450(n+1))+4`
-/

namespace A192718.P418739846400664851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017101 (2 * A210450 (n + 1)).toNat + 4

end

end A192718.P418739846400664851

/-! ## A192718.P15562250834097651409

`A004769(2*A210450(n+1))-4`
-/

namespace A192718.P15562250834097651409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004769 (2 * A210450 (n + 1)).toNat - 4

end

end A192718.P15562250834097651409

/-! ## A192718.P16723616713304060673

`A005843(8*A210450(n+1))+7`
-/

namespace A192718.P16723616713304060673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (8 * A210450 (n + 1)).toNat + 7

end

end A192718.P16723616713304060673

/-!
# A192719: Chain of Collatz sequences.

The programs for A192719, there is no canonical definition to state claims against.
-/

/-! ## A192719.P11446198851728830992

`A235795(∑[A319430(A007283(n))])`
-/

namespace A192719.P11446198851728830992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319430 (A007283 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235795 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A192719.P11446198851728830992

/-! ## A192719.P2101141162945514193

`A070165(A077168(n)+∑[A270034(n+1)])`
-/

namespace A192719.P2101141162945514193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270034 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070165 (A077168 n + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A192719.P2101141162945514193

/-! ## A192719.P17541315522607547401

`A070165(n+1)+A058343(A168620(n))`
-/

namespace A192719.P17541315522607547401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070165 (n + 1) + A058343 (A168620 n).toNat

end

end A192719.P17541315522607547401

/-! ## A192719.P17550573774394853816

`A070165(n+1)+A025456(A212053(n))`
-/

namespace A192719.P17550573774394853816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070165 (n + 1) + A025456 (A212053 n).toNat

end

end A192719.P17550573774394853816

/-!
# A192720: High-water marks of A062357: record values of prime(n)-n*(prime(n+1)-prime(n)).

The programs for A192720, there is no canonical definition to state claims against.
-/

/-! ## A192720.P6327050098953411492

`record[-A062357(n+1)]`
-/

namespace A192720.P6327050098953411492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A062357 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192720.P6327050098953411492

/-! ## A192720.P7904193109113933843

`record[xor(-2, A062357(n+5))]`
-/

namespace A192720.P7904193109113933843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-2) (A062357 (n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192720.P7904193109113933843

/-! ## A192720.P3870118517586637234

`record[(2*n-1)^A144411(n+1)]`
-/

namespace A192720.P3870118517586637234
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 1 : ℚ) ^ (A144411 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192720.P3870118517586637234

/-! ## A192720.P10287240632623470972

`A097454(A123079(n+2))`
-/

namespace A192720.P10287240632623470972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097454 (A123079 (n + 2)).toNat

end

end A192720.P10287240632623470972

/-! ## A192720.P16246152749973586785

`eq[3, A373403(n+2)]`
-/

namespace A192720.P16246152749973586785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373403 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A192720.P16246152749973586785

/-!
# A192721: The number of pairs of permutations in the product group S_n X S_n with k common descents, n >= 1 and 0 <= k <= n-1.

The programs for A192721, there is no canonical definition to state claims against.
-/

/-! ## A192721.P14126107415314047492

`A287315(A099375(n)+1+n)`
-/

namespace A192721.P14126107415314047492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287315 (A099375 n + 1 + (n : ℤ)).toNat

end

end A192721.P14126107415314047492

/-!
# A192722: T(n,k) = Sum of multinomial(n; n_1,n_2,...,n_k)^2, where the sum extends over all compositions (n_1,n_2,...,n_k) of n into exactly k nonnegative parts.

The programs for A192722, there is no canonical definition to state claims against.
-/

/-! ## A192722.P3350086814371417592

`(col(n)+1)!*A061691(n+1)`
-/

namespace A192722.P3350086814371417592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triCol n + 1) : ℤ) * A061691 (n + 1)

end

end A192722.P3350086814371417592

/-! ## A192722.P15450565376264189698

`A061691(n+1)*A166350(n+1)`
-/

namespace A192722.P15450565376264189698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061691 (n + 1) * A166350 (n + 1)

end

end A192722.P15450565376264189698

/-! ## A192722.P8419267833087822976

`A002260(1+n)!*A061691(n+1)`
-/

namespace A192722.P8419267833087822976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002260 (1 + n)).toNat : ℤ) * A061691 (n + 1)

end

end A192722.P8419267833087822976

/-! ## A192722.P13725929140778789743

`A061691(1+n)*A066667(A112367(n))`
-/

namespace A192722.P13725929140778789743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061691 (1 + n) * A066667 (A112367 n).toNat

end

end A192722.P13725929140778789743

/-! ## A192722.P3696709518536787588

`A061691(n+1)*A233543(A080036(n))`
-/

namespace A192722.P3696709518536787588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061691 (n + 1) * A233543 (A080036 n).toNat

end

end A192722.P3696709518536787588

/-! ## A192722.P8749791974812311766

`A061691(n+1)*A233543(A014132(n+1))`
-/

namespace A192722.P8749791974812311766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061691 (n + 1) * A233543 (A014132 (n + 1)).toNat

end

end A192722.P8749791974812311766

/-! ## A192722.P10261435474302370100

`A000142(abs(A140756(n+1)))*A061691(n+1)`
-/

namespace A192722.P10261435474302370100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 |A140756 (n + 1)|.toNat * A061691 (n + 1)

end

end A192722.P10261435474302370100

/-!
# A192724: Number of nXnXn triangular 0..1 arrays with each element equal to at least one neighbor, containing at least one 1 and with new values 0..1 introduced in row major order.

The programs for A192724, there is no canonical definition to state claims against.
-/

/-! ## A192724.P5259055462517671334

`A192600(A028310(n)+1)-1`
-/

namespace A192724.P5259055462517671334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192600 (A028310 n + 1).toNat - 1

end

end A192724.P5259055462517671334

/-! ## A192724.P1856080550958582711

`A192600(n+1)-char[A050446(n)]`
-/

namespace A192724.P1856080550958582711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050446 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192600 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A192724.P1856080550958582711

/-! ## A192724.P11740533247848826193

`A192600(n+1)-char[A126759(n)]`
-/

namespace A192724.P11740533247848826193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126759 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192600 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A192724.P11740533247848826193

/-! ## A192724.P17445838209158781362

`A192600(n+1)-char[A131916(n)]`
-/

namespace A192724.P17445838209158781362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131916 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192600 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A192724.P17445838209158781362

/-! ## A192724.P3014945495019712150

`A192600(n+1)-char[A135278(n)]`
-/

namespace A192724.P3014945495019712150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135278 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192600 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A192724.P3014945495019712150

/-!
# A192725: Number of nXnXn triangular 0..2 arrays with each element equal to at least one neighbor, containing at least one 2 and with new values 0..2 introduced in row major order.

The programs for A192725, there is no canonical definition to state claims against.
-/

/-! ## A192725.P12114409151273661583

`A192601(n+1)-A192600(n+1)`
-/

namespace A192725.P12114409151273661583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192601 (n + 1) - A192600 (n + 1)

end

end A192725.P12114409151273661583

/-! ## A192725.P11919957649235049777

`A192601(n+1)-(A192724(n+1)+(2*n+3)%(n+1))`
-/

namespace A192725.P11919957649235049777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192601 (n + 1) - (A192724 (n + 1) + (((2 * n + 3) % (n + 1) : ℕ) : ℤ))

end

end A192725.P11919957649235049777

/-! ## A192725.P11288182688354095638

`A192601(n+1)-(A192724(n+1)+A030308(n²))`
-/

namespace A192725.P11288182688354095638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192601 (n + 1) - (A192724 (n + 1) + A030308 (n ^ 2))

end

end A192725.P11288182688354095638

/-! ## A192725.P13782455111859850194

`A192601(n+1)-(A192724(n+1)+char[A050446(n)])`
-/

namespace A192725.P13782455111859850194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050446 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192601 (n + 1) - (A192724 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ))

end

end A192725.P13782455111859850194

/-! ## A192725.P11909886370459091736

`A192601(n+1)-(A192724(n+1)+char[A131916(n)])`
-/

namespace A192725.P11909886370459091736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131916 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192601 (n + 1) - (A192724 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ))

end

end A192725.P11909886370459091736

/-!
# A192726: Number of nXnXn triangular 0..3 arrays with each element equal to at least one neighbor, containing at least one 3 and with new values 0..3 introduced in row major order.

The programs for A192726, there is no canonical definition to state claims against.
-/

/-! ## A192726.P16842409693172407207

`A192602(n+1)-A192601(n+1)`
-/

namespace A192726.P16842409693172407207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192602 (n + 1) - A192601 (n + 1)

end

end A192726.P16842409693172407207

/-! ## A192726.P986090601931042424

`A192602(n+1)-(A192725(n+1)+A192600(n+1))`
-/

namespace A192726.P986090601931042424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192602 (n + 1) - (A192725 (n + 1) + A192600 (n + 1))

end

end A192726.P986090601931042424

/-! ## A192726.P16744750179936934953

`A192602(n+1)-(A192725(n+1)+A192724(n+1)+(2*n+3)%(n+1))`
-/

namespace A192726.P16744750179936934953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192602 (n + 1) - (A192725 (n + 1) + (A192724 (n + 1) + (((2 * n + 3) % (n + 1) : ℕ) : ℤ)))

end

end A192726.P16744750179936934953

/-! ## A192726.P10898301554512526016

`A192602(n+1)-(A192725(n+1)+A192724(n+1)+A030308(n²))`
-/

namespace A192726.P10898301554512526016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192602 (n + 1) - (A192725 (n + 1) + (A192724 (n + 1) + A030308 (n ^ 2)))

end

end A192726.P10898301554512526016

/-!
# A192727: a(n) = Fibonacci(n-2) + 2*a(n-2) - (n mod 2).

The programs for A192727, the canonical program `A192727.P7756666034998923082` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192727 has offset 0).

The definition of A192727 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n-2)+2*a(n-2)-n%2` (program `A192727.P7756666034998923082`, by `A192727.P7756666034998923082.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A192727.P7756666034998923082

`A000045(n-2)+2*a(n-2)-n%2` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192727

/-- `A000045(n-2)+2*a(n-2)-n%2` -/
def P7756666034998923082.Spec : Prop :=
  ∀ n, P7756666034998923082.a n = A192727 n

theorem P7756666034998923082.correct : P7756666034998923082.Spec := by
  intro n
  simp only [A192727]

end A192727

/-! ## A192727.P9848706558009423676

`A000045(n+1)+A000035(n)-A016116(n+1)`
-/

namespace A192727.P9848706558009423676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + A000035 n - A016116 (n + 1)

end

end A192727.P9848706558009423676

namespace A192727

/-- `A000045(n+1)+A000035(n)-A016116(n+1)` -/
def P9848706558009423676.Spec : Prop :=
  ∀ n, P9848706558009423676.a n = A192727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9848706558009423676.correct : P9848706558009423676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192727] [A192727.P9848706558009423676.a, A192727.P7756666034998923082.a] [A000035, A000035.P2023072528413494694.a, A000045, A000045.P11838749114346432762.a, A016116, A016116.P661627231399665482.a]

end A192727

/-! ## A192727.P2194108845427344762

`ogf(x^4/(1-x-4x^2+3x^3+5x^4-2x^5-2x^6))`
-/

namespace A192727.P2194108845427344762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1] [1, -1, -4, 3, 5, -2, -2] n

end

end A192727.P2194108845427344762

namespace A192727

/-- `ogf(x^4/(1-x-4x^2+3x^3+5x^4-2x^5-2x^6))` -/
def P2194108845427344762.Spec : Prop :=
  ∀ n, P2194108845427344762.a n = A192727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2194108845427344762.correct : P2194108845427344762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192727] [A192727.P2194108845427344762.a, A192727.P7756666034998923082.a] [A000045, A000045.P11838749114346432762.a]

end A192727

/-! ## A192727.P15061564575166350543

`A028892(n+1)+n%2`
-/

namespace A192727.P15061564575166350543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + ((n % 2 : ℕ) : ℤ)

end

end A192727.P15061564575166350543

namespace A192727

/-- `A028892(n+1)+n%2` -/
def P15061564575166350543.Spec : Prop :=
  ∀ n, P15061564575166350543.a n = A192727 n

end A192727

/-! ## A192727.P11639003524412081366

`A127968(n)-A060546(n)`
-/

namespace A192727.P11639003524412081366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127968 n - A060546 n

end

end A192727.P11639003524412081366

namespace A192727

/-- `A127968(n)-A060546(n)` -/
def P11639003524412081366.Spec : Prop :=
  ∀ n, P11639003524412081366.a n = A192727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11639003524412081366.correct : P11639003524412081366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192727] [A192727.P11639003524412081366.a, A192727.P7756666034998923082.a] [A000045, A000045.P11838749114346432762.a, A060546, A060546.P1654444225821562750.a, A127968, A127968.P16396371746639466905.a, A016116, A016116.P661627231399665482.a]

end A192727

/-! ## A192727.P9587015797721685695

`A127968(n)-∏[A000034(n)]`
-/

namespace A192727.P9587015797721685695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127968 n - ∏ j ∈ Finset.range (n + 1), f1 j

end

end A192727.P9587015797721685695

namespace A192727

/-- `A127968(n)-∏[A000034(n)]` -/
def P9587015797721685695.Spec : Prop :=
  ∀ n, P9587015797721685695.a n = A192727 n

end A192727

/-! ## A192727.P457128781178597689

`A028892(n+1)+A000035(n)`
-/

namespace A192727.P457128781178597689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + A000035 n

end

end A192727.P457128781178597689

namespace A192727

/-- `A028892(n+1)+A000035(n)` -/
def P457128781178597689.Spec : Prop :=
  ∀ n, P457128781178597689.a n = A192727 n

end A192727

/-! ## A192727.P4934714963995292807

`A028892(n+1)+Δ[A004526(n)]`
-/

namespace A192727.P4934714963995292807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + (f1 (n + 1) - f1 n)

end

end A192727.P4934714963995292807

namespace A192727

/-- `A028892(n+1)+Δ[A004526(n)]` -/
def P4934714963995292807.Spec : Prop :=
  ∀ n, P4934714963995292807.a n = A192727 n

end A192727

/-! ## A192727.P2802900418665470193

`A028892(n+1)+Δ[A008619(n)]`
-/

namespace A192727.P2802900418665470193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + (f1 (n + 1) - f1 n)

end

end A192727.P2802900418665470193

namespace A192727

/-- `A028892(n+1)+Δ[A008619(n)]` -/
def P2802900418665470193.Spec : Prop :=
  ∀ n, P2802900418665470193.a n = A192727 n

end A192727

/-! ## A192727.P2150493618799804140

`A028892(n+1)+char[A005408(n)]`
-/

namespace A192727.P2150493618799804140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A192727.P2150493618799804140

namespace A192727

/-- `A028892(n+1)+char[A005408(n)]` -/
def P2150493618799804140.Spec : Prop :=
  ∀ n, P2150493618799804140.a n = A192727 n

end A192727

/-! ## A192727.P2862994144774830090

`A059841(n+1)+A028892(n+1)`
-/

namespace A192727.P2862994144774830090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (n + 1) + A028892 (n + 1)

end

end A192727.P2862994144774830090

namespace A192727

/-- `A059841(n+1)+A028892(n+1)` -/
def P2862994144774830090.Spec : Prop :=
  ∀ n, P2862994144774830090.a n = A192727 n

end A192727

/-! ## A192727.P1600262641808727401

`A028892(n+1)+char[A000265(n+1)]`
-/

namespace A192727.P1600262641808727401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A192727.P1600262641808727401

namespace A192727

/-- `A028892(n+1)+char[A000265(n+1)]` -/
def P1600262641808727401.Spec : Prop :=
  ∀ n, P1600262641808727401.a n = A192727 n

end A192727

/-! ## A192727.P18261829106951019395

`A038189(2*n+1)+A028892(n+1)`
-/

namespace A192727.P18261829106951019395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038189 (2 * n + 1) + A028892 (n + 1)

end

end A192727.P18261829106951019395

namespace A192727

/-- `A038189(2*n+1)+A028892(n+1)` -/
def P18261829106951019395.Spec : Prop :=
  ∀ n, P18261829106951019395.a n = A192727 n

end A192727

/-! ## A192727.P4672298561041042700

`A004526(n+1)+A028892(n+1)-A004526(n)`
-/

namespace A192727.P4672298561041042700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (n + 1) + (A028892 (n + 1) - A004526 n)

end

end A192727.P4672298561041042700

namespace A192727

/-- `A004526(n+1)+A028892(n+1)-A004526(n)` -/
def P4672298561041042700.Spec : Prop :=
  ∀ n, P4672298561041042700.a n = A192727 n

end A192727

/-! ## A192727.P9641784959304144325

`A005673(n)-a(n-1)` with `a(0)=0`
-/

namespace A192727.P9641784959304144325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A005673 n - a (n - 1)

end

end A192727.P9641784959304144325

namespace A192727

/-- `A005673(n)-a(n-1)` -/
def P9641784959304144325.Spec : Prop :=
  ∀ n, P9641784959304144325.a n = A192727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9641784959304144325.correct : P9641784959304144325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192727] [A192727.P9641784959304144325.a, A192727.P7756666034998923082.a] [A000045, A000045.P11838749114346432762.a, A005673, A005673.P16604126683258611025.a]

end A192727

/-! ## A192727.P14091744221607683240

`A079284(n)-A052952(n)`
-/

namespace A192727.P14091744221607683240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079284 n - A052952 n

end

end A192727.P14091744221607683240

namespace A192727

/-- `A079284(n)-A052952(n)` -/
def P14091744221607683240.Spec : Prop :=
  ∀ n, P14091744221607683240.a n = A192727 n

end A192727

/-! ## A192727.P11385421041988577382

`A295723(n)-A062114(n)`
-/

namespace A192727.P11385421041988577382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n - A062114 n

end

end A192727.P11385421041988577382

namespace A192727

/-- `A295723(n)-A062114(n)` -/
def P11385421041988577382.Spec : Prop :=
  ∀ n, P11385421041988577382.a n = A192727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11385421041988577382.correct : P11385421041988577382.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192727] [A192727.P11385421041988577382.a, A192727.P7756666034998923082.a] [A000045, A000045.P11838749114346432762.a, A062114, A062114.P6297935527570528798.a, A295723, A295723.P13283734477630448909.a]

end A192727

/-! ## A192727.P99605833768532812

`A079284(n)-∑[A008346(n)]`
-/

namespace A192727.P99605833768532812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008346 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079284 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192727.P99605833768532812

namespace A192727

/-- `A079284(n)-∑[A008346(n)]` -/
def P99605833768532812.Spec : Prop :=
  ∀ n, P99605833768532812.a n = A192727 n

end A192727

/-! ## A192727.P1931097056297499915

`A098108(n²)+A028892(n+1)`
-/

namespace A192727.P1931097056297499915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098108 (n ^ 2) + A028892 (n + 1)

end

end A192727.P1931097056297499915

namespace A192727

/-- `A098108(n²)+A028892(n+1)` -/
def P1931097056297499915.Spec : Prop :=
  ∀ n, P1931097056297499915.a n = A192727 n

end A192727

/-!
# A192728: G.f. satisfies: A(x) = 1/(1 - x*A(x)/(1 - x^2*A(x)/(1 - x^3*A(x)/(1 - x^4*A(x)/(1 - ...))))), a recursive continued fraction.

The programs for A192728, there is no canonical definition to state claims against.
-/

/-! ## A192728.P12151999421898362931

`A110656(3*A001892(n+2))`
-/

namespace A192728.P12151999421898362931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (3 * A001892 (n + 2)).toNat

end

end A192728.P12151999421898362931

/-! ## A192728.P41076056058809056

`A119370(n)+A083895(A326521(n))`
-/

namespace A192728.P41076056058809056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119370 n + A083895 (A326521 n).toNat

end

end A192728.P41076056058809056

/-! ## A192728.P4201796162611649104

`A394498(n)-A060953(A275780(n))`
-/

namespace A192728.P4201796162611649104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394498 n - A060953 (A275780 n).toNat

end

end A192728.P4201796162611649104

/-! ## A192728.P7054580555462213117

`A394498(n)-A351907(A004114(n))`
-/

namespace A192728.P7054580555462213117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394498 n - A351907 (A004114 n).toNat

end

end A192728.P7054580555462213117

/-!
# A192729: G.f. satisfies: A(x) = 1/(1 - x*A(x)^2/(1 - x^2*A(x)^2/(1 - x^3*A(x)^2/(1 - x^4*A(x)^2/(1 - ...))))), a recursive continued fraction.

The programs for A192729, there is no canonical definition to state claims against.
-/

/-! ## A192729.P17127818155622925637

`∑[A172266(A258799(n))]+1`
-/

namespace A192729.P17127818155622925637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172266 (A258799 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192729.P17127818155622925637

/-! ## A192729.P11634762828248967996

`A008620(or(A042948(n), A050151(n)))`
-/

namespace A192729.P11634762828248967996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (Int.lor (A042948 n) (A050151 n)).toNat

end

end A192729.P11634762828248967996

/-! ## A192729.P12793470930484783464

`xor(A067169(A022916(n)), A193112(n))`
-/

namespace A192729.P12793470930484783464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A067169 ((A022916 n).toNat + 11)) (A193112 n)

end

end A192729.P12793470930484783464

/-!
# A192730: G.f. satisfies: A(x) = 1/(1 - x*A(x)^3/(1 - x^2*A(x)^3/(1 - x^3*A(x)^3/(1 - x^4*A(x)^3/(1 - ...))))), a recursive continued fraction.

The programs for A192730, there is no canonical definition to state claims against.
-/

/-! ## A192730.P17923124375712787531

`A156077(2*A193113(n))`
-/

namespace A192730.P17923124375712787531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (2 * A193113 n).toNat

end

end A192730.P17923124375712787531

/-! ## A192730.P1522695478079356327

`A070548(Δ[Δ[A223905(n)]])`
-/

namespace A192730.P1522695478079356327
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223905 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070548 (f1 (n + 1) - f1 n).toNat

end

end A192730.P1522695478079356327

/-!
# A192731: Euler transform is 1 / (q j(q)) where j is j-function (A000521).

The programs for A192731, there is no canonical definition to state claims against.
-/

/-! ## A192731.P6204993791894865245

`3*(A110163(n+1)-8)`
-/

namespace A192731.P6204993791894865245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A110163 (n + 1) - 8)

end

end A192731.P6204993791894865245

/-!
# A192732: A weight 1/2 meromorphic modular form associated with the j-function.

The programs for A192732, there is no canonical definition to state claims against.
-/

/-! ## A192732.P8790488118670343833

`3-A382735(A020736(n))`
-/

namespace A192732.P8790488118670343833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A382735 (A020736 n).toNat

end

end A192732.P8790488118670343833

/-!
# A192735: Left edge of the triangle in A033291.

The programs for A192735, the canonical program `A192735.P6168939849603178546` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192735 has offset 1).

The definition of A192735 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192735.P6168939849603178546

`ogf((1+3x^2+4x^3+4x^4+4x^5+2x^6)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192735

/-- `ogf((1+3x^2+4x^3+4x^4+4x^5+2x^6)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` -/
def P6168939849603178546.Spec : Prop :=
  ∀ n, P6168939849603178546.a n = A192735 (n + 1)

theorem P6168939849603178546.correct : P6168939849603178546.Spec := by
  intro n
  simp only [A192735, Nat.add_sub_cancel]

end A192735

/-! ## A192735.P9328972675941879078

`(1+n)*(floor(n²/3)+1)`
-/

namespace A192735.P9328972675941879078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (⌊(n ^ 2 : ℚ) / 3⌋ + 1)

end

end A192735.P9328972675941879078

namespace A192735

/-- `(1+n)*(floor(n²/3)+1)` -/
def P9328972675941879078.Spec : Prop :=
  ∀ n, P9328972675941879078.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P10785502778572069493

`(n+1)*∑[a(n-3)+2]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A192735.P10785502778572069493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 2] fun n f1 =>
  f1 (n - 3) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192735.P10785502778572069493

namespace A192735

/-- `(n+1)*∑[a(n-3)+2]` -/
def P10785502778572069493.Spec : Prop :=
  ∀ n, (P10785502778572069493.a n : ℤ) = A192735 (n + 1)

end A192735

/-! ## A192735.P4464416155053656212

`A192736(n+1)-∑[2*n]`
-/

namespace A192735.P4464416155053656212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192736 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192735.P4464416155053656212

namespace A192735

/-- `A192736(n+1)-∑[2*n]` -/
def P4464416155053656212.Spec : Prop :=
  ∀ n, P4464416155053656212.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P3576505709358046636

`(1+n)*A000212(n)+n+1`
-/

namespace A192735.P3576505709358046636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A000212 n + (n + 1 : ℤ)

end

end A192735.P3576505709358046636

namespace A192735

/-- `(1+n)*A000212(n)+n+1` -/
def P3576505709358046636.Spec : Prop :=
  ∀ n, P3576505709358046636.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P14684989955456791806

`floor(((n+1)*A053799(n)+1)/2)`
-/

namespace A192735.P14684989955456791806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1 : ℤ) * A053799 n + 1 : ℚ) / 2⌋

end

end A192735.P14684989955456791806

namespace A192735

/-- `floor(((n+1)*A053799(n)+1)/2)` -/
def P14684989955456791806.Spec : Prop :=
  ∀ n, P14684989955456791806.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P3647060882471438653

`(n+1)*∑[A004523(n)]+n+1`
-/

namespace A192735.P3647060882471438653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) + (n + 1 : ℤ)

end

end A192735.P3647060882471438653

namespace A192735

/-- `(n+1)*∑[A004523(n)]+n+1` -/
def P3647060882471438653.Spec : Prop :=
  ∀ n, P3647060882471438653.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P6825394004154921411

`A007980(n)+n*A000212(n)`
-/

namespace A192735.P6825394004154921411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007980 n + (n : ℤ) * A000212 n

end

end A192735.P6825394004154921411

namespace A192735

/-- `A007980(n)+n*A000212(n)` -/
def P6825394004154921411.Spec : Prop :=
  ∀ n, P6825394004154921411.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P10390046596191679065

`(n+1)*(A056829(n)+A056827(n))+1+n`
-/

namespace A192735.P10390046596191679065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A056829 n + A056827 n) + 1 + (n : ℤ)

end

end A192735.P10390046596191679065

namespace A192735

/-- `(n+1)*(A056829(n)+A056827(n))+1+n` -/
def P10390046596191679065.Spec : Prop :=
  ∀ n, P10390046596191679065.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P1775456701784326984

`A001399(2*n)+n*A000212(n)`
-/

namespace A192735.P1775456701784326984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (2 * n) + (n : ℤ) * A000212 n

end

end A192735.P1775456701784326984

namespace A192735

/-- `A001399(2*n)+n*A000212(n)` -/
def P1775456701784326984.Spec : Prop :=
  ∀ n, P1775456701784326984.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P10682242093003593250

`(n+1)*A069905(2*n)+n+1`
-/

namespace A192735.P10682242093003593250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A069905 (2 * n) + (n + 1 : ℤ)

end

end A192735.P10682242093003593250

namespace A192735

/-- `(n+1)*A069905(2*n)+n+1` -/
def P10682242093003593250.Spec : Prop :=
  ∀ n, P10682242093003593250.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P15783153131854961995

`A001399(2*n)+n*A069905(2*n)`
-/

namespace A192735.P15783153131854961995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (2 * n) + (n : ℤ) * A069905 (2 * n)

end

end A192735.P15783153131854961995

namespace A192735

/-- `A001399(2*n)+n*A069905(2*n)` -/
def P15783153131854961995.Spec : Prop :=
  ∀ n, P15783153131854961995.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P17177263004133320460

`A008796(2*n)+n*A069905(2*n)`
-/

namespace A192735.P17177263004133320460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008796 (2 * n) + (n : ℤ) * A069905 (2 * n)

end

end A192735.P17177263004133320460

namespace A192735

/-- `A008796(2*n)+n*A069905(2*n)` -/
def P17177263004133320460.Spec : Prop :=
  ∀ n, P17177263004133320460.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P14556811135806862671

`(n+1)*fp[sqrt(3*n)]`
-/

namespace A192735.P14556811135806862671
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 * n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A192735.P14556811135806862671

namespace A192735

/-- `(n+1)*fp[sqrt(3*n)]` -/
def P14556811135806862671.Spec : Prop :=
  ∀ n, (P14556811135806862671.a n : ℤ) = A192735 (n + 1)

end A192735

/-! ## A192735.P5856532710609234258

`A033291(∑[n]+1)`
-/

namespace A192735.P5856532710609234258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033291 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A192735.P5856532710609234258

namespace A192735

/-- `A033291(∑[n]+1)` -/
def P5856532710609234258.Spec : Prop :=
  ∀ n, P5856532710609234258.a n = A192735 (n + 1)

end A192735

/-! ## A192735.P12677834988490536979

`record[A033291(n+1)/A033282(n+3)]`
-/

namespace A192735.P12677834988490536979
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033291 (n + 1) : ℚ) / (A033282 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192735.P12677834988490536979

namespace A192735

/-- `record[A033291(n+1)/A033282(n+3)]` -/
def P12677834988490536979.Spec : Prop :=
  ∀ n, P12677834988490536979.a n = (A192735 (n + 1) : ℚ)

end A192735

/-! ## A192735.P7455979958022570198

`abs(xor(n, -1)*A008620(A000290(n)))`
-/

namespace A192735.P7455979958022570198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-1) * A008620 (A000290 n).toNat|

end

end A192735.P7455979958022570198

namespace A192735

/-- `abs(xor(n, -1)*A008620(A000290(n)))` -/
def P7455979958022570198.Spec : Prop :=
  ∀ n, P7455979958022570198.a n = A192735 (n + 1)

end A192735

/-!
# A192736: Right edge of the triangle in A033291.

The programs for A192736, the canonical program `A192736.P13884176662075970761` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192736 has offset 1).

The definition of A192736 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192736.P13884176662075970761

`ogf((1+2x+5x^2+6x^3+2x^4+2x^5)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192736

/-- `ogf((1+2x+5x^2+6x^3+2x^4+2x^5)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` -/
def P13884176662075970761.Spec : Prop :=
  ∀ n, P13884176662075970761.a n = A192736 (n + 1)

theorem P13884176662075970761.correct : P13884176662075970761.Spec := by
  intro n
  simp only [A192736, Nat.add_sub_cancel]

end A192736

/-! ## A192736.P3939185808499211140

`(n+1)*∑[ceil(Δ[n²]/3)]`
-/

namespace A192736.P3939185808499211140
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192736.P3939185808499211140

namespace A192736

/-- `(n+1)*∑[ceil(Δ[n²]/3)]` -/
def P3939185808499211140.Spec : Prop :=
  ∀ n, P3939185808499211140.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P2097184712789670541

`(n+1)*∑[a(n-3)+2]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A192736.P2097184712789670541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  f1 (n - 3) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192736.P2097184712789670541

namespace A192736

/-- `(n+1)*∑[a(n-3)+2]` -/
def P2097184712789670541.Spec : Prop :=
  ∀ n, (P2097184712789670541.a n : ℤ) = A192736 (n + 1)

end A192736

/-! ## A192736.P6796063545877343196

`record[ceil(xor(1, n)/2)*round((n+3)²/12)]`
-/

namespace A192736.P6796063545877343196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 n : ℚ) / 2⌉ * SequenceMachineLib.roundAway (((n + 3) ^ 2 : ℚ) / 12)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192736.P6796063545877343196

namespace A192736

/-- `record[ceil(xor(1, n)/2)*round((n+3)²/12)]` -/
def P6796063545877343196.Spec : Prop :=
  ∀ n, P6796063545877343196.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P6401322809628020706

`(n+1)*floor(a(n-1)/(n+1)+n+1)` with `a(0)=1`
-/

namespace A192736.P6401322809628020706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * ⌊(a (n - 1) : ℚ) / (n + 1 : ℚ) + (n + 1 : ℚ)⌋

end

end A192736.P6401322809628020706

namespace A192736

/-- `(n+1)*floor(a(n-1)/(n+1)+n+1)` -/
def P6401322809628020706.Spec : Prop :=
  ∀ n, P6401322809628020706.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P7964749750504756432

`record[floor(((n+3)²/3+1)/4)*round(xor(1, n)/2)]`
-/

namespace A192736.P7964749750504756432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((n + 3) ^ 2 : ℚ) / 3 + 1) / 4⌋ * SequenceMachineLib.roundAway ((Nat.xor 1 n : ℚ) / 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192736.P7964749750504756432

namespace A192736

/-- `record[floor(((n+3)²/3+1)/4)*round(xor(1, n)/2)]` -/
def P7964749750504756432.Spec : Prop :=
  ∀ n, P7964749750504756432.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P7400355168651410312

`A192735(n+1)+∑[2*n]`
-/

namespace A192736.P7400355168651410312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192735 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192736.P7400355168651410312

namespace A192736

/-- `A192735(n+1)+∑[2*n]` -/
def P7400355168651410312.Spec : Prop :=
  ∀ n, P7400355168651410312.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P3660253723599795903

`(n+1)²+(n+1)*A000212(n)`
-/

namespace A192736.P3660253723599795903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) + (n + 1 : ℤ) * A000212 n

end

end A192736.P3660253723599795903

namespace A192736

/-- `(n+1)²+(n+1)*A000212(n)` -/
def P3660253723599795903.Spec : Prop :=
  ∀ n, P3660253723599795903.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P6039893779667720847

`A005843(n+1)*A007980(n)/2`
-/

namespace A192736.P6039893779667720847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005843 (n + 1) * A007980 n : ℚ) / 2

end

end A192736.P6039893779667720847

namespace A192736

/-- `A005843(n+1)*A007980(n)/2` -/
def P6039893779667720847.Spec : Prop :=
  ∀ n, P6039893779667720847.a n = (A192736 (n + 1) : ℚ)

end A192736

/-! ## A192736.P2148384802659952092

`record[round(xor(1, n)/2)*A001399(n)]`
-/

namespace A192736.P2148384802659952092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 n : ℚ) / 2) * A001399 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192736.P2148384802659952092

namespace A192736

/-- `record[round(xor(1, n)/2)*A001399(n)]` -/
def P2148384802659952092.Spec : Prop :=
  ∀ n, P2148384802659952092.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P879174943177710415

`A001399(2*n)/tan(acot(n+1))`
-/

namespace A192736.P879174943177710415
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A001399 (2 * n) : ℝ) / Real.tan (SequenceMachineLib.acot (n + 1 : ℝ))

end

end A192736.P879174943177710415

namespace A192736

/-- `A001399(2*n)/tan(acot(n+1))` -/
def P879174943177710415.Spec : Prop :=
  ∀ n, P879174943177710415.a n = (A192736 (n + 1) : ℝ)

end A192736

/-! ## A192736.P13730448692560844949

`record[∑[char[2*n]]*A008796(n)]`
-/

namespace A192736.P13730448692560844949
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A008796 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192736.P13730448692560844949

namespace A192736

/-- `record[∑[char[2*n]]*A008796(n)]` -/
def P13730448692560844949.Spec : Prop :=
  ∀ n, P13730448692560844949.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P8495442155572969067

`record[A008796(n)*A242112(n)]`
-/

namespace A192736.P8495442155572969067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008796 n * A242112 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192736.P8495442155572969067

namespace A192736

/-- `record[A008796(n)*A242112(n)]` -/
def P8495442155572969067.Spec : Prop :=
  ∀ n, P8495442155572969067.a n = A192736 (n + 1)

end A192736

/-! ## A192736.P17375126670001861127

`A033291(∑[n+1])`
-/

namespace A192736.P17375126670001861127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033291 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192736.P17375126670001861127

namespace A192736

/-- `A033291(∑[n+1])` -/
def P17375126670001861127.Spec : Prop :=
  ∀ n, P17375126670001861127.a n = A192736 (n + 1)

end A192736

/-!
# A192737: G.f. satisfies: A(x) = 1/(1 - x*A(x)/(1 - x*A(x)^2/(1 - x*A(x)^3/(1 - x*A(x)^4/(1 - ...))))), a recursive continued fraction.

The programs for A192737, there is no canonical definition to state claims against.
-/

/-! ## A192737.P7554122329958428682

`A131717(A000260(n))`
-/

namespace A192737.P7554122329958428682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131717 (A000260 n).toNat

end

end A192737.P7554122329958428682

/-! ## A192737.P17945144005685680654

`A128054(A000260(n)+1)`
-/

namespace A192737.P17945144005685680654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128054 (A000260 n + 1).toNat

end

end A192737.P17945144005685680654

/-!
# A192738: G.f. satisfies: A(x) = 1/(1 - x*A(x)/(1 - x^2*A(x)/(1 - x^4*A(x)/(1 - x^8*A(x)/(1 - ...))))), a recursive continued fraction.

The programs for A192738, there is no canonical definition to state claims against.
-/

/-! ## A192738.P7043778082037743741

`A119370(n)+A025466(A027072(n))`
-/

namespace A192738.P7043778082037743741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119370 n + A025466 (A027072 n).toNat

end

end A192738.P7043778082037743741

/-! ## A192738.P3212918860441805088

`A119370(n)+A055641(A001181(n))`
-/

namespace A192738.P3212918860441805088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119370 n + A055641 (A001181 n).toNat

end

end A192738.P3212918860441805088

/-! ## A192738.P15337476734700654209

`A119370(n)+A025466(A033453(n))`
-/

namespace A192738.P15337476734700654209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119370 n + A025466 (A033453 n).toNat

end

end A192738.P15337476734700654209

/-! ## A192738.P16391312990869378468

`A119370(n)+A073490(A003266(n))`
-/

namespace A192738.P16391312990869378468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119370 n + A073490 (A003266 n).toNat

end

end A192738.P16391312990869378468

/-!
# A192739: G.f. satisfies: A(x) = 1/(1 - x*A(x)/(1 - x*A(x)^2/(1 - x*A(x)^4/(1 - x*A(x)^8/(1 - ...))))), a recursive continued fraction.

The programs for A192739, there is no canonical definition to state claims against.
-/

/-! ## A192739.P12146720531652222088

`A088368(n)-A244158(A184983(2*n))`
-/

namespace A192739.P12146720531652222088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088368 n - A244158 (A184983 (2 * n)).toNat

end

end A192739.P12146720531652222088

/-! ## A192739.P6370732083266587699

`A110656(3*A086618(n))`
-/

namespace A192739.P6370732083266587699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (3 * A086618 n).toNat

end

end A192739.P6370732083266587699

/-!
# A192740: Spanish version of A060403 - Each term is the previous term plus the number of letters in the previous number, as conventionally spelled out in Spanish.

The programs for A192740, there is no canonical definition to state claims against.
-/

/-! ## A192740.P11050783613949735330

`A011762(a(n-1))+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A192740.P11050783613949735330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A011762 (a (n - 1)).toNat + a (n - 1)

end

end A192740.P11050783613949735330

/-! ## A192740.P8080539507692743877

`record[A003136(n+2)/A172339(2*n)]`
-/

namespace A192740.P8080539507692743877
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003136 (n + 2) : ℚ) / (A172339 (2 * n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192740.P8080539507692743877

/-! ## A192740.P1651845632524957622

`A003004(A126430(n+1)-A228275(n))`
-/

namespace A192740.P1651845632524957622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003004 (A126430 (n + 1) - A228275 n).toNat

end

end A192740.P1651845632524957622

/-!
# A192742: Number of matchings in the n-antiprism graph.

The programs for A192742, the canonical program `A192742.P5229652665177091620` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192742 has offset 1).

The definition of A192742 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192742.P7455815385341394693

`ogf((3+6x-3x^2-4x^3)/(1-3x-3x^2+x^3+x^4))`
-/

namespace A192742.P7455815385341394693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 6, -3, -4] [1, -3, -3, 1, 1] n

end

end A192742.P7455815385341394693

namespace A192742

/-- `ogf((3+6x-3x^2-4x^3)/(1-3x-3x^2+x^3+x^4))` -/
def P7455815385341394693.Spec : Prop :=
  ∀ n, P7455815385341394693.a n = A192742 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7455815385341394693.correct : P7455815385341394693.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192742, Nat.add_sub_cancel, A192742.P7455815385341394693.a, A192742.P5229652665177091620.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192742

/-! ## A192742.P5229652665177091620

`3*a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` with `a(0)=3, a(1)=15, a(2)=51, a(3)=191`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192742

/-- `3*a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` -/
def P5229652665177091620.Spec : Prop :=
  ∀ n, P5229652665177091620.a n = A192742 (n + 1)

theorem P5229652665177091620.correct : P5229652665177091620.Spec := by
  intro n
  simp only [A192742, Nat.add_sub_cancel]

end A192742

/-! ## A192742.P15244674515947690354

`A073817(2*(n+1))`
-/

namespace A192742.P15244674515947690354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073817 (2 * (n + 1))

end

end A192742.P15244674515947690354

namespace A192742

/-- `A073817(2*(n+1))` -/
def P15244674515947690354.Spec : Prop :=
  ∀ n, P15244674515947690354.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P4604315735054135213

`A001648(2*(1+n))`
-/

namespace A192742.P4604315735054135213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001648 (2 * (1 + n))

end

end A192742.P4604315735054135213

namespace A192742

/-- `A001648(2*(1+n))` -/
def P4604315735054135213.Spec : Prop :=
  ∀ n, P4604315735054135213.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P16905223805444979448

`record[(-1)^n*A073817(n)-round(cos(4)^n)]`
-/

namespace A192742.P16905223805444979448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A073817 n - SequenceMachineLib.roundAway (Real.cos (4 : ℝ) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192742.P16905223805444979448

namespace A192742

/-- `record[(-1)^n*A073817(n)-round(cos(4)^n)]` -/
def P16905223805444979448.Spec : Prop :=
  ∀ n, P16905223805444979448.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P174838760322035194

`record[A001648(A014681(n+1))]`
-/

namespace A192742.P174838760322035194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001648 (A014681 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192742.P174838760322035194

namespace A192742

/-- `record[A001648(A014681(n+1))]` -/
def P174838760322035194.Spec : Prop :=
  ∀ n, P174838760322035194.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P14225334526525624277

`record[A073817(A004442(n)+1)]`
-/

namespace A192742.P14225334526525624277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073817 (A004442 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192742.P14225334526525624277

namespace A192742

/-- `record[A073817(A004442(n)+1)]` -/
def P14225334526525624277.Spec : Prop :=
  ∀ n, P14225334526525624277.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P15859621084763302223

`record[A073817(A120241(n+2))]`
-/

namespace A192742.P15859621084763302223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073817 (A120241 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192742.P15859621084763302223

namespace A192742

/-- `record[A073817(A120241(n+2))]` -/
def P15859621084763302223.Spec : Prop :=
  ∀ n, P15859621084763302223.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P9507942079759006832

`record[A073817(2*A263274(n))]`
-/

namespace A192742.P9507942079759006832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073817 (2 * A263274 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192742.P9507942079759006832

namespace A192742

/-- `record[A073817(2*A263274(n))]` -/
def P9507942079759006832.Spec : Prop :=
  ∀ n, P9507942079759006832.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P340177074388747903

`record[A001648(A000265(n+1)+1)]`
-/

namespace A192742.P340177074388747903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001648 (A000265 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192742.P340177074388747903

namespace A192742

/-- `record[A001648(A000265(n+1)+1)]` -/
def P340177074388747903.Spec : Prop :=
  ∀ n, P340177074388747903.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P8199476782095602028

`record[A073817(A000265(n+1)+1)]`
-/

namespace A192742.P8199476782095602028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073817 (A000265 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192742.P8199476782095602028

namespace A192742

/-- `record[A073817(A000265(n+1)+1)]` -/
def P8199476782095602028.Spec : Prop :=
  ∀ n, P8199476782095602028.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P11323739964820015791

`ratio[A073817(2*n)]*A073817(2*n)`
-/

namespace A192742.P11323739964820015791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073817 (2 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A073817 (2 * n) : ℚ)

end

end A192742.P11323739964820015791

namespace A192742

/-- `ratio[A073817(2*n)]*A073817(2*n)` -/
def P11323739964820015791.Spec : Prop :=
  ∀ n, P11323739964820015791.a n = (A192742 (n + 1) : ℚ)

end A192742

/-! ## A192742.P6672104287765266450

`A075112(2*(n+1))+A075112(2*n)`
-/

namespace A192742.P6672104287765266450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075112 (2 * (n + 1)) + A075112 (2 * n)

end

end A192742.P6672104287765266450

namespace A192742

/-- `A075112(2*(n+1))+A075112(2*n)` -/
def P6672104287765266450.Spec : Prop :=
  ∀ n, P6672104287765266450.a n = A192742 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6672104287765266450.correct : P6672104287765266450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192742] [A192742.P6672104287765266450.a, A192742.P5229652665177091620.a] [A075112, A075112.P13910243437261898754.a]

end A192742

/-! ## A192742.P2393771237869982605

`A135492(2*(n+1))-A000288(2*n+1)`
-/

namespace A192742.P2393771237869982605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135492 (2 * (n + 1)) - A000288 (2 * n + 1)

end

end A192742.P2393771237869982605

namespace A192742

/-- `A135492(2*(n+1))-A000288(2*n+1)` -/
def P2393771237869982605.Spec : Prop :=
  ∀ n, P2393771237869982605.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P18278000235943396193

`record[A074081(n+2)]`
-/

namespace A192742.P18278000235943396193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074081 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192742.P18278000235943396193

namespace A192742

/-- `record[A074081(n+2)]` -/
def P18278000235943396193.Spec : Prop :=
  ∀ n, P18278000235943396193.a n = A192742 (n + 1)

end A192742

/-! ## A192742.P913020957891622116

`A074081(2*(n+1))`
-/

namespace A192742.P913020957891622116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074081 (2 * (n + 1))

end

end A192742.P913020957891622116

namespace A192742

/-- `A074081(2*(n+1))` -/
def P913020957891622116.Spec : Prop :=
  ∀ n, P913020957891622116.a n = A192742 (n + 1)

end A192742

/-!
# A192744: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192744, there is no canonical definition to state claims against.
-/

/-! ## A192744.P12651894879976550453

`Δ[(n-1)!+a(n-1)+a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A192744.P12651894879976550453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  Nat.factorial ((n : ℤ) - 1).toNat + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A192744.P12651894879976550453

/-! ## A192744.P17522739592820056203

`Δ[A192745(n)]`
-/

namespace A192744.P17522739592820056203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192745 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192744.P17522739592820056203

/-! ## A192744.P8510226889404384478

`A192745(n+1)-A192745(n)`
-/

namespace A192744.P8510226889404384478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192745 (n + 1) - A192745 n

end

end A192744.P8510226889404384478

/-! ## A192744.P14165220264835215023

`record[A192745(A127648(n))]-A192745(n)`
-/

namespace A192744.P14165220264835215023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192745 (A127648 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A192745 n

end

end A192744.P14165220264835215023

/-!
# A192745: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192745, the canonical program `A192745.P5169505481661588729` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192745 has offset 0).

The definition of A192745 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192745.P5169505481661588729

`∑{#}[n, #!*A000045(n-#)]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192745

/-- `∑{#}[n, #!*A000045(n-#)]` -/
def P5169505481661588729.Spec : Prop :=
  ∀ n, P5169505481661588729.a n = A192745 n

theorem P5169505481661588729.correct : P5169505481661588729.Spec := by
  intro n
  simp only [A192745]

end A192745

/-! ## A192745.P5856170420313896508

`(n-1)!+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192745.P5856170420313896508
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Nat.factorial ((n : ℤ) - 1).toNat + (a (n - 1) + a (n - 2))

end

end A192745.P5856170420313896508

namespace A192745

/-- `(n-1)!+a(n-1)+a(n-2)` -/
def P5856170420313896508.Spec : Prop :=
  ∀ n, (P5856170420313896508.a n : ℤ) = A192745 n

end A192745

/-! ## A192745.P13152315601634381109

`A192744(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A192745.P13152315601634381109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A192744 (n - 1) + a (n - 1)

end

end A192745.P13152315601634381109

namespace A192745

/-- `A192744(n-1)+a(n-1)` -/
def P13152315601634381109.Spec : Prop :=
  ∀ n, P13152315601634381109.a n = A192745 n

end A192745

/-! ## A192745.P54960826566900411

`∑[A192744(n)]-A192744(n)`
-/

namespace A192745.P54960826566900411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192744 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A192744 n

end

end A192745.P54960826566900411

namespace A192745

/-- `∑[A192744(n)]-A192744(n)` -/
def P54960826566900411.Spec : Prop :=
  ∀ n, P54960826566900411.a n = A192745 n

end A192745

/-! ## A192745.P11847246642952750765

`A000045(n+1)+A392898(n)-A192744(n)`
-/

namespace A192745.P11847246642952750765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A392898 n - A192744 n)

end

end A192745.P11847246642952750765

namespace A192745

/-- `A000045(n+1)+A392898(n)-A192744(n)` -/
def P11847246642952750765.Spec : Prop :=
  ∀ n, P11847246642952750765.a n = A192745 n

end A192745

/-!
# A192746: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192746, the canonical program `A192746.P8587307315356507195` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192746 has offset 0).

The definition of A192746 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192746.P12089844438882458313

`ogf((1+3x-x^2)/(1-2x+x^3))`
-/

namespace A192746.P12089844438882458313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -1] [1, -2, 0, 1] n

end

end A192746.P12089844438882458313

namespace A192746

/-- `ogf((1+3x-x^2)/(1-2x+x^3))` -/
def P12089844438882458313.Spec : Prop :=
  ∀ n, P12089844438882458313.a n = A192746 n

/-- Found by the tactic `generating_function`. -/
theorem P12089844438882458313.correct : P12089844438882458313.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192746, Nat.add_sub_cancel, A192746.P12089844438882458313.a, A192746.P8587307315356507195.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192746

/-! ## A192746.P8587307315356507195

`a(n-1)+a(n-2)+3` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192746

/-- `a(n-1)+a(n-2)+3` -/
def P8587307315356507195.Spec : Prop :=
  ∀ n, (P8587307315356507195.a n : ℤ) = A192746 n

theorem P8587307315356507195.correct : P8587307315356507195.Spec := by
  intro n
  simp only [A192746]

end A192746

/-! ## A192746.P2068694504508281571

`4*A000045(n+2)-3`
-/

namespace A192746.P2068694504508281571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 (n + 2) - 3

end

end A192746.P2068694504508281571

namespace A192746

/-- `4*A000045(n+2)-3` -/
def P2068694504508281571.Spec : Prop :=
  ∀ n, P2068694504508281571.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2068694504508281571.correct : P2068694504508281571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P2068694504508281571.a, A192746.P8587307315356507195.a] [A000045, A000045.P11838749114346432762.a]

end A192746

/-! ## A192746.P2054581581347289460

`3+a(n-1)+a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A192746.P2054581581347289460
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  3 + a (n - 1) + a (n - 2)

end

end A192746.P2054581581347289460

namespace A192746

/-- `3+a(n-1)+a(n-2)` -/
def P2054581581347289460.Spec : Prop :=
  ∀ n, (P2054581581347289460.a n : ℤ) = A192746 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2054581581347289460.correct : P2054581581347289460.Spec := by
  intro n
  simp only [A192746, Nat.add_sub_cancel, A192746.P2054581581347289460.a, A192746.P8587307315356507195.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A192746

/-! ## A192746.P12659880313204890331

`a(n-1)-xor(-3, a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A192746.P12659880313204890331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 1) - Int.xor (-3) (a (n - 2))

end

end A192746.P12659880313204890331

namespace A192746

/-- `a(n-1)-xor(-3, a(n-2))` -/
def P12659880313204890331.Spec : Prop :=
  ∀ n, P12659880313204890331.a n = A192746 n

end A192746

/-! ## A192746.P5574519447657886862

`∑[a(n-1)-round(-a(n-2))]` with `a(0)=1, a(1)=4, a(2)=4`

`round` is left out, it is the identity on integers.
-/

namespace A192746.P5574519447657886862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 4] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192746.P5574519447657886862

namespace A192746

/-- `∑[a(n-1)-round(-a(n-2))]` -/
def P5574519447657886862.Spec : Prop :=
  ∀ n, P5574519447657886862.a n = A192746 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5574519447657886862.correct : P5574519447657886862.Spec := by
  sequence_tactic Tactics.keepers_merged [A192746] [A192746.P5574519447657886862.f1, A192746.P5574519447657886862.a, A192746.P8587307315356507195.a] []

end A192746

/-! ## A192746.P14308854008084524389

`4-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A192746.P14308854008084524389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  4 - (1 - a (n - 1) - a (n - 2))

end

end A192746.P14308854008084524389

namespace A192746

/-- `4-floor(1-a(n-1)-a(n-2))` -/
def P14308854008084524389.Spec : Prop :=
  ∀ n, P14308854008084524389.a n = A192746 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14308854008084524389.correct : P14308854008084524389.Spec := by
  sequence_tactic Tactics.keepers_merged [A192746] [A192746.P14308854008084524389.a, A192746.P8587307315356507195.a] []

end A192746

/-! ## A192746.P16904089015877367060

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=1, a(1)=5`
-/

namespace A192746.P16904089015877367060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192746.P16904089015877367060

namespace A192746

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P16904089015877367060.Spec : Prop :=
  ∀ n, P16904089015877367060.a n = A192746 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16904089015877367060.correct : P16904089015877367060.Spec := by
  sequence_tactic Tactics.offset_window_closers [A192746] [A192746.P16904089015877367060.f1, A192746.P16904089015877367060.a, A192746.P8587307315356507195.a] []

end A192746

/-! ## A192746.P1790117263022847813

`A022406(n)-2`
-/

namespace A192746.P1790117263022847813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022406 n - 2

end

end A192746.P1790117263022847813

namespace A192746

/-- `A022406(n)-2` -/
def P1790117263022847813.Spec : Prop :=
  ∀ n, P1790117263022847813.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1790117263022847813.correct : P1790117263022847813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P1790117263022847813.a, A192746.P8587307315356507195.a] [A022406, A022406.P2105456868625626518.a]

end A192746

/-! ## A192746.P17823416934531023603

`∑[A022087(n)]+1`
-/

namespace A192746.P17823416934531023603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192746.P17823416934531023603

namespace A192746

/-- `∑[A022087(n)]+1` -/
def P17823416934531023603.Spec : Prop :=
  ∀ n, P17823416934531023603.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17823416934531023603.correct : P17823416934531023603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P17823416934531023603.f1, A192746.P17823416934531023603.a, A192746.P8587307315356507195.a] [A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A192746

/-! ## A192746.P18346308705919535624

`A022403(n+1)-2`
-/

namespace A192746.P18346308705919535624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022403 (n + 1) - 2

end

end A192746.P18346308705919535624

namespace A192746

/-- `A022403(n+1)-2` -/
def P18346308705919535624.Spec : Prop :=
  ∀ n, P18346308705919535624.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18346308705919535624.correct : P18346308705919535624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P18346308705919535624.a, A192746.P8587307315356507195.a] [A022403, A022403.P9976567656786197575.a]

end A192746

/-! ## A192746.P6578851689705104247

`A355288(n+1)-2`
-/

namespace A192746.P6578851689705104247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355288 (n + 1) - 2

end

end A192746.P6578851689705104247

namespace A192746

/-- `A355288(n+1)-2` -/
def P6578851689705104247.Spec : Prop :=
  ∀ n, P6578851689705104247.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6578851689705104247.correct : P6578851689705104247.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P6578851689705104247.a, A192746.P8587307315356507195.a] [A355288, A355288.P3029370886923641980.a]

end A192746

/-! ## A192746.P8160900330508944212

`A022087(n+2)-3`
-/

namespace A192746.P8160900330508944212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 (n + 2) - 3

end

end A192746.P8160900330508944212

namespace A192746

/-- `A022087(n+2)-3` -/
def P8160900330508944212.Spec : Prop :=
  ∀ n, P8160900330508944212.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8160900330508944212.correct : P8160900330508944212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P8160900330508944212.a, A192746.P8587307315356507195.a] [A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A192746

/-! ## A192746.P18110984124107797748

`∑[A022091(n)/2]+1`
-/

namespace A192746.P18110984124107797748
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022091 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192746.P18110984124107797748

namespace A192746

/-- `∑[A022091(n)/2]+1` -/
def P18110984124107797748.Spec : Prop :=
  ∀ n, P18110984124107797748.a n = (A192746 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18110984124107797748.correct : P18110984124107797748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P18110984124107797748.f1, A192746.P18110984124107797748.a, A192746.P8587307315356507195.a] [A022091, A022091.P8466803900234881799.a, A000045, A000045.P11838749114346432762.a]

end A192746

/-! ## A192746.P7841357866448293811

`∑[2*A055389(n)]-1`
-/

namespace A192746.P7841357866448293811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A192746.P7841357866448293811

namespace A192746

/-- `∑[2*A055389(n)]-1` -/
def P7841357866448293811.Spec : Prop :=
  ∀ n, P7841357866448293811.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7841357866448293811.correct : P7841357866448293811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P7841357866448293811.f1, A192746.P7841357866448293811.a, A192746.P8587307315356507195.a] [A055389, A055389.P6564026117531553464.a]

end A192746

/-! ## A192746.P11085000349184174753

`∑[4*A000045(n)]+1`
-/

namespace A192746.P11085000349184174753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192746.P11085000349184174753

namespace A192746

/-- `∑[4*A000045(n)]+1` -/
def P11085000349184174753.Spec : Prop :=
  ∀ n, P11085000349184174753.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11085000349184174753.correct : P11085000349184174753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P11085000349184174753.f1, A192746.P11085000349184174753.a, A192746.P8587307315356507195.a] [A000045, A000045.P11838749114346432762.a]

end A192746

/-! ## A192746.P3482029893941915127

`2*A001595(n+1)-1`
-/

namespace A192746.P3482029893941915127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001595 (n + 1) - 1

end

end A192746.P3482029893941915127

namespace A192746

/-- `2*A001595(n+1)-1` -/
def P3482029893941915127.Spec : Prop :=
  ∀ n, P3482029893941915127.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3482029893941915127.correct : P3482029893941915127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P3482029893941915127.a, A192746.P8587307315356507195.a] [A001595, A001595.P7415644279485961533.a]

end A192746

/-! ## A192746.P12250322745666876405

`A179999(2*n+3)-1`
-/

namespace A192746.P12250322745666876405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179999 (2 * n + 3) - 1

end

end A192746.P12250322745666876405

namespace A192746

/-- `A179999(2*n+3)-1` -/
def P12250322745666876405.Spec : Prop :=
  ∀ n, P12250322745666876405.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12250322745666876405.correct : P12250322745666876405.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P12250322745666876405.a, A192746.P8587307315356507195.a] [A179999, A179999.P7874360815428025044.a]

end A192746

/-! ## A192746.P897206925102243327

`A022318(n)+A001911(n)`
-/

namespace A192746.P897206925102243327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022318 n + A001911 n

end

end A192746.P897206925102243327

namespace A192746

/-- `A022318(n)+A001911(n)` -/
def P897206925102243327.Spec : Prop :=
  ∀ n, P897206925102243327.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P897206925102243327.correct : P897206925102243327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P897206925102243327.a, A192746.P8587307315356507195.a] [A001911, A001911.P2299546665043418976.a, A022318, A022318.P6062539651723230646.a, A000045, A000045.P11838749114346432762.a]

end A192746

/-! ## A192746.P3400577534658707230

`A022308(n)+A014739(n)`
-/

namespace A192746.P3400577534658707230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 n + A014739 n

end

end A192746.P3400577534658707230

namespace A192746

/-- `A022308(n)+A014739(n)` -/
def P3400577534658707230.Spec : Prop :=
  ∀ n, P3400577534658707230.a n = A192746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3400577534658707230.correct : P3400577534658707230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192746] [A192746.P3400577534658707230.a, A192746.P8587307315356507195.a] [A014739, A014739.P6366722670631811608.a, A022308, A022308.P3901341239502445022.a]

end A192746

/-!
# A192747: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192747, the canonical program `A192747.P1891428249514102715` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192747 has offset 1).

The definition of A192747 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 475 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192747.P15604700970625740786

`ogf((x+3x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192747.P15604700970625740786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, -1] [1, -3, 2, 1, -1] n

end

end A192747.P15604700970625740786

namespace A192747

/-- `ogf((x+3x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P15604700970625740786.Spec : Prop :=
  ∀ n, P15604700970625740786.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15604700970625740786.correct : P15604700970625740786.Spec := by
  sequence_tactic Tactics.keepers_merged [A192747] [A192747.P15604700970625740786.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] []

end A192747

/-! ## A192747.P1891428249514102715

`∑[a(n-1)+a(n-2)+3]` with `a(0)=0, a(1)=1, a(2)=5`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192747

/-- `∑[a(n-1)+a(n-2)+3]` -/
def P1891428249514102715.Spec : Prop :=
  ∀ n, (P1891428249514102715.a n : ℤ) = A192747 (n + 1)

theorem P1891428249514102715.correct : P1891428249514102715.Spec := by
  intro n
  simp only [A192747, Nat.add_sub_cancel]

end A192747

/-! ## A192747.P2900026526997269557

`n-∑[a(n-1)-(4-a(n-2))]` with `a(0)=0, a(1)=0`
-/

namespace A192747.P2900026526997269557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) - (4 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192747.P2900026526997269557

namespace A192747

/-- `n-∑[a(n-1)-(4-a(n-2))]` -/
def P2900026526997269557.Spec : Prop :=
  ∀ n, P2900026526997269557.a n = A192747 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2900026526997269557.correct : P2900026526997269557.Spec := by
  sequence_tactic Tactics.offset_window_closers [A192747] [A192747.P2900026526997269557.f1, A192747.P2900026526997269557.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] []

end A192747

/-! ## A192747.P17303505256207513563

`3*n-1+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192747.P17303505256207513563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (3 * n : ℤ) - 1 + (a (n - 1) + a (n - 2))

end

end A192747.P17303505256207513563

namespace A192747

/-- `3*n-1+a(n-1)+a(n-2)` -/
def P17303505256207513563.Spec : Prop :=
  ∀ n, P17303505256207513563.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17303505256207513563.correct : P17303505256207513563.Spec := by
  sequence_tactic Tactics.keepers_merged [A192747] [A192747.P17303505256207513563.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] []

end A192747

/-! ## A192747.P10923615062842947999

`3*n-(1-a(n-1)-a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A192747.P10923615062842947999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (3 * n : ℤ) - (1 - a (n - 1) - a (n - 2))

end

end A192747.P10923615062842947999

namespace A192747

/-- `3*n-(1-a(n-1)-a(n-2))` -/
def P10923615062842947999.Spec : Prop :=
  ∀ n, P10923615062842947999.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10923615062842947999.correct : P10923615062842947999.Spec := by
  sequence_tactic Tactics.keepers_merged [A192747] [A192747.P10923615062842947999.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] []

end A192747

/-! ## A192747.P9199906756203468793

`A192952(n+1)-1`
-/

namespace A192747.P9199906756203468793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192952 (n + 1) - 1

end

end A192747.P9199906756203468793

namespace A192747

/-- `A192952(n+1)-1` -/
def P9199906756203468793.Spec : Prop :=
  ∀ n, P9199906756203468793.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9199906756203468793.correct : P9199906756203468793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P9199906756203468793.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A192952, A192952.P9322582250482871052.a]

end A192747

/-! ## A192747.P7725484900314177741

`2*A192760(n)-n`
-/

namespace A192747.P7725484900314177741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192760 n - (n : ℤ)

end

end A192747.P7725484900314177741

namespace A192747

/-- `2*A192760(n)-n` -/
def P7725484900314177741.Spec : Prop :=
  ∀ n, P7725484900314177741.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7725484900314177741.correct : P7725484900314177741.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P7725484900314177741.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A192760, A192760.P1234874715477310428.a, A000045, A000045.P11838749114346432762.a]

end A192747

/-! ## A192747.P2930018309857357794

`∑[A179999(2*n+1)-1]`
-/

namespace A192747.P2930018309857357794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179999 (2 * n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192747.P2930018309857357794

namespace A192747

/-- `∑[A179999(2*n+1)-1]` -/
def P2930018309857357794.Spec : Prop :=
  ∀ n, P2930018309857357794.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2930018309857357794.correct : P2930018309857357794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P2930018309857357794.f1, A192747.P2930018309857357794.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A179999, A179999.P7874360815428025044.a]

end A192747

/-! ## A192747.P5215788008897336594

`∑[2*A019274(n+1)]+n`
-/

namespace A192747.P5215788008897336594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019274 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A192747.P5215788008897336594

namespace A192747

/-- `∑[2*A019274(n+1)]+n` -/
def P5215788008897336594.Spec : Prop :=
  ∀ n, P5215788008897336594.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5215788008897336594.correct : P5215788008897336594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P5215788008897336594.f1, A192747.P5215788008897336594.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A019274, A019274.P14139806031149399444.a]

end A192747

/-! ## A192747.P17819022190622406437

`4*(A000045(n+3)-2)-3*n`
-/

namespace A192747.P17819022190622406437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A000045 (n + 3) - 2) - (3 * n : ℤ)

end

end A192747.P17819022190622406437

namespace A192747

/-- `4*(A000045(n+3)-2)-3*n` -/
def P17819022190622406437.Spec : Prop :=
  ∀ n, P17819022190622406437.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17819022190622406437.correct : P17819022190622406437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P17819022190622406437.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A000045, A000045.P11838749114346432762.a]

end A192747

/-! ## A192747.P9368155766836370229

`A210730(n)+A192953(n)`
-/

namespace A192747.P9368155766836370229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A192953 n

end

end A192747.P9368155766836370229

namespace A192747

/-- `A210730(n)+A192953(n)` -/
def P9368155766836370229.Spec : Prop :=
  ∀ n, P9368155766836370229.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9368155766836370229.correct : P9368155766836370229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P9368155766836370229.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A192953, A192953.P17417309066290700007.a, A210730, A210730.P6473718467525883520.a, A131300, A131300.P17416951020822195630.a]

end A192747

/-! ## A192747.P6761231906824132667

`A111314(n)+A192951(n)-1`
-/

namespace A192747.P6761231906824132667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111314 n + (A192951 n - 1)

end

end A192747.P6761231906824132667

namespace A192747

/-- `A111314(n)+A192951(n)-1` -/
def P6761231906824132667.Spec : Prop :=
  ∀ n, P6761231906824132667.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6761231906824132667.correct : P6761231906824132667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P6761231906824132667.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A111314, A111314.P12517068158908780936.a, A192951, A192951.P17679009694418664798.a, A000285, A000285.P4375140302630972773.a]

end A192747

/-! ## A192747.P15706178988108746461

`A001924(n)+A192761(n)-n`
-/

namespace A192747.P15706178988108746461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n + (A192761 n - (n : ℤ))

end

end A192747.P15706178988108746461

namespace A192747

/-- `A001924(n)+A192761(n)-n` -/
def P15706178988108746461.Spec : Prop :=
  ∀ n, P15706178988108746461.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15706178988108746461.correct : P15706178988108746461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P15706178988108746461.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A001924, A001924.P6748893244149044388.a, A192761, A192761.P3688288370924065045.a]

end A192747

/-! ## A192747.P2032370903477067846

`A104161(n)+A192762(n)-n`
-/

namespace A192747.P2032370903477067846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104161 n + (A192762 n - (n : ℤ))

end

end A192747.P2032370903477067846

namespace A192747

/-- `A104161(n)+A192762(n)-n` -/
def P2032370903477067846.Spec : Prop :=
  ∀ n, P2032370903477067846.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2032370903477067846.correct : P2032370903477067846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P2032370903477067846.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A104161, A104161.P5632195011433953415.a, A192762, A192762.P11696652505136177306.a]

end A192747

/-! ## A192747.P11213179670669644138

`∑[A001924(n)+n]-A000045(n)`
-/

namespace A192747.P11213179670669644138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000045 n

end

end A192747.P11213179670669644138

namespace A192747

/-- `∑[A001924(n)+n]-A000045(n)` -/
def P11213179670669644138.Spec : Prop :=
  ∀ n, P11213179670669644138.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11213179670669644138.correct : P11213179670669644138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P11213179670669644138.f1, A192747.P11213179670669644138.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A000045, A000045.P11838749114346432762.a, A001924, A001924.P6748893244149044388.a]

end A192747

/-! ## A192747.P1631263945452847315

`∑[n]+A014162(n)-A000045(n)`
-/

namespace A192747.P1631263945452847315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A014162 n - A000045 n)

end

end A192747.P1631263945452847315

namespace A192747

/-- `∑[n]+A014162(n)-A000045(n)` -/
def P1631263945452847315.Spec : Prop :=
  ∀ n, P1631263945452847315.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1631263945452847315.correct : P1631263945452847315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P1631263945452847315.f1, A192747.P1631263945452847315.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A000045, A000045.P11838749114346432762.a, A014162, A014162.P17508837438932702874.f1, A014162.P17508837438932702874.a]

end A192747

/-! ## A192747.P9989560984111138849

`A192748(n+1)+A019274(n+1)`
-/

namespace A192747.P9989560984111138849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192748 (n + 1) + A019274 (n + 1)

end

end A192747.P9989560984111138849

namespace A192747

/-- `A192748(n+1)+A019274(n+1)` -/
def P9989560984111138849.Spec : Prop :=
  ∀ n, P9989560984111138849.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9989560984111138849.correct : P9989560984111138849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P9989560984111138849.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A019274, A019274.P14139806031149399444.a, A192748, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a]

end A192747

/-! ## A192747.P17624930695322188478

`A020732(n+1)-A037141(n+1)`
-/

namespace A192747.P17624930695322188478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020732 (n + 1) - A037141 (n + 1)

end

end A192747.P17624930695322188478

namespace A192747

/-- `A020732(n+1)-A037141(n+1)` -/
def P17624930695322188478.Spec : Prop :=
  ∀ n, P17624930695322188478.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17624930695322188478.correct : P17624930695322188478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P17624930695322188478.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A020732, A020732.P12035922063334694078.a, A037141, A037141.P16849334896881435502.a]

end A192747

/-! ## A192747.P12807314104693727077

`∑[A000045(n+4)-3]-A000045(n)`
-/

namespace A192747.P12807314104693727077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000045 n

end

end A192747.P12807314104693727077

namespace A192747

/-- `∑[A000045(n+4)-3]-A000045(n)` -/
def P12807314104693727077.Spec : Prop :=
  ∀ n, P12807314104693727077.a n = A192747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12807314104693727077.correct : P12807314104693727077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192747] [A192747.P12807314104693727077.f1, A192747.P12807314104693727077.a, A192747.P1891428249514102715.f1, A192747.P1891428249514102715.a] [A000045, A000045.P11838749114346432762.a]

end A192747

/-! ## A192747.P13187485685422617276

`∑[∑[A000045(2-(n-2*n))]-1]-A000045(n)`
-/

namespace A192747.P13187485685422617276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 - ((n : ℤ) - (2 * n : ℤ))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000045 n

end

end A192747.P13187485685422617276

namespace A192747

/-- `∑[∑[A000045(2-(n-2*n))]-1]-A000045(n)` -/
def P13187485685422617276.Spec : Prop :=
  ∀ n, P13187485685422617276.a n = A192747 (n + 1)

end A192747

/-!
# A192748: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192748, the canonical program `A192748.P11805300464972404301` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192748 has offset 1).

The definition of A192748 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 475 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192748.P14402246174658898940

`ogf((x+x^2+x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192748.P14402246174658898940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1] [1, -3, 2, 1, -1] n

end

end A192748.P14402246174658898940

namespace A192748

/-- `ogf((x+x^2+x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P14402246174658898940.Spec : Prop :=
  ∀ n, P14402246174658898940.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14402246174658898940.correct : P14402246174658898940.Spec := by
  sequence_tactic Tactics.keepers_merged [A192748] [A192748.P14402246174658898940.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] []

end A192748

/-! ## A192748.P11805300464972404301

`∑[a(n-1)+a(n-2)+3]` with `a(0)=0, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192748

/-- `∑[a(n-1)+a(n-2)+3]` -/
def P11805300464972404301.Spec : Prop :=
  ∀ n, (P11805300464972404301.a n : ℤ) = A192748 (n + 1)

theorem P11805300464972404301.correct : P11805300464972404301.Spec := by
  intro n
  simp only [A192748, Nat.add_sub_cancel]

end A192748

/-! ## A192748.P6546802143414403431

`2*a(n-1)+3-a(n-3)` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A192748.P6546802143414403431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  2 * a (n - 1) + (3 - a (n - 3))

end

end A192748.P6546802143414403431

namespace A192748

/-- `2*a(n-1)+3-a(n-3)` -/
def P6546802143414403431.Spec : Prop :=
  ∀ n, P6546802143414403431.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6546802143414403431.correct : P6546802143414403431.Spec := by
  sequence_tactic Tactics.keepers_merged [A192748] [A192748.P6546802143414403431.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] []

end A192748

/-! ## A192748.P1091425550075678563

`2*a(n-1)-(a(n-3)-3)` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A192748.P1091425550075678563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  2 * a (n - 1) - (a (n - 3) - 3)

end

end A192748.P1091425550075678563

namespace A192748

/-- `2*a(n-1)-(a(n-3)-3)` -/
def P1091425550075678563.Spec : Prop :=
  ∀ n, P1091425550075678563.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1091425550075678563.correct : P1091425550075678563.Spec := by
  sequence_tactic Tactics.keepers_merged [A192748] [A192748.P1091425550075678563.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] []

end A192748

/-! ## A192748.P13987481122564554569

`1-∑[a(n-1)-(3-a(n-2))]` with `a(0)=1, a(1)=-1`
-/

namespace A192748.P13987481122564554569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n f1 =>
  f1 (n - 1) - (3 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192748.P13987481122564554569

namespace A192748

/-- `1-∑[a(n-1)-(3-a(n-2))]` -/
def P13987481122564554569.Spec : Prop :=
  ∀ n, P13987481122564554569.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13987481122564554569.correct : P13987481122564554569.Spec := by
  sequence_tactic Tactics.keepers_merged [A192748] [A192748.P13987481122564554569.f1, A192748.P13987481122564554569.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] []

end A192748

/-! ## A192748.P13358445402761784154

`a(n-1)+a(n-1)+3-a(n-3)` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A192748.P13358445402761784154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  a (n - 1) + (a (n - 1) + (3 - a (n - 3)))

end

end A192748.P13358445402761784154

namespace A192748

/-- `a(n-1)+a(n-1)+3-a(n-3)` -/
def P13358445402761784154.Spec : Prop :=
  ∀ n, P13358445402761784154.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13358445402761784154.correct : P13358445402761784154.Spec := by
  sequence_tactic Tactics.keepers_merged [A192748] [A192748.P13358445402761784154.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] []

end A192748

/-! ## A192748.P5778728756934226968

`3-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A192748.P5778728756934226968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  3 - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A192748.P5778728756934226968

namespace A192748

/-- `3-(a(n-3)-a(n-1)-a(n-1))` -/
def P5778728756934226968.Spec : Prop :=
  ∀ n, P5778728756934226968.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5778728756934226968.correct : P5778728756934226968.Spec := by
  sequence_tactic Tactics.keepers_merged [A192748] [A192748.P5778728756934226968.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] []

end A192748

/-! ## A192748.P15561026671779483351

`A116730(n+1)-1`
-/

namespace A192748.P15561026671779483351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116730 (n + 1) - 1

end

end A192748.P15561026671779483351

namespace A192748

/-- `A116730(n+1)-1` -/
def P15561026671779483351.Spec : Prop :=
  ∀ n, P15561026671779483351.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15561026671779483351.correct : P15561026671779483351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P15561026671779483351.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A116730, A116730.P13133423435698078167.a]

end A192748

/-! ## A192748.P3236383951183369695

`A192960(n)-(n+1)`
-/

namespace A192748.P3236383951183369695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192960 n - (n + 1 : ℤ)

end

end A192748.P3236383951183369695

namespace A192748

/-- `A192960(n)-(n+1)` -/
def P3236383951183369695.Spec : Prop :=
  ∀ n, P3236383951183369695.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3236383951183369695.correct : P3236383951183369695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P3236383951183369695.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A192960, A192960.P12818881350754432385.a]

end A192748

/-! ## A192748.P15710103469139295297

`2*A001924(n)-n`
-/

namespace A192748.P15710103469139295297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001924 n - (n : ℤ)

end

end A192748.P15710103469139295297

namespace A192748

/-- `2*A001924(n)-n` -/
def P15710103469139295297.Spec : Prop :=
  ∀ n, P15710103469139295297.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15710103469139295297.correct : P15710103469139295297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P15710103469139295297.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A001924, A001924.P6748893244149044388.a]

end A192748

/-! ## A192748.P14553885776032328840

`∑[A068922(n+1)-3]`
-/

namespace A192748.P14553885776032328840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068922 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192748.P14553885776032328840

namespace A192748

/-- `∑[A068922(n+1)-3]` -/
def P14553885776032328840.Spec : Prop :=
  ∀ n, P14553885776032328840.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14553885776032328840.correct : P14553885776032328840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P14553885776032328840.f1, A192748.P14553885776032328840.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A068922, A068922.P4974104702800734513.a]

end A192748

/-! ## A192748.P15001050704813132209

`∑[A019274(n+2)]-n`
-/

namespace A192748.P15001050704813132209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192748.P15001050704813132209

namespace A192748

/-- `∑[A019274(n+2)]-n` -/
def P15001050704813132209.Spec : Prop :=
  ∀ n, P15001050704813132209.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15001050704813132209.correct : P15001050704813132209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P15001050704813132209.f1, A192748.P15001050704813132209.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A019274, A019274.P14139806031149399444.a]

end A192748

/-! ## A192748.P13906620310683260506

`A192760(n+1)-Δ[n²]`
-/

namespace A192748.P13906620310683260506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192760 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A192748.P13906620310683260506

namespace A192748

/-- `A192760(n+1)-Δ[n²]` -/
def P13906620310683260506.Spec : Prop :=
  ∀ n, P13906620310683260506.a n = A192748 (n + 1)

end A192748

/-! ## A192748.P10385480627605651713

`∑[∑[A006355(n+1)]]-n`
-/

namespace A192748.P10385480627605651713
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192748.P10385480627605651713

namespace A192748

/-- `∑[∑[A006355(n+1)]]-n` -/
def P10385480627605651713.Spec : Prop :=
  ∀ n, P10385480627605651713.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10385480627605651713.correct : P10385480627605651713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P10385480627605651713.f2, A192748.P10385480627605651713.f1, A192748.P10385480627605651713.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A006355, A006355.P1385237304681338080.a]

end A192748

/-! ## A192748.P11757031071513967671

`∑[∑[A118658(n+1)]]-n`
-/

namespace A192748.P11757031071513967671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192748.P11757031071513967671

namespace A192748

/-- `∑[∑[A118658(n+1)]]-n` -/
def P11757031071513967671.Spec : Prop :=
  ∀ n, P11757031071513967671.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11757031071513967671.correct : P11757031071513967671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P11757031071513967671.f2, A192748.P11757031071513967671.f1, A192748.P11757031071513967671.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A118658, A118658.P8652943087803871292.a]

end A192748

/-! ## A192748.P12899340544280031732

`∑[∑[2*A000045(n)]]-n`
-/

namespace A192748.P12899340544280031732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192748.P12899340544280031732

namespace A192748

/-- `∑[∑[2*A000045(n)]]-n` -/
def P12899340544280031732.Spec : Prop :=
  ∀ n, P12899340544280031732.a n = A192748 (n + 1)

end A192748

/-! ## A192748.P8906353804195183335

`∑[A094707(2*n+1)]-n`
-/

namespace A192748.P8906353804195183335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094707 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192748.P8906353804195183335

namespace A192748

/-- `∑[A094707(2*n+1)]-n` -/
def P8906353804195183335.Spec : Prop :=
  ∀ n, P8906353804195183335.a n = A192748 (n + 1)

end A192748

/-! ## A192748.P9864897088104339185

`∑[A355019(2*n+1)]-n`
-/

namespace A192748.P9864897088104339185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355019 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192748.P9864897088104339185

namespace A192748

/-- `∑[A355019(2*n+1)]-n` -/
def P9864897088104339185.Spec : Prop :=
  ∀ n, P9864897088104339185.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9864897088104339185.correct : P9864897088104339185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P9864897088104339185.f1, A192748.P9864897088104339185.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A355019, A355019.P16478531607942263402.a]

end A192748

/-! ## A192748.P538130009638736519

`A154691(n+1)-3*(n+1)`
-/

namespace A192748.P538130009638736519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154691 (n + 1) - (3 * (n + 1) : ℤ)

end

end A192748.P538130009638736519

namespace A192748

/-- `A154691(n+1)-3*(n+1)` -/
def P538130009638736519.Spec : Prop :=
  ∀ n, P538130009638736519.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P538130009638736519.correct : P538130009638736519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P538130009638736519.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A154691, A154691.P6142259610213504236.a]

end A192748

/-! ## A192748.P8321853113049486333

`2*A000045(n+4)-3*(n+2)`
-/

namespace A192748.P8321853113049486333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 4) - (3 * (n + 2) : ℤ)

end

end A192748.P8321853113049486333

namespace A192748

/-- `2*A000045(n+4)-3*(n+2)` -/
def P8321853113049486333.Spec : Prop :=
  ∀ n, P8321853113049486333.a n = A192748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8321853113049486333.correct : P8321853113049486333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192748] [A192748.P8321853113049486333.a, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a] [A000045, A000045.P11838749114346432762.a]

end A192748

/-!
# A192749: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192749, the canonical program `A192749.P2142356004026081862` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192749 has offset 0).

The definition of A192749 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192749.P2142356004026081862

`∑[ogf((x+3x^2)/(1-2x+x^3))]`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192749

/-- `∑[ogf((x+3x^2)/(1-2x+x^3))]` -/
def P2142356004026081862.Spec : Prop :=
  ∀ n, P2142356004026081862.a n = A192749 n

theorem P2142356004026081862.correct : P2142356004026081862.Spec := by
  intro n
  simp only [A192749]

end A192749

/-! ## A192749.P8693037459103428118

`ogf((x+3x^2)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192749.P8693037459103428118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3] [1, -3, 2, 1, -1] n

end

end A192749.P8693037459103428118

namespace A192749

/-- `ogf((x+3x^2)/(1-3x+2x^2+x^3-x^4))` -/
def P8693037459103428118.Spec : Prop :=
  ∀ n, P8693037459103428118.a n = A192749 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8693037459103428118.correct : P8693037459103428118.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192749, Nat.add_sub_cancel, A192749.P8693037459103428118.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 3] [1, -3, 2, 1, -1] [1] [1, -3, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 3] [1, -2, 0, 1] [1] [1, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192749

/-! ## A192749.P6497203122711715944

`∑[4+a(n-1)+a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A192749.P6497203122711715944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  4 + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P6497203122711715944

namespace A192749

/-- `∑[4+a(n-1)+a(n-2)]` -/
def P6497203122711715944.Spec : Prop :=
  ∀ n, (P6497203122711715944.a n : ℤ) = A192749 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6497203122711715944.correct : P6497203122711715944.Spec := by
  sequence_tactic Tactics.keepers_merged [A192749] [A192749.P6497203122711715944.f1, A192749.P6497203122711715944.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] []

end A192749

/-! ## A192749.P12142368607947536030

`∑[2*a(n-1)-a(n-3)]` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A192749.P12142368607947536030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P12142368607947536030

namespace A192749

/-- `∑[2*a(n-1)-a(n-3)]` -/
def P12142368607947536030.Spec : Prop :=
  ∀ n, P12142368607947536030.a n = A192749 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12142368607947536030.correct : P12142368607947536030.Spec := by
  sequence_tactic Tactics.keepers_merged [A192749] [A192749.P12142368607947536030.f1, A192749.P12142368607947536030.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] []

end A192749

/-! ## A192749.P9784485617029410471

`4*n-3+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192749.P9784485617029410471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (4 * n : ℤ) - 3 + (a (n - 1) + a (n - 2))

end

end A192749.P9784485617029410471

namespace A192749

/-- `4*n-3+a(n-1)+a(n-2)` -/
def P9784485617029410471.Spec : Prop :=
  ∀ n, P9784485617029410471.a n = A192749 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9784485617029410471.correct : P9784485617029410471.Spec := by
  sequence_tactic Tactics.keepers_merged [A192749] [A192749.P9784485617029410471.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] []

end A192749

/-! ## A192749.P8852062086837610554

`4*n-(3-a(n-1)-a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A192749.P8852062086837610554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (4 * n : ℤ) - (3 - a (n - 1) - a (n - 2))

end

end A192749.P8852062086837610554

namespace A192749

/-- `4*n-(3-a(n-1)-a(n-2))` -/
def P8852062086837610554.Spec : Prop :=
  ∀ n, P8852062086837610554.a n = A192749 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8852062086837610554.correct : P8852062086837610554.Spec := by
  sequence_tactic Tactics.keepers_merged [A192749] [A192749.P8852062086837610554.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] []

end A192749

/-! ## A192749.P15600194813000946225

`∑[floor(a(n-1)-(a(n-3)-a(n-1)))]` with `a(0)=0, a(1)=1, a(2)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A192749.P15600194813000946225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5] fun n f1 =>
  f1 (n - 1) - (f1 (n - 3) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P15600194813000946225

namespace A192749

/-- `∑[floor(a(n-1)-(a(n-3)-a(n-1)))]` -/
def P15600194813000946225.Spec : Prop :=
  ∀ n, P15600194813000946225.a n = A192749 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15600194813000946225.correct : P15600194813000946225.Spec := by
  sequence_tactic Tactics.keepers_merged [A192749] [A192749.P15600194813000946225.f1, A192749.P15600194813000946225.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] []

end A192749

/-! ## A192749.P772961689953192171

`∑[A171516(n)-1]`
-/

namespace A192749.P772961689953192171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171516 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P772961689953192171

namespace A192749

/-- `∑[A171516(n)-1]` -/
def P772961689953192171.Spec : Prop :=
  ∀ n, P772961689953192171.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P772961689953192171.correct : P772961689953192171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P772961689953192171.f1, A192749.P772961689953192171.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A171516, A171516.P3433251004724366765.a]

end A192749

/-! ## A192749.P11991456150666772530

`∑[A022308(n+1)-3]`
-/

namespace A192749.P11991456150666772530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P11991456150666772530

namespace A192749

/-- `∑[A022308(n+1)-3]` -/
def P11991456150666772530.Spec : Prop :=
  ∀ n, P11991456150666772530.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11991456150666772530.correct : P11991456150666772530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P11991456150666772530.f1, A192749.P11991456150666772530.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A022308, A022308.P3901341239502445022.a]

end A192749

/-! ## A192749.P3195062012515721418

`∑[A000285(n+1)-4]`
-/

namespace A192749.P3195062012515721418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P3195062012515721418

namespace A192749

/-- `∑[A000285(n+1)-4]` -/
def P3195062012515721418.Spec : Prop :=
  ∀ n, P3195062012515721418.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3195062012515721418.correct : P3195062012515721418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P3195062012515721418.f1, A192749.P3195062012515721418.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A000285, A000285.P4375140302630972773.a]

end A192749

/-! ## A192749.P17016275757035142826

`∑[A104449(n+2)-4]`
-/

namespace A192749.P17016275757035142826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 (n + 2) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P17016275757035142826

namespace A192749

/-- `∑[A104449(n+2)-4]` -/
def P17016275757035142826.Spec : Prop :=
  ∀ n, P17016275757035142826.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17016275757035142826.correct : P17016275757035142826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P17016275757035142826.f1, A192749.P17016275757035142826.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A104449, A104449.P3916126840219185072.a]

end A192749

/-! ## A192749.P11423417222195744315

`∑[A030119(n)-1+n]`
-/

namespace A192749.P11423417222195744315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 n - 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P11423417222195744315

namespace A192749

/-- `∑[A030119(n)-1+n]` -/
def P11423417222195744315.Spec : Prop :=
  ∀ n, P11423417222195744315.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11423417222195744315.correct : P11423417222195744315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P11423417222195744315.f1, A192749.P11423417222195744315.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A030119, A030119.P11249973913337593535.a]

end A192749

/-! ## A192749.P334634074353440753

`A192951(n+1)-(n+1)`
-/

namespace A192749.P334634074353440753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 (n + 1) - (n + 1 : ℤ)

end

end A192749.P334634074353440753

namespace A192749

/-- `A192951(n+1)-(n+1)` -/
def P334634074353440753.Spec : Prop :=
  ∀ n, P334634074353440753.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P334634074353440753.correct : P334634074353440753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P334634074353440753.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A192951, A192951.P17679009694418664798.a, A000285, A000285.P4375140302630972773.a]

end A192749

/-! ## A192749.P4187840834339986890

`A192966(n+1)+∑[n-1]`
-/

namespace A192749.P4187840834339986890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192966 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192749.P4187840834339986890

namespace A192749

/-- `A192966(n+1)+∑[n-1]` -/
def P4187840834339986890.Spec : Prop :=
  ∀ n, P4187840834339986890.a n = A192749 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4187840834339986890.correct : P4187840834339986890.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192749] [A192749.P4187840834339986890.f1, A192749.P4187840834339986890.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A192966, A192966.P5720599041917744151.a]

end A192749

/-! ## A192749.P13557762012879330092

`A023552(n+1)-3*(n+1)`
-/

namespace A192749.P13557762012879330092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023552 (n + 1) - (3 * (n + 1) : ℤ)

end

end A192749.P13557762012879330092

namespace A192749

/-- `A023552(n+1)-3*(n+1)` -/
def P13557762012879330092.Spec : Prop :=
  ∀ n, P13557762012879330092.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13557762012879330092.correct : P13557762012879330092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P13557762012879330092.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A023552, A023552.P4902198737061693691.a]

end A192749

/-! ## A192749.P9250195324750586887

`A210730(n)+A192952(n)`
-/

namespace A192749.P9250195324750586887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A192952 n

end

end A192749.P9250195324750586887

namespace A192749

/-- `A210730(n)+A192952(n)` -/
def P9250195324750586887.Spec : Prop :=
  ∀ n, P9250195324750586887.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9250195324750586887.correct : P9250195324750586887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P9250195324750586887.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A192952, A192952.P9322582250482871052.a, A210730, A210730.P6473718467525883520.a]

end A192749

/-! ## A192749.P6157076131419114646

`A192971(n)-A001595(n)`
-/

namespace A192749.P6157076131419114646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192971 n - A001595 n

end

end A192749.P6157076131419114646

namespace A192749

/-- `A192971(n)-A001595(n)` -/
def P6157076131419114646.Spec : Prop :=
  ∀ n, P6157076131419114646.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6157076131419114646.correct : P6157076131419114646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P6157076131419114646.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A001595, A001595.P7415644279485961533.a, A192971, A192971.P18091524558000890712.a]

end A192749

/-! ## A192749.P6205758030395855044

`A192389(n)-A014283(n)`
-/

namespace A192749.P6205758030395855044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192389 n - A014283 n

end

end A192749.P6205758030395855044

namespace A192749

/-- `A192389(n)-A014283(n)` -/
def P6205758030395855044.Spec : Prop :=
  ∀ n, P6205758030395855044.a n = A192749 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6205758030395855044.correct : P6205758030395855044.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192749] [A192749.P6205758030395855044.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A014283, A014283.P650192608423277431.a, A192389, A192389.P359561817811140446.a, A000045, A000045.P11838749114346432762.a]

end A192749

/-! ## A192749.P17209927223626878440

`A192751(n)-A000071(n+1)`
-/

namespace A192749.P17209927223626878440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192751 n - A000071 (n + 1)

end

end A192749.P17209927223626878440

namespace A192749

/-- `A192751(n)-A000071(n+1)` -/
def P17209927223626878440.Spec : Prop :=
  ∀ n, P17209927223626878440.a n = A192749 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17209927223626878440.correct : P17209927223626878440.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192749] [A192749.P17209927223626878440.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A000071, A000071.P17543778731970887199.a, A192751, A192751.P18364548189008274517.a, A000045, A000045.P11838749114346432762.a]

end A192749

/-! ## A192749.P5841653825075749305

`A192753(n)-A019274(n+1)`
-/

namespace A192749.P5841653825075749305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192753 n - A019274 (n + 1)

end

end A192749.P5841653825075749305

namespace A192749

/-- `A192753(n)-A019274(n+1)` -/
def P5841653825075749305.Spec : Prop :=
  ∀ n, P5841653825075749305.a n = A192749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5841653825075749305.correct : P5841653825075749305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192749] [A192749.P5841653825075749305.a, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a] [A019274, A019274.P14139806031149399444.a, A192753, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a]

end A192749

/-!
# A192750: Define a pair of sequences c_n, d_n by c_0=0, d_0=1 and thereafter c_n = c_{n-1}+d_{n-1}, d_n = c_{n-1}+4*n+2; sequence here is d_n.

The programs for A192750, the canonical program `A192750.P9782303663270733749` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192750 has offset 0).

The definition of A192750 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192750.P5000539024685553124

`ogf((1+4x-x^2)/(1-2x+x^3))`
-/

namespace A192750.P5000539024685553124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -1] [1, -2, 0, 1] n

end

end A192750.P5000539024685553124

namespace A192750

/-- `ogf((1+4x-x^2)/(1-2x+x^3))` -/
def P5000539024685553124.Spec : Prop :=
  ∀ n, P5000539024685553124.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5000539024685553124.correct : P5000539024685553124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P5000539024685553124.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a]

end A192750

/-! ## A192750.P9782303663270733749

`5*A000045(n+2)-4`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192750

/-- `5*A000045(n+2)-4` -/
def P9782303663270733749.Spec : Prop :=
  ∀ n, P9782303663270733749.a n = A192750 n

theorem P9782303663270733749.correct : P9782303663270733749.Spec := by
  intro n
  simp only [A192750]

end A192750

/-! ## A192750.P1696283305810244302

`4+a(n-1)+a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A192750.P1696283305810244302
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  4 + (a (n - 1) + a (n - 2))

end

end A192750.P1696283305810244302

namespace A192750

/-- `4+a(n-1)+a(n-2)` -/
def P1696283305810244302.Spec : Prop :=
  ∀ n, (P1696283305810244302.a n : ℤ) = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1696283305810244302.correct : P1696283305810244302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P1696283305810244302.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a]

end A192750

/-! ## A192750.P4285055795962276689

`∑[a(n-1)-(1-a(n-2))]-n` with `a(0)=1, a(1)=6`
-/

namespace A192750.P4285055795962276689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192750.P4285055795962276689

namespace A192750

/-- `∑[a(n-1)-(1-a(n-2))]-n` -/
def P4285055795962276689.Spec : Prop :=
  ∀ n, P4285055795962276689.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4285055795962276689.correct : P4285055795962276689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P4285055795962276689.f1, A192750.P4285055795962276689.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a]

end A192750

/-! ## A192750.P2003480224437388742

`∑[A022088(n)]+1`
-/

namespace A192750.P2003480224437388742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192750.P2003480224437388742

namespace A192750

/-- `∑[A022088(n)]+1` -/
def P2003480224437388742.Spec : Prop :=
  ∀ n, P2003480224437388742.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2003480224437388742.correct : P2003480224437388742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P2003480224437388742.f1, A192750.P2003480224437388742.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A022088, A022088.P13238787405379109622.a]

end A192750

/-! ## A192750.P15759147169594535790

`A022088(n+2)-4`
-/

namespace A192750.P15759147169594535790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022088 (n + 2) - 4

end

end A192750.P15759147169594535790

namespace A192750

/-- `A022088(n+2)-4` -/
def P15759147169594535790.Spec : Prop :=
  ∀ n, P15759147169594535790.a n = A192750 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15759147169594535790.correct : P15759147169594535790.Spec := by
  sequence_tactic Tactics.offset_window_closers [A192750] [A192750.P15759147169594535790.a, A192750.P9782303663270733749.a] []

end A192750

/-! ## A192750.P1063387930698099427

`∑[A022093(n)/2]+1`
-/

namespace A192750.P1063387930698099427
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022093 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192750.P1063387930698099427

namespace A192750

/-- `∑[A022093(n)/2]+1` -/
def P1063387930698099427.Spec : Prop :=
  ∀ n, P1063387930698099427.a n = (A192750 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1063387930698099427.correct : P1063387930698099427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P1063387930698099427.f1, A192750.P1063387930698099427.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A022093, A022093.P316154037428549231.a]

end A192750

/-! ## A192750.P4215222633075091409

`∑[5*A000045(n)]+1`
-/

namespace A192750.P4215222633075091409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192750.P4215222633075091409

namespace A192750

/-- `∑[5*A000045(n)]+1` -/
def P4215222633075091409.Spec : Prop :=
  ∀ n, P4215222633075091409.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4215222633075091409.correct : P4215222633075091409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P4215222633075091409.f1, A192750.P4215222633075091409.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a]

end A192750

/-! ## A192750.P5497214551466648387

`A053311(n)+A000045(n)`
-/

namespace A192750.P5497214551466648387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053311 n + A000045 n

end

end A192750.P5497214551466648387

namespace A192750

/-- `A053311(n)+A000045(n)` -/
def P5497214551466648387.Spec : Prop :=
  ∀ n, P5497214551466648387.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5497214551466648387.correct : P5497214551466648387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P5497214551466648387.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A053311, A053311.P9778916155767506881.a]

end A192750

/-! ## A192750.P9966181077439495438

`A168193(n)+A000285(n)`
-/

namespace A192750.P9966181077439495438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168193 n + A000285 n

end

end A192750.P9966181077439495438

namespace A192750

/-- `A168193(n)+A000285(n)` -/
def P9966181077439495438.Spec : Prop :=
  ∀ n, P9966181077439495438.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9966181077439495438.correct : P9966181077439495438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P9966181077439495438.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A168193, A168193.P10033512296613066054.a]

end A192750

/-! ## A192750.P3345572176224010044

`A154691(n)+A022308(n)`
-/

namespace A192750.P3345572176224010044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154691 n + A022308 n

end

end A192750.P3345572176224010044

namespace A192750

/-- `A154691(n)+A022308(n)` -/
def P3345572176224010044.Spec : Prop :=
  ∀ n, P3345572176224010044.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3345572176224010044.correct : P3345572176224010044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P3345572176224010044.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A022308, A022308.P3901341239502445022.a, A154691, A154691.P6142259610213504236.a]

end A192750

/-! ## A192750.P3808944741406982064

`A168674(n)+A014739(n)`
-/

namespace A192750.P3808944741406982064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 n + A014739 n

end

end A192750.P3808944741406982064

namespace A192750

/-- `A168674(n)+A014739(n)` -/
def P3808944741406982064.Spec : Prop :=
  ∀ n, P3808944741406982064.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3808944741406982064.correct : P3808944741406982064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P3808944741406982064.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A014739, A014739.P6366722670631811608.a, A168674, A168674.P4972307837167662134.a, A001610, A001610.P768124038299274592.a]

end A192750

/-! ## A192750.P16607611793653836895

`A171516(n)+A022309(n)`
-/

namespace A192750.P16607611793653836895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171516 n + A022309 n

end

end A192750.P16607611793653836895

namespace A192750

/-- `A171516(n)+A022309(n)` -/
def P16607611793653836895.Spec : Prop :=
  ∀ n, P16607611793653836895.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16607611793653836895.correct : P16607611793653836895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P16607611793653836895.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A022309, A022309.P16069793036239963023.a, A171516, A171516.P3433251004724366765.a]

end A192750

/-! ## A192750.P15934855107570451895

`A182415(n)+A022087(n)`
-/

namespace A192750.P15934855107570451895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n + A022087 n

end

end A192750.P15934855107570451895

namespace A192750

/-- `A182415(n)+A022087(n)` -/
def P15934855107570451895.Spec : Prop :=
  ∀ n, P15934855107570451895.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15934855107570451895.correct : P15934855107570451895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P15934855107570451895.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A022087, A022087.P15759272974687768527.a, A182415, A182415.P17969464901256259987.a]

end A192750

/-! ## A192750.P15808754153911177852

`A187891(n)+A111721(n)`
-/

namespace A192750.P15808754153911177852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 n + A111721 n

end

end A192750.P15808754153911177852

namespace A192750

/-- `A187891(n)+A111721(n)` -/
def P15808754153911177852.Spec : Prop :=
  ∀ n, P15808754153911177852.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15808754153911177852.correct : P15808754153911177852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P15808754153911177852.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A111721, A111721.P8996990318149202434.a, A187891, A187891.P13631464360419839394.a]

end A192750

/-! ## A192750.P1345522772851688525

`A026390(n)-A152163(n)`
-/

namespace A192750.P1345522772851688525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026390 n - A152163 n

end

end A192750.P1345522772851688525

namespace A192750

/-- `A026390(n)-A152163(n)` -/
def P1345522772851688525.Spec : Prop :=
  ∀ n, P1345522772851688525.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1345522772851688525.correct : P1345522772851688525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P1345522772851688525.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A026390, A026390.P818970751127582823.a, A152163, A152163.P15912959983015136417.a]

end A192750

/-! ## A192750.P9086092851642034517

`A022136(n)-A157727(n)`
-/

namespace A192750.P9086092851642034517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022136 n - A157727 n

end

end A192750.P9086092851642034517

namespace A192750

/-- `A022136(n)-A157727(n)` -/
def P9086092851642034517.Spec : Prop :=
  ∀ n, P9086092851642034517.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9086092851642034517.correct : P9086092851642034517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P9086092851642034517.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A022136, A022136.P11480540574135327618.a, A157727, A157727.P751779701380853510.a, A000032, A000032.P8352177345629330861.a]

end A192750

/-! ## A192750.P15266522633117581372

`A192752(n)-A000045(n)`
-/

namespace A192750.P15266522633117581372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192752 n - A000045 n

end

end A192750.P15266522633117581372

namespace A192750

/-- `A192752(n)-A000045(n)` -/
def P15266522633117581372.Spec : Prop :=
  ∀ n, P15266522633117581372.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15266522633117581372.correct : P15266522633117581372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P15266522633117581372.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A192752, A192752.P9358778531177250554.a]

end A192750

/-! ## A192750.P12139093279639023384

`A027961(n+1)+A001610(n)`
-/

namespace A192750.P12139093279639023384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027961 (n + 1) + A001610 n

end

end A192750.P12139093279639023384

namespace A192750

/-- `A027961(n+1)+A001610(n)` -/
def P12139093279639023384.Spec : Prop :=
  ∀ n, P12139093279639023384.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12139093279639023384.correct : P12139093279639023384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P12139093279639023384.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A001610, A001610.P768124038299274592.a, A027961, A027961.P13202310482480175231.a, A000032, A000032.P8352177345629330861.a]

end A192750

/-! ## A192750.P14041778877237954932

`A030119(n+1)+A002062(n)`
-/

namespace A192750.P14041778877237954932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 (n + 1) + A002062 n

end

end A192750.P14041778877237954932

namespace A192750

/-- `A030119(n+1)+A002062(n)` -/
def P14041778877237954932.Spec : Prop :=
  ∀ n, P14041778877237954932.a n = A192750 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14041778877237954932.correct : P14041778877237954932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192750] [A192750.P14041778877237954932.a, A192750.P9782303663270733749.a] [A000045, A000045.P11838749114346432762.a, A002062, A002062.P4072436808255348786.a, A030119, A030119.P11249973913337593535.a]

end A192750

/-!
# A192751: Define a pair of sequences c_n, d_n by c_0=0, d_0=1 and thereafter c_n = c_{n-1}+d_{n-1}, d_n = c_{n-1}+4*n+2; sequence here is c_n.

The programs for A192751, the canonical program `A192751.P18364548189008274517` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192751 has offset 0).

The definition of A192751 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192751.P13572089501353245178

`ogf((x+4x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192751.P13572089501353245178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, -1] [1, -3, 2, 1, -1] n

end

end A192751.P13572089501353245178

namespace A192751

/-- `ogf((x+4x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P13572089501353245178.Spec : Prop :=
  ∀ n, P13572089501353245178.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13572089501353245178.correct : P13572089501353245178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P13572089501353245178.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a]

end A192751

/-! ## A192751.P18364548189008274517

`5*A000045(n+3)-(4*n+10)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192751

/-- `5*A000045(n+3)-(4*n+10)` -/
def P18364548189008274517.Spec : Prop :=
  ∀ n, P18364548189008274517.a n = A192751 n

theorem P18364548189008274517.correct : P18364548189008274517.Spec := by
  intro n
  simp only [A192751]

end A192751

/-! ## A192751.P3968722922936378882

`∑[a(n-1)+a(n-2)+4]` with `a(0)=0, a(1)=1, a(2)=6`
-/

namespace A192751.P3968722922936378882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 6] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192751.P3968722922936378882

namespace A192751

/-- `∑[a(n-1)+a(n-2)+4]` -/
def P3968722922936378882.Spec : Prop :=
  ∀ n, (P3968722922936378882.a n : ℤ) = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3968722922936378882.correct : P3968722922936378882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P3968722922936378882.f1, A192751.P3968722922936378882.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a]

end A192751

/-! ## A192751.P7264081203738736947

`n-∑[a(n-1)-(5-a(n-2))]` with `a(0)=0, a(1)=0`
-/

namespace A192751.P7264081203738736947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) - (5 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192751.P7264081203738736947

namespace A192751

/-- `n-∑[a(n-1)-(5-a(n-2))]` -/
def P7264081203738736947.Spec : Prop :=
  ∀ n, P7264081203738736947.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7264081203738736947.correct : P7264081203738736947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P7264081203738736947.f1, A192751.P7264081203738736947.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a]

end A192751

/-! ## A192751.P14654422068604098125

`4*n-2+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192751.P14654422068604098125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (4 * n : ℤ) - 2 + (a (n - 1) + a (n - 2))

end

end A192751.P14654422068604098125

namespace A192751

/-- `4*n-2+a(n-1)+a(n-2)` -/
def P14654422068604098125.Spec : Prop :=
  ∀ n, P14654422068604098125.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14654422068604098125.correct : P14654422068604098125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P14654422068604098125.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a]

end A192751

/-! ## A192751.P5772052242014127146

`4*n-(2-a(n-1)-a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A192751.P5772052242014127146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (4 * n : ℤ) - (2 - a (n - 1) - a (n - 2))

end

end A192751.P5772052242014127146

namespace A192751

/-- `4*n-(2-a(n-1)-a(n-2))` -/
def P5772052242014127146.Spec : Prop :=
  ∀ n, P5772052242014127146.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5772052242014127146.correct : P5772052242014127146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P5772052242014127146.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a]

end A192751

/-! ## A192751.P15829141307001181620

`∑[5*A000071(n+1)]+n`
-/

namespace A192751.P15829141307001181620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A192751.P15829141307001181620

namespace A192751

/-- `∑[5*A000071(n+1)]+n` -/
def P15829141307001181620.Spec : Prop :=
  ∀ n, P15829141307001181620.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15829141307001181620.correct : P15829141307001181620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P15829141307001181620.f1, A192751.P15829141307001181620.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a]

end A192751

/-! ## A192751.P1644195403004016081

`∑[5*A000045(n+1)-4]-1`
-/

namespace A192751.P1644195403004016081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000045 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A192751.P1644195403004016081

namespace A192751

/-- `∑[5*A000045(n+1)-4]-1` -/
def P1644195403004016081.Spec : Prop :=
  ∀ n, P1644195403004016081.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1644195403004016081.correct : P1644195403004016081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P1644195403004016081.f1, A192751.P1644195403004016081.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a]

end A192751

/-! ## A192751.P11563584245577778898

`5*floor(∑[ϕ*A000045(n)])-4*n`
-/

namespace A192751.P11563584245577778898
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio * (A000045 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ - (4 * n : ℤ)

end

end A192751.P11563584245577778898

namespace A192751

/-- `5*floor(∑[ϕ*A000045(n)])-4*n` -/
def P11563584245577778898.Spec : Prop :=
  ∀ n, P11563584245577778898.a n = A192751 n

end A192751

/-! ## A192751.P12405574393031314628

`A210730(n)+A192951(n)`
-/

namespace A192751.P12405574393031314628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A192951 n

end

end A192751.P12405574393031314628

namespace A192751

/-- `A210730(n)+A192951(n)` -/
def P12405574393031314628.Spec : Prop :=
  ∀ n, P12405574393031314628.a n = A192751 n

end A192751

/-! ## A192751.P4558800829790227009

`A210731(n)+A192952(n)`
-/

namespace A192751.P4558800829790227009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210731 n + A192952 n

end

end A192751.P4558800829790227009

namespace A192751

/-- `A210731(n)+A192952(n)` -/
def P4558800829790227009.Spec : Prop :=
  ∀ n, P4558800829790227009.a n = A192751 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4558800829790227009.correct : P4558800829790227009.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192751] [A192751.P4558800829790227009.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A192952, A192952.P9322582250482871052.a, A210731, A210731.P15806880978871814020.a]

end A192751

/-! ## A192751.P6260643751083657160

`A192961(n)-A014283(n)`
-/

namespace A192751.P6260643751083657160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192961 n - A014283 n

end

end A192751.P6260643751083657160

namespace A192751

/-- `A192961(n)-A014283(n)` -/
def P6260643751083657160.Spec : Prop :=
  ∀ n, P6260643751083657160.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6260643751083657160.correct : P6260643751083657160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P6260643751083657160.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A014283, A014283.P650192608423277431.a, A192961, A192961.P7004515102547489021.a]

end A192751

/-! ## A192751.P6591034400239597776

`A192756(n)-A065220(n)`
-/

namespace A192751.P6591034400239597776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192756 n - A065220 n

end

end A192751.P6591034400239597776

namespace A192751

/-- `A192756(n)-A065220(n)` -/
def P6591034400239597776.Spec : Prop :=
  ∀ n, P6591034400239597776.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6591034400239597776.correct : P6591034400239597776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P6591034400239597776.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A065220, A065220.P6653459094866898540.a, A192756, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a]

end A192751

/-! ## A192751.P11640997289518795595

`A192975(n)-A212804(n)`
-/

namespace A192751.P11640997289518795595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192975 n - A212804 n

end

end A192751.P11640997289518795595

namespace A192751

/-- `A192975(n)-A212804(n)` -/
def P11640997289518795595.Spec : Prop :=
  ∀ n, P11640997289518795595.a n = A192751 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11640997289518795595.correct : P11640997289518795595.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192751] [A192751.P11640997289518795595.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A192975, A192975.P2558519318076799681.a, A212804, A212804.P11720252403142705008.a]

end A192751

/-! ## A192751.P8429782337980282269

`A192749(n)+A000071(n+1)`
-/

namespace A192751.P8429782337980282269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192749 n + A000071 (n + 1)

end

end A192751.P8429782337980282269

namespace A192751

/-- `A192749(n)+A000071(n+1)` -/
def P8429782337980282269.Spec : Prop :=
  ∀ n, P8429782337980282269.a n = A192751 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8429782337980282269.correct : P8429782337980282269.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192751] [A192751.P8429782337980282269.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A192749, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a]

end A192751

/-! ## A192751.P11275958419575518620

`A192753(n)-A000071(n+1)`
-/

namespace A192751.P11275958419575518620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192753 n - A000071 (n + 1)

end

end A192751.P11275958419575518620

namespace A192751

/-- `A192753(n)-A000071(n+1)` -/
def P11275958419575518620.Spec : Prop :=
  ∀ n, P11275958419575518620.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11275958419575518620.correct : P11275958419575518620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P11275958419575518620.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A192753, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a]

end A192751

/-! ## A192751.P2742821184141320032

`A192971(n)-A000045(n+1)`
-/

namespace A192751.P2742821184141320032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192971 n - A000045 (n + 1)

end

end A192751.P2742821184141320032

namespace A192751

/-- `A192971(n)-A000045(n+1)` -/
def P2742821184141320032.Spec : Prop :=
  ∀ n, P2742821184141320032.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2742821184141320032.correct : P2742821184141320032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P2742821184141320032.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A192971, A192971.P18091524558000890712.a]

end A192751

/-! ## A192751.P12756176072202807066

`2*A001891(n)-A000045(n)`
-/

namespace A192751.P12756176072202807066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001891 n - A000045 n

end

end A192751.P12756176072202807066

namespace A192751

/-- `2*A001891(n)-A000045(n)` -/
def P12756176072202807066.Spec : Prop :=
  ∀ n, P12756176072202807066.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12756176072202807066.correct : P12756176072202807066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P12756176072202807066.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A001891, A001891.P1203612219658713837.a]

end A192751

/-! ## A192751.P7087470873342459899

`A001891(n)+A192761(n)-n`
-/

namespace A192751.P7087470873342459899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n + (A192761 n - (n : ℤ))

end

end A192751.P7087470873342459899

namespace A192751

/-- `A001891(n)+A192761(n)-n` -/
def P7087470873342459899.Spec : Prop :=
  ∀ n, P7087470873342459899.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7087470873342459899.correct : P7087470873342459899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P7087470873342459899.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A001891, A001891.P1203612219658713837.a, A192761, A192761.P3688288370924065045.a]

end A192751

/-! ## A192751.P3377695675133657747

`∑[A182415(n)-A000045(n)]-1`
-/

namespace A192751.P3377695675133657747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n - A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A192751.P3377695675133657747

namespace A192751

/-- `∑[A182415(n)-A000045(n)]-1` -/
def P3377695675133657747.Spec : Prop :=
  ∀ n, P3377695675133657747.a n = A192751 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3377695675133657747.correct : P3377695675133657747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192751] [A192751.P3377695675133657747.f1, A192751.P3377695675133657747.a, A192751.P18364548189008274517.a] [A000045, A000045.P11838749114346432762.a, A182415, A182415.P17969464901256259987.a]

end A192751

/-!
# A192752: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192752, the canonical program `A192752.P9358778531177250554` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192752 has offset 0).

The definition of A192752 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 475 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192752.P9358778531177250554

`ogf((1+5x-2x^2)/(1-2x+x^3))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192752

/-- `ogf((1+5x-2x^2)/(1-2x+x^3))` -/
def P9358778531177250554.Spec : Prop :=
  ∀ n, P9358778531177250554.a n = A192752 n

theorem P9358778531177250554.correct : P9358778531177250554.Spec := by
  intro n
  simp only [A192752]

end A192752

/-! ## A192752.P12186943017330377187

`A000071(n+3)+5*A000071(n+2)-2*A000071(n+1)`
-/

namespace A192752.P12186943017330377187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3) + 5 * A000071 (n + 2) - 2 * A000071 (n + 1)

end

end A192752.P12186943017330377187

namespace A192752

/-- `A000071(n+3)+5*A000071(n+2)-2*A000071(n+1)` -/
def P12186943017330377187.Spec : Prop :=
  ∀ n, P12186943017330377187.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12186943017330377187.correct : P12186943017330377187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P12186943017330377187.a, A192752.P9358778531177250554.a] [A000071, A000071.P17543778731970887199.a, A000045, A000045.P11838749114346432762.a]

end A192752

/-! ## A192752.P564536643565906825

`4+a(n-1)+a(n-2)` with `a(0)=1, a(1)=7`
-/

namespace A192752.P564536643565906825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n a =>
  4 + a (n - 1) + a (n - 2)

end

end A192752.P564536643565906825

namespace A192752

/-- `4+a(n-1)+a(n-2)` -/
def P564536643565906825.Spec : Prop :=
  ∀ n, (P564536643565906825.a n : ℤ) = A192752 n

/-- Found by the tactic `generating_function`. -/
theorem P564536643565906825.correct : P564536643565906825.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192752, Nat.add_sub_cancel, A192752.P564536643565906825.a, A192752.P9358778531177250554.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192752

/-! ## A192752.P1688373405015190867

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=7, a(2)=12`
-/

namespace A192752.P1688373405015190867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 12] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A192752.P1688373405015190867

namespace A192752

/-- `2*a(n-1)-a(n-3)` -/
def P1688373405015190867.Spec : Prop :=
  ∀ n, P1688373405015190867.a n = A192752 n

/-- Found by the tactic `generating_function`. -/
theorem P1688373405015190867.correct : P1688373405015190867.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192752, Nat.add_sub_cancel, A192752.P1688373405015190867.a, A192752.P9358778531177250554.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192752

/-! ## A192752.P2525289856624201938

`abs(Δ[a(n-2)-a(n-1)])-4` with `a(0)=1, a(1)=6`
-/

namespace A192752.P2525289856624201938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| - 4

end

end A192752.P2525289856624201938

namespace A192752

/-- `abs(Δ[a(n-2)-a(n-1)])-4` -/
def P2525289856624201938.Spec : Prop :=
  ∀ n, P2525289856624201938.a n = A192752 n

end A192752

/-! ## A192752.P2335552302834735868

`∑[a(n-1)-floor(-a(n-2))]` with `a(0)=1, a(1)=6, a(2)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A192752.P2335552302834735868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 5] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192752.P2335552302834735868

namespace A192752

/-- `∑[a(n-1)-floor(-a(n-2))]` -/
def P2335552302834735868.Spec : Prop :=
  ∀ n, P2335552302834735868.a n = A192752 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2335552302834735868.correct : P2335552302834735868.Spec := by
  sequence_tactic Tactics.keepers_merged [A192752] [A192752.P2335552302834735868.f1, A192752.P2335552302834735868.a, A192752.P9358778531177250554.a] []

end A192752

/-! ## A192752.P14198248682049932684

`A022136(n)-4`
-/

namespace A192752.P14198248682049932684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022136 n - 4

end

end A192752.P14198248682049932684

namespace A192752

/-- `A022136(n)-4` -/
def P14198248682049932684.Spec : Prop :=
  ∀ n, P14198248682049932684.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14198248682049932684.correct : P14198248682049932684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P14198248682049932684.a, A192752.P9358778531177250554.a] [A022136, A022136.P11480540574135327618.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192752

/-! ## A192752.P6314244658753547217

`A154691(n)+A022309(n)`
-/

namespace A192752.P6314244658753547217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154691 n + A022309 n

end

end A192752.P6314244658753547217

namespace A192752

/-- `A154691(n)+A022309(n)` -/
def P6314244658753547217.Spec : Prop :=
  ∀ n, P6314244658753547217.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6314244658753547217.correct : P6314244658753547217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P6314244658753547217.a, A192752.P9358778531177250554.a] [A022309, A022309.P16069793036239963023.a, A154691, A154691.P6142259610213504236.a]

end A192752

/-! ## A192752.P7662299393524137242

`A168193(n)+A022095(n)`
-/

namespace A192752.P7662299393524137242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168193 n + A022095 n

end

end A192752.P7662299393524137242

namespace A192752

/-- `A168193(n)+A022095(n)` -/
def P7662299393524137242.Spec : Prop :=
  ∀ n, P7662299393524137242.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7662299393524137242.correct : P7662299393524137242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P7662299393524137242.a, A192752.P9358778531177250554.a] [A022095, A022095.P17672997871501638119.a, A168193, A168193.P10033512296613066054.a]

end A192752

/-! ## A192752.P4554805856036954930

`A192750(n)+A000045(n)`
-/

namespace A192752.P4554805856036954930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192750 n + A000045 n

end

end A192752.P4554805856036954930

namespace A192752

/-- `A192750(n)+A000045(n)` -/
def P4554805856036954930.Spec : Prop :=
  ∀ n, P4554805856036954930.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4554805856036954930.correct : P4554805856036954930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P4554805856036954930.a, A192752.P9358778531177250554.a] [A000045, A000045.P11838749114346432762.a, A192750, A192750.P9782303663270733749.a]

end A192752

/-! ## A192752.P380645644140712074

`A171516(n)+A022310(n)`
-/

namespace A192752.P380645644140712074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171516 n + A022310 n

end

end A192752.P380645644140712074

namespace A192752

/-- `A171516(n)+A022310(n)` -/
def P380645644140712074.Spec : Prop :=
  ∀ n, P380645644140712074.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P380645644140712074.correct : P380645644140712074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P380645644140712074.a, A192752.P9358778531177250554.a] [A022310, A022310.P13553319970620797841.a, A171516, A171516.P3433251004724366765.a]

end A192752

/-! ## A192752.P4910247003133628153

`A192746(n)+A001610(n)`
-/

namespace A192752.P4910247003133628153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192746 n + A001610 n

end

end A192752.P4910247003133628153

namespace A192752

/-- `A192746(n)+A001610(n)` -/
def P4910247003133628153.Spec : Prop :=
  ∀ n, P4910247003133628153.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4910247003133628153.correct : P4910247003133628153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P4910247003133628153.a, A192752.P9358778531177250554.a] [A001610, A001610.P768124038299274592.a, A192746, A192746.P8587307315356507195.a]

end A192752

/-! ## A192752.P8004046087379145373

`A182415(n)+A022088(n)`
-/

namespace A192752.P8004046087379145373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n + A022088 n

end

end A192752.P8004046087379145373

namespace A192752

/-- `A182415(n)+A022088(n)` -/
def P8004046087379145373.Spec : Prop :=
  ∀ n, P8004046087379145373.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8004046087379145373.correct : P8004046087379145373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P8004046087379145373.a, A192752.P9358778531177250554.a] [A022088, A022088.P13238787405379109622.a, A182415, A182415.P17969464901256259987.a, A000045, A000045.P11838749114346432762.a]

end A192752

/-! ## A192752.P2088824884315024854

`A187892(n)+A111721(n)`
-/

namespace A192752.P2088824884315024854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187892 n + A111721 n

end

end A192752.P2088824884315024854

namespace A192752

/-- `A187892(n)+A111721(n)` -/
def P2088824884315024854.Spec : Prop :=
  ∀ n, P2088824884315024854.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2088824884315024854.correct : P2088824884315024854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P2088824884315024854.a, A192752.P9358778531177250554.a] [A111721, A111721.P8996990318149202434.a, A187892, A187892.P2790419022995706593.a]

end A192752

/-! ## A192752.P11623729266470284208

`A022137(n)-A157727(n)`
-/

namespace A192752.P11623729266470284208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022137 n - A157727 n

end

end A192752.P11623729266470284208

namespace A192752

/-- `A022137(n)-A157727(n)` -/
def P11623729266470284208.Spec : Prop :=
  ∀ n, P11623729266470284208.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11623729266470284208.correct : P11623729266470284208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P11623729266470284208.a, A192752.P9358778531177250554.a] [A022137, A022137.P8840843518044374614.a, A157727, A157727.P751779701380853510.a, A000045, A000045.P11838749114346432762.a]

end A192752

/-! ## A192752.P7350712241017976671

`A001611(n)+∑[A022088(n)]`
-/

namespace A192752.P7350712241017976671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192752.P7350712241017976671

namespace A192752

/-- `A001611(n)+∑[A022088(n)]` -/
def P7350712241017976671.Spec : Prop :=
  ∀ n, P7350712241017976671.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7350712241017976671.correct : P7350712241017976671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P7350712241017976671.f1, A192752.P7350712241017976671.a, A192752.P9358778531177250554.a] [A001611, A001611.P16593652898942925329.a, A022088, A022088.P13238787405379109622.a, A000045, A000045.P11838749114346432762.a]

end A192752

/-! ## A192752.P1167282715079059323

`A027961(n+1)+A022308(n)`
-/

namespace A192752.P1167282715079059323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027961 (n + 1) + A022308 n

end

end A192752.P1167282715079059323

namespace A192752

/-- `A027961(n+1)+A022308(n)` -/
def P1167282715079059323.Spec : Prop :=
  ∀ n, P1167282715079059323.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1167282715079059323.correct : P1167282715079059323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P1167282715079059323.a, A192752.P9358778531177250554.a] [A022308, A022308.P3901341239502445022.a, A027961, A027961.P13202310482480175231.a, A000032, A000032.P8352177345629330861.a]

end A192752

/-! ## A192752.P12088302042781775737

`A168674(n)+A001911(n+1)`
-/

namespace A192752.P12088302042781775737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 n + A001911 (n + 1)

end

end A192752.P12088302042781775737

namespace A192752

/-- `A168674(n)+A001911(n+1)` -/
def P12088302042781775737.Spec : Prop :=
  ∀ n, P12088302042781775737.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12088302042781775737.correct : P12088302042781775737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P12088302042781775737.a, A192752.P9358778531177250554.a] [A001911, A001911.P2299546665043418976.a, A168674, A168674.P4972307837167662134.a, A000045, A000045.P11838749114346432762.a, A001610, A001610.P768124038299274592.a]

end A192752

/-! ## A192752.P11670598658972594411

`A206417(n+1)+A000285(n)`
-/

namespace A192752.P11670598658972594411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206417 (n + 1) + A000285 n

end

end A192752.P11670598658972594411

namespace A192752

/-- `A206417(n+1)+A000285(n)` -/
def P11670598658972594411.Spec : Prop :=
  ∀ n, P11670598658972594411.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11670598658972594411.correct : P11670598658972594411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P11670598658972594411.a, A192752.P9358778531177250554.a] [A000285, A000285.P4375140302630972773.a, A206417, A206417.P2195007074502506346.a]

end A192752

/-! ## A192752.P8536830123078888569

`A182415(n+1)-A212804(n)`
-/

namespace A192752.P8536830123078888569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 (n + 1) - A212804 n

end

end A192752.P8536830123078888569

namespace A192752

/-- `A182415(n+1)-A212804(n)` -/
def P8536830123078888569.Spec : Prop :=
  ∀ n, P8536830123078888569.a n = A192752 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8536830123078888569.correct : P8536830123078888569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192752] [A192752.P8536830123078888569.a, A192752.P9358778531177250554.a] [A182415, A182415.P17969464901256259987.a, A212804, A212804.P11720252403142705008.a]

end A192752

/-!
# A192753: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192753, the canonical program `A192753.P2062702028771195969` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192753 has offset 0).

The definition of A192753 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192753.P12166533706281621697

`ogf((x+5x^2-2x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192753.P12166533706281621697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, -2] [1, -3, 2, 1, -1] n

end

end A192753.P12166533706281621697

namespace A192753

/-- `ogf((x+5x^2-2x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P12166533706281621697.Spec : Prop :=
  ∀ n, P12166533706281621697.a n = A192753 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12166533706281621697.correct : P12166533706281621697.Spec := by
  sequence_tactic Tactics.keepers_merged [A192753] [A192753.P12166533706281621697.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] []

end A192753

/-! ## A192753.P2062702028771195969

`∑[a(n-1)+a(n-2)+4]` with `a(0)=0, a(1)=1, a(2)=7`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192753

/-- `∑[a(n-1)+a(n-2)+4]` -/
def P2062702028771195969.Spec : Prop :=
  ∀ n, (P2062702028771195969.a n : ℤ) = A192753 n

theorem P2062702028771195969.correct : P2062702028771195969.Spec := by
  intro n
  simp only [A192753]

end A192753

/-! ## A192753.P7481829146430540349

`2*(a(n-1)+2)-a(n-3)` with `a(0)=0, a(1)=1, a(2)=8`
-/

namespace A192753.P7481829146430540349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 8] fun n a =>
  2 * (a (n - 1) + 2) - a (n - 3)

end

end A192753.P7481829146430540349

namespace A192753

/-- `2*(a(n-1)+2)-a(n-3)` -/
def P7481829146430540349.Spec : Prop :=
  ∀ n, P7481829146430540349.a n = A192753 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7481829146430540349.correct : P7481829146430540349.Spec := by
  sequence_tactic Tactics.keepers_merged [A192753] [A192753.P7481829146430540349.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] []

end A192753

/-! ## A192753.P6577261981154723025

`2*a(n-1)-(a(n-3)-4)` with `a(0)=0, a(1)=1, a(2)=8`
-/

namespace A192753.P6577261981154723025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 8] fun n a =>
  2 * a (n - 1) - (a (n - 3) - 4)

end

end A192753.P6577261981154723025

namespace A192753

/-- `2*a(n-1)-(a(n-3)-4)` -/
def P6577261981154723025.Spec : Prop :=
  ∀ n, P6577261981154723025.a n = A192753 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6577261981154723025.correct : P6577261981154723025.Spec := by
  sequence_tactic Tactics.keepers_merged [A192753] [A192753.P6577261981154723025.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] []

end A192753

/-! ## A192753.P5197362190350709702

`A192971(n)-1`
-/

namespace A192753.P5197362190350709702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192971 n - 1

end

end A192753.P5197362190350709702

namespace A192753

/-- `A192971(n)-1` -/
def P5197362190350709702.Spec : Prop :=
  ∀ n, P5197362190350709702.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5197362190350709702.correct : P5197362190350709702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P5197362190350709702.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A192971, A192971.P18091524558000890712.a]

end A192753

/-! ## A192753.P16058580851099375935

`A210731(n)+A192951(n)`
-/

namespace A192753.P16058580851099375935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210731 n + A192951 n

end

end A192753.P16058580851099375935

namespace A192753

/-- `A210731(n)+A192951(n)` -/
def P16058580851099375935.Spec : Prop :=
  ∀ n, P16058580851099375935.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16058580851099375935.correct : P16058580851099375935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P16058580851099375935.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A192951, A192951.P17679009694418664798.a, A210731, A210731.P15806880978871814020.a, A000285, A000285.P4375140302630972773.a]

end A192753

/-! ## A192753.P7611069150338349482

`A192755(n)-A065220(n)`
-/

namespace A192753.P7611069150338349482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192755 n - A065220 n

end

end A192753.P7611069150338349482

namespace A192753

/-- `A192755(n)-A065220(n)` -/
def P7611069150338349482.Spec : Prop :=
  ∀ n, P7611069150338349482.a n = A192753 n

end A192753

/-! ## A192753.P7388263804497578088

`A192751(n)+A000071(n+1)`
-/

namespace A192753.P7388263804497578088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192751 n + A000071 (n + 1)

end

end A192753.P7388263804497578088

namespace A192753

/-- `A192751(n)+A000071(n+1)` -/
def P7388263804497578088.Spec : Prop :=
  ∀ n, P7388263804497578088.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7388263804497578088.correct : P7388263804497578088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P7388263804497578088.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A000071, A000071.P17543778731970887199.a, A192751, A192751.P18364548189008274517.a, A000045, A000045.P11838749114346432762.a]

end A192753

/-! ## A192753.P114261354058029216

`A192749(n)+A019274(n+1)`
-/

namespace A192753.P114261354058029216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192749 n + A019274 (n + 1)

end

end A192753.P114261354058029216

namespace A192753

/-- `A192749(n)+A019274(n+1)` -/
def P114261354058029216.Spec : Prop :=
  ∀ n, P114261354058029216.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P114261354058029216.correct : P114261354058029216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P114261354058029216.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A019274, A019274.P14139806031149399444.a, A192749, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a]

end A192753

/-! ## A192753.P15512488929392253529

`A210730(n)+A192748(n+1)`
-/

namespace A192753.P15512488929392253529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A192748 (n + 1)

end

end A192753.P15512488929392253529

namespace A192753

/-- `A210730(n)+A192748(n+1)` -/
def P15512488929392253529.Spec : Prop :=
  ∀ n, P15512488929392253529.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15512488929392253529.correct : P15512488929392253529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P15512488929392253529.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A192748, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a, A210730, A210730.P6473718467525883520.a]

end A192753

/-! ## A192753.P14448678199491551867

`A023652(n+1)-A022318(n)`
-/

namespace A192753.P14448678199491551867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023652 (n + 1) - A022318 n

end

end A192753.P14448678199491551867

namespace A192753

/-- `A023652(n+1)-A022318(n)` -/
def P14448678199491551867.Spec : Prop :=
  ∀ n, P14448678199491551867.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14448678199491551867.correct : P14448678199491551867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P14448678199491551867.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A022318, A022318.P6062539651723230646.a, A023652, A023652.P9846762925165203096.a, A000045, A000045.P11838749114346432762.a]

end A192753

/-! ## A192753.P14884459645535926242

`A000045(n)+A192975(n)-1`
-/

namespace A192753.P14884459645535926242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A192975 n - 1)

end

end A192753.P14884459645535926242

namespace A192753

/-- `A000045(n)+A192975(n)-1` -/
def P14884459645535926242.Spec : Prop :=
  ∀ n, P14884459645535926242.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14884459645535926242.correct : P14884459645535926242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P14884459645535926242.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A000045, A000045.P11838749114346432762.a, A192975, A192975.P2558519318076799681.a]

end A192753

/-! ## A192753.P13890568449752448938

`A001595(n)+A192749(n)-1`
-/

namespace A192753.P13890568449752448938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n + (A192749 n - 1)

end

end A192753.P13890568449752448938

namespace A192753

/-- `A001595(n)+A192749(n)-1` -/
def P13890568449752448938.Spec : Prop :=
  ∀ n, P13890568449752448938.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13890568449752448938.correct : P13890568449752448938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P13890568449752448938.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A001595, A001595.P7415644279485961533.a, A192749, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a]

end A192753

/-! ## A192753.P13701351764027128817

`A192973(n+1)-A001611(n)`
-/

namespace A192753.P13701351764027128817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192973 (n + 1) - A001611 n

end

end A192753.P13701351764027128817

namespace A192753

/-- `A192973(n+1)-A001611(n)` -/
def P13701351764027128817.Spec : Prop :=
  ∀ n, P13701351764027128817.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13701351764027128817.correct : P13701351764027128817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P13701351764027128817.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A001611, A001611.P16593652898942925329.a, A192973, A192973.P13368377829101834098.a, A000045, A000045.P11838749114346432762.a]

end A192753

/-! ## A192753.P6859641039529846671

`A001891(n)+A192954(n)-1`
-/

namespace A192753.P6859641039529846671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n + (A192954 n - 1)

end

end A192753.P6859641039529846671

namespace A192753

/-- `A001891(n)+A192954(n)-1` -/
def P6859641039529846671.Spec : Prop :=
  ∀ n, P6859641039529846671.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6859641039529846671.correct : P6859641039529846671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P6859641039529846671.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A001891, A001891.P1203612219658713837.a, A192954, A192954.P6151483265708356681.a]

end A192753

/-! ## A192753.P10030638963514715686

`A192951(n)+A210678(n)-1`
-/

namespace A192753.P10030638963514715686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + (A210678 n - 1)

end

end A192753.P10030638963514715686

namespace A192753

/-- `A192951(n)+A210678(n)-1` -/
def P10030638963514715686.Spec : Prop :=
  ∀ n, P10030638963514715686.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10030638963514715686.correct : P10030638963514715686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P10030638963514715686.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A192951, A192951.P17679009694418664798.a, A210678, A210678.P13397637260736914319.a, A000285, A000285.P4375140302630972773.a]

end A192753

/-! ## A192753.P13256198229282114021

`A192973(n+1)-(A000045(n)+1)`
-/

namespace A192753.P13256198229282114021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192973 (n + 1) - (A000045 n + 1)

end

end A192753.P13256198229282114021

namespace A192753

/-- `A192973(n+1)-(A000045(n)+1)` -/
def P13256198229282114021.Spec : Prop :=
  ∀ n, P13256198229282114021.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13256198229282114021.correct : P13256198229282114021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P13256198229282114021.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A000045, A000045.P11838749114346432762.a, A192973, A192973.P13368377829101834098.a]

end A192753

/-! ## A192753.P16694565119610345593

`A116730(n+1)+A210730(n)-1`
-/

namespace A192753.P16694565119610345593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116730 (n + 1) + (A210730 n - 1)

end

end A192753.P16694565119610345593

namespace A192753

/-- `A116730(n+1)+A210730(n)-1` -/
def P16694565119610345593.Spec : Prop :=
  ∀ n, P16694565119610345593.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16694565119610345593.correct : P16694565119610345593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P16694565119610345593.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A116730, A116730.P13133423435698078167.a, A210730, A210730.P6473718467525883520.a]

end A192753

/-! ## A192753.P13269799898186183260

`A192748(n+1)+A210677(n)-1`
-/

namespace A192753.P13269799898186183260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192748 (n + 1) + (A210677 n - 1)

end

end A192753.P13269799898186183260

namespace A192753

/-- `A192748(n+1)+A210677(n)-1` -/
def P13269799898186183260.Spec : Prop :=
  ∀ n, P13269799898186183260.a n = A192753 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13269799898186183260.correct : P13269799898186183260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192753] [A192753.P13269799898186183260.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A192748, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a, A210677, A210677.P3032730701818167226.a]

end A192753

/-! ## A192753.P11282348112697031678

`A192749(n)+2*A000071(n+1)`
-/

namespace A192753.P11282348112697031678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192749 n + 2 * A000071 (n + 1)

end

end A192753.P11282348112697031678

namespace A192753

/-- `A192749(n)+2*A000071(n+1)` -/
def P11282348112697031678.Spec : Prop :=
  ∀ n, P11282348112697031678.a n = A192753 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11282348112697031678.correct : P11282348112697031678.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192753] [A192753.P11282348112697031678.a, A192753.P2062702028771195969.f1, A192753.P2062702028771195969.a] [A000071, A000071.P17543778731970887199.a, A192749, A192749.P2142356004026081862.f1, A192749.P2142356004026081862.a, A000045, A000045.P11838749114346432762.a]

end A192753

/-!
# A192754: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192754, the canonical program `A192754.P675090596489904367` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192754 has offset 0).

The definition of A192754 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192754.P675090596489904367

`8*A000045(n)+3*A000032(n)-5`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192754

/-- `8*A000045(n)+3*A000032(n)-5` -/
def P675090596489904367.Spec : Prop :=
  ∀ n, P675090596489904367.a n = A192754 n

theorem P675090596489904367.correct : P675090596489904367.Spec := by
  intro n
  simp only [A192754]

end A192754

/-! ## A192754.P14511836682975552935

`ogf((1+4x)/(1-2x+x^3))`
-/

namespace A192754.P14511836682975552935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -2, 0, 1] n

end

end A192754.P14511836682975552935

namespace A192754

/-- `ogf((1+4x)/(1-2x+x^3))` -/
def P14511836682975552935.Spec : Prop :=
  ∀ n, P14511836682975552935.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14511836682975552935.correct : P14511836682975552935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P14511836682975552935.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192754

/-! ## A192754.P5071923505464482292

`A000071(n+3)+4*A000071(n+2)`
-/

namespace A192754.P5071923505464482292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3) + 4 * A000071 (n + 2)

end

end A192754.P5071923505464482292

namespace A192754

/-- `A000071(n+3)+4*A000071(n+2)` -/
def P5071923505464482292.Spec : Prop :=
  ∀ n, P5071923505464482292.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5071923505464482292.correct : P5071923505464482292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P5071923505464482292.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a]

end A192754

/-! ## A192754.P11914899321187777329

`∑[a(n-1)+a(n-2)]` with `a(0)=1, a(1)=5`
-/

namespace A192754.P11914899321187777329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P11914899321187777329

namespace A192754

/-- `∑[a(n-1)+a(n-2)]` -/
def P11914899321187777329.Spec : Prop :=
  ∀ n, (P11914899321187777329.a n : ℤ) = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11914899321187777329.correct : P11914899321187777329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P11914899321187777329.f1, A192754.P11914899321187777329.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192754

/-! ## A192754.P14437268326113075468

`5+a(n-1)+a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A192754.P14437268326113075468
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  5 + a (n - 1) + a (n - 2)

end

end A192754.P14437268326113075468

namespace A192754

/-- `5+a(n-1)+a(n-2)` -/
def P14437268326113075468.Spec : Prop :=
  ∀ n, (P14437268326113075468.a n : ℤ) = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14437268326113075468.correct : P14437268326113075468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P14437268326113075468.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192754

/-! ## A192754.P10524163412718275452

`∑[a(n-1)-floor(-a(n-2))]` with `a(0)=1, a(1)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A192754.P10524163412718275452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P10524163412718275452

namespace A192754

/-- `∑[a(n-1)-floor(-a(n-2))]` -/
def P10524163412718275452.Spec : Prop :=
  ∀ n, P10524163412718275452.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10524163412718275452.correct : P10524163412718275452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P10524163412718275452.f1, A192754.P10524163412718275452.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192754

/-! ## A192754.P5184229697177798878

`∑[a(n-1)-ceil(-a(n-2))]` with `a(0)=1, a(1)=5`

`ceil` is left out, it is the identity on integers.
-/

namespace A192754.P5184229697177798878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P5184229697177798878

namespace A192754

/-- `∑[a(n-1)-ceil(-a(n-2))]` -/
def P5184229697177798878.Spec : Prop :=
  ∀ n, P5184229697177798878.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5184229697177798878.correct : P5184229697177798878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P5184229697177798878.f1, A192754.P5184229697177798878.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192754

/-! ## A192754.P8566097352452114476

`∑[2*a(n-1)-a(n-3)]` with `a(0)=1, a(1)=5, a(2)=6`
-/

namespace A192754.P8566097352452114476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 6] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P8566097352452114476

namespace A192754

/-- `∑[2*a(n-1)-a(n-3)]` -/
def P8566097352452114476.Spec : Prop :=
  ∀ n, P8566097352452114476.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8566097352452114476.correct : P8566097352452114476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P8566097352452114476.f1, A192754.P8566097352452114476.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192754

/-! ## A192754.P7630260671571587023

`∑[a(n-1)-(a(n-3)-a(n-1))]` with `a(0)=1, a(1)=5, a(2)=6`
-/

namespace A192754.P7630260671571587023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 6] fun n f1 =>
  f1 (n - 1) - (f1 (n - 3) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P7630260671571587023

namespace A192754

/-- `∑[a(n-1)-(a(n-3)-a(n-1))]` -/
def P7630260671571587023.Spec : Prop :=
  ∀ n, P7630260671571587023.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7630260671571587023.correct : P7630260671571587023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P7630260671571587023.f1, A192754.P7630260671571587023.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A192754

/-! ## A192754.P4502401098638310210

`∑[A022095(n)]`
-/

namespace A192754.P4502401098638310210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P4502401098638310210

namespace A192754

/-- `∑[A022095(n)]` -/
def P4502401098638310210.Spec : Prop :=
  ∀ n, P4502401098638310210.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4502401098638310210.correct : P4502401098638310210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P4502401098638310210.f1, A192754.P4502401098638310210.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022095, A022095.P17672997871501638119.a]

end A192754

/-! ## A192754.P14397033595879747608

`∑[A022309(n)+1]`
-/

namespace A192754.P14397033595879747608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022309 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P14397033595879747608

namespace A192754

/-- `∑[A022309(n)+1]` -/
def P14397033595879747608.Spec : Prop :=
  ∀ n, P14397033595879747608.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14397033595879747608.correct : P14397033595879747608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P14397033595879747608.f1, A192754.P14397033595879747608.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022309, A022309.P16069793036239963023.a]

end A192754

/-! ## A192754.P3862618421587970577

`∑[A022367(n)/2]`
-/

namespace A192754.P3862618421587970577
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022367 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P3862618421587970577

namespace A192754

/-- `∑[A022367(n)/2]` -/
def P3862618421587970577.Spec : Prop :=
  ∀ n, P3862618421587970577.a n = (A192754 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3862618421587970577.correct : P3862618421587970577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P3862618421587970577.f1, A192754.P3862618421587970577.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022367, A022367.P15141266762109396165.a, A022095, A022095.P17672997871501638119.a]

end A192754

/-! ## A192754.P5803829819964057296

`∑[A022381(n)/3]`
-/

namespace A192754.P5803829819964057296
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022381 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P5803829819964057296

namespace A192754

/-- `∑[A022381(n)/3]` -/
def P5803829819964057296.Spec : Prop :=
  ∀ n, P5803829819964057296.a n = (A192754 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5803829819964057296.correct : P5803829819964057296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P5803829819964057296.f1, A192754.P5803829819964057296.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022381, A022381.P15408426935880832648.a, A022095, A022095.P17672997871501638119.a]

end A192754

/-! ## A192754.P13524517868560100802

`∑[abs(Δ[A171237(n)])]`
-/

namespace A192754.P13524517868560100802
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171237 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192754.P13524517868560100802

namespace A192754

/-- `∑[abs(Δ[A171237(n)])]` -/
def P13524517868560100802.Spec : Prop :=
  ∀ n, P13524517868560100802.a n = A192754 n

end A192754

/-! ## A192754.P5021845316212285595

`A182415(n+1)-1`
-/

namespace A192754.P5021845316212285595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 (n + 1) - 1

end

end A192754.P5021845316212285595

namespace A192754

/-- `A182415(n+1)-1` -/
def P5021845316212285595.Spec : Prop :=
  ∀ n, P5021845316212285595.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5021845316212285595.correct : P5021845316212285595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P5021845316212285595.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A182415, A182415.P17969464901256259987.a]

end A192754

/-! ## A192754.P14806511551587001170

`A171237(n+1)-2`
-/

namespace A192754.P14806511551587001170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171237 (n + 1) - 2

end

end A192754.P14806511551587001170

namespace A192754

/-- `A171237(n+1)-2` -/
def P14806511551587001170.Spec : Prop :=
  ∀ n, P14806511551587001170.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14806511551587001170.correct : P14806511551587001170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P14806511551587001170.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A171237, A171237.P626281817406296960.a]

end A192754

/-! ## A192754.P16673214601175153401

`A022309(n+2)-4`
-/

namespace A192754.P16673214601175153401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022309 (n + 2) - 4

end

end A192754.P16673214601175153401

namespace A192754

/-- `A022309(n+2)-4` -/
def P16673214601175153401.Spec : Prop :=
  ∀ n, P16673214601175153401.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16673214601175153401.correct : P16673214601175153401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P16673214601175153401.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022309, A022309.P16069793036239963023.a]

end A192754

/-! ## A192754.P10264793626278431604

`A022095(n+2)-5`
-/

namespace A192754.P10264793626278431604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 (n + 2) - 5

end

end A192754.P10264793626278431604

namespace A192754

/-- `A022095(n+2)-5` -/
def P10264793626278431604.Spec : Prop :=
  ∀ n, P10264793626278431604.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10264793626278431604.correct : P10264793626278431604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P10264793626278431604.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022095, A022095.P17672997871501638119.a]

end A192754

/-! ## A192754.P11612645854098559479

`A210677(n+1)+n`
-/

namespace A192754.P11612645854098559479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 (n + 1) + (n : ℤ)

end

end A192754.P11612645854098559479

namespace A192754

/-- `A210677(n+1)+n` -/
def P11612645854098559479.Spec : Prop :=
  ∀ n, P11612645854098559479.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11612645854098559479.correct : P11612645854098559479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P11612645854098559479.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A210677, A210677.P3032730701818167226.a]

end A192754

/-! ## A192754.P7655672910887497696

`A210730(n+1)+1+n`
-/

namespace A192754.P7655672910887497696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 (n + 1) + 1 + (n : ℤ)

end

end A192754.P7655672910887497696

namespace A192754

/-- `A210730(n+1)+1+n` -/
def P7655672910887497696.Spec : Prop :=
  ∀ n, P7655672910887497696.a n = A192754 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7655672910887497696.correct : P7655672910887497696.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192754] [A192754.P7655672910887497696.a, A192754.P675090596489904367.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A210730, A210730.P6473718467525883520.a]

end A192754

/-!
# A192755: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192755, the canonical program `A192755.P4122385044710206674` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192755 has offset 0).

The definition of A192755 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192755.P5066503929208743224

`ogf((x+4x^2)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192755.P5066503929208743224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4] [1, -3, 2, 1, -1] n

end

end A192755.P5066503929208743224

namespace A192755

/-- `ogf((x+4x^2)/(1-3x+2x^2+x^3-x^4))` -/
def P5066503929208743224.Spec : Prop :=
  ∀ n, P5066503929208743224.a n = A192755 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5066503929208743224.correct : P5066503929208743224.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192755, Nat.add_sub_cancel, A192755.P5066503929208743224.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 4] [1, -3, 2, 1, -1] [1] [1, -3, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 4] [1, -2, 0, 1] [1] [1, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192755

/-! ## A192755.P4122385044710206674

`∑[ogf((x+4x^2)/(1-2x+x^3))]`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192755

/-- `∑[ogf((x+4x^2)/(1-2x+x^3))]` -/
def P4122385044710206674.Spec : Prop :=
  ∀ n, P4122385044710206674.a n = A192755 n

theorem P4122385044710206674.correct : P4122385044710206674.Spec := by
  intro n
  simp only [A192755]

end A192755

/-! ## A192755.P8203430717367488267

`∑[5+a(n-2)+a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A192755.P8203430717367488267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  5 + f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P8203430717367488267

namespace A192755

/-- `∑[5+a(n-2)+a(n-1)]` -/
def P8203430717367488267.Spec : Prop :=
  ∀ n, (P8203430717367488267.a n : ℤ) = A192755 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8203430717367488267.correct : P8203430717367488267.Spec := by
  sequence_tactic Tactics.keepers_merged [A192755] [A192755.P8203430717367488267.f1, A192755.P8203430717367488267.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] []

end A192755

/-! ## A192755.P15204528843726598148

`∑[2*a(n-1)-a(n-3)]` with `a(0)=0, a(1)=1, a(2)=6`
-/

namespace A192755.P15204528843726598148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P15204528843726598148

namespace A192755

/-- `∑[2*a(n-1)-a(n-3)]` -/
def P15204528843726598148.Spec : Prop :=
  ∀ n, P15204528843726598148.a n = A192755 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15204528843726598148.correct : P15204528843726598148.Spec := by
  sequence_tactic Tactics.keepers_merged [A192755] [A192755.P15204528843726598148.f1, A192755.P15204528843726598148.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] []

end A192755

/-! ## A192755.P10246940396534294247

`2*a(n-1)+5-a(n-3)` with `a(0)=0, a(1)=1, a(2)=7`
-/

namespace A192755.P10246940396534294247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 7] fun n a =>
  2 * a (n - 1) + (5 - a (n - 3))

end

end A192755.P10246940396534294247

namespace A192755

/-- `2*a(n-1)+5-a(n-3)` -/
def P10246940396534294247.Spec : Prop :=
  ∀ n, P10246940396534294247.a n = A192755 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10246940396534294247.correct : P10246940396534294247.Spec := by
  sequence_tactic Tactics.keepers_merged [A192755] [A192755.P10246940396534294247.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] []

end A192755

/-! ## A192755.P15350278388921333181

`2*a(n-1)-(a(n-3)-5)` with `a(0)=0, a(1)=1, a(2)=7`
-/

namespace A192755.P15350278388921333181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 7] fun n a =>
  2 * a (n - 1) - (a (n - 3) - 5)

end

end A192755.P15350278388921333181

namespace A192755

/-- `2*a(n-1)-(a(n-3)-5)` -/
def P15350278388921333181.Spec : Prop :=
  ∀ n, P15350278388921333181.a n = A192755 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15350278388921333181.correct : P15350278388921333181.Spec := by
  sequence_tactic Tactics.keepers_merged [A192755] [A192755.P15350278388921333181.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] []

end A192755

/-! ## A192755.P7293510042646760708

`∑[A182415(n)-1]`
-/

namespace A192755.P7293510042646760708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P7293510042646760708

namespace A192755

/-- `∑[A182415(n)-1]` -/
def P7293510042646760708.Spec : Prop :=
  ∀ n, P7293510042646760708.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7293510042646760708.correct : P7293510042646760708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P7293510042646760708.f1, A192755.P7293510042646760708.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A182415, A182415.P17969464901256259987.a]

end A192755

/-! ## A192755.P17182203622440570716

`∑[A171237(n)-2]`
-/

namespace A192755.P17182203622440570716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171237 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P17182203622440570716

namespace A192755

/-- `∑[A171237(n)-2]` -/
def P17182203622440570716.Spec : Prop :=
  ∀ n, P17182203622440570716.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17182203622440570716.correct : P17182203622440570716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P17182203622440570716.f1, A192755.P17182203622440570716.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A171237, A171237.P626281817406296960.a]

end A192755

/-! ## A192755.P2270941413969873982

`∑[A210730(n)+n]`
-/

namespace A192755.P2270941413969873982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P2270941413969873982

namespace A192755

/-- `∑[A210730(n)+n]` -/
def P2270941413969873982.Spec : Prop :=
  ∀ n, P2270941413969873982.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2270941413969873982.correct : P2270941413969873982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P2270941413969873982.f1, A192755.P2270941413969873982.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A210730, A210730.P6473718467525883520.a]

end A192755

/-! ## A192755.P3846735956222703974

`∑[A022309(n+1)-4]`
-/

namespace A192755.P3846735956222703974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022309 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P3846735956222703974

namespace A192755

/-- `∑[A022309(n+1)-4]` -/
def P3846735956222703974.Spec : Prop :=
  ∀ n, P3846735956222703974.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3846735956222703974.correct : P3846735956222703974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P3846735956222703974.f1, A192755.P3846735956222703974.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A022309, A022309.P16069793036239963023.a]

end A192755

/-! ## A192755.P9269530592545945849

`∑[A022095(n+1)-5]`
-/

namespace A192755.P9269530592545945849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 (n + 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P9269530592545945849

namespace A192755

/-- `∑[A022095(n+1)-5]` -/
def P9269530592545945849.Spec : Prop :=
  ∀ n, P9269530592545945849.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9269530592545945849.correct : P9269530592545945849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P9269530592545945849.f1, A192755.P9269530592545945849.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A022095, A022095.P17672997871501638119.a]

end A192755

/-! ## A192755.P9213893844005317347

`∑[A210677(n)-1+n]`
-/

namespace A192755.P9213893844005317347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n - 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P9213893844005317347

namespace A192755

/-- `∑[A210677(n)-1+n]` -/
def P9213893844005317347.Spec : Prop :=
  ∀ n, P9213893844005317347.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9213893844005317347.correct : P9213893844005317347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P9213893844005317347.f1, A192755.P9213893844005317347.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A210677, A210677.P3032730701818167226.a]

end A192755

/-! ## A192755.P5703702376510997032

`A192973(n+1)-(n+1)`
-/

namespace A192755.P5703702376510997032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192973 (n + 1) - (n + 1 : ℤ)

end

end A192755.P5703702376510997032

namespace A192755

/-- `A192973(n+1)-(n+1)` -/
def P5703702376510997032.Spec : Prop :=
  ∀ n, P5703702376510997032.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5703702376510997032.correct : P5703702376510997032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P5703702376510997032.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A192973, A192973.P13368377829101834098.a]

end A192755

/-! ## A192755.P17201770076007505165

`A192964(n+2)-3*(n+1)`
-/

namespace A192755.P17201770076007505165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 (n + 2) - (3 * (n + 1) : ℤ)

end

end A192755.P17201770076007505165

namespace A192755

/-- `A192964(n+2)-3*(n+1)` -/
def P17201770076007505165.Spec : Prop :=
  ∀ n, P17201770076007505165.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17201770076007505165.correct : P17201770076007505165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P17201770076007505165.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A192964, A192964.P13304285455171180663.a]

end A192755

/-! ## A192755.P3196199594727228013

`A192965(n+1)+(n+1)*(n-1)`
-/

namespace A192755.P3196199594727228013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192965 (n + 1) + (n + 1 : ℤ) * ((n : ℤ) - 1)

end

end A192755.P3196199594727228013

namespace A192755

/-- `A192965(n+1)+(n+1)*(n-1)` -/
def P3196199594727228013.Spec : Prop :=
  ∀ n, P3196199594727228013.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3196199594727228013.correct : P3196199594727228013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P3196199594727228013.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A192965, A192965.P7180532051949792776.a]

end A192755

/-! ## A192755.P6298783937002627661

`A192753(n)+A065220(n)`
-/

namespace A192755.P6298783937002627661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192753 n + A065220 n

end

end A192755.P6298783937002627661

namespace A192755

/-- `A192753(n)+A065220(n)` -/
def P6298783937002627661.Spec : Prop :=
  ∀ n, P6298783937002627661.a n = A192755 n

end A192755

/-! ## A192755.P15908688626488172820

`A192978(n)-A014283(n)`
-/

namespace A192755.P15908688626488172820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192978 n - A014283 n

end

end A192755.P15908688626488172820

namespace A192755

/-- `A192978(n)-A014283(n)` -/
def P15908688626488172820.Spec : Prop :=
  ∀ n, P15908688626488172820.a n = A192755 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15908688626488172820.correct : P15908688626488172820.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192755] [A192755.P15908688626488172820.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A014283, A014283.P650192608423277431.a, A192978, A192978.P14549414284370388916.a, A000045, A000045.P11838749114346432762.a]

end A192755

/-! ## A192755.P15989496384599499112

`A192756(n)+A000071(n+1)`
-/

namespace A192755.P15989496384599499112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192756 n + A000071 (n + 1)

end

end A192755.P15989496384599499112

namespace A192755

/-- `A192756(n)+A000071(n+1)` -/
def P15989496384599499112.Spec : Prop :=
  ∀ n, P15989496384599499112.a n = A192755 n

end A192755

/-! ## A192755.P11823320515766426659

`A192951(n)+A192954(n)-1`
-/

namespace A192755.P11823320515766426659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 n + (A192954 n - 1)

end

end A192755.P11823320515766426659

namespace A192755

/-- `A192951(n)+A192954(n)-1` -/
def P11823320515766426659.Spec : Prop :=
  ∀ n, P11823320515766426659.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11823320515766426659.correct : P11823320515766426659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P11823320515766426659.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A192951, A192951.P17679009694418664798.a, A192954, A192954.P6151483265708356681.a, A000285, A000285.P4375140302630972773.a]

end A192755

/-! ## A192755.P10678022089960100909

`∑[∑[A022095(n)]-A022095(n)]`
-/

namespace A192755.P10678022089960100909
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A022095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192755.P10678022089960100909

namespace A192755

/-- `∑[∑[A022095(n)]-A022095(n)]` -/
def P10678022089960100909.Spec : Prop :=
  ∀ n, P10678022089960100909.a n = A192755 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10678022089960100909.correct : P10678022089960100909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192755] [A192755.P10678022089960100909.f2, A192755.P10678022089960100909.f1, A192755.P10678022089960100909.a, A192755.P4122385044710206674.f1, A192755.P4122385044710206674.a] [A022095, A022095.P17672997871501638119.a]

end A192755

/-!
# A192756: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192756, the canonical program `A192756.P6899909662621532497` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192756 has offset 0).

The definition of A192756 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192756.P9625340309807753950

`ogf((x+3x^2+x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192756.P9625340309807753950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 1] [1, -3, 2, 1, -1] n

end

end A192756.P9625340309807753950

namespace A192756

/-- `ogf((x+3x^2+x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P9625340309807753950.Spec : Prop :=
  ∀ n, P9625340309807753950.a n = A192756 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9625340309807753950.correct : P9625340309807753950.Spec := by
  sequence_tactic Tactics.keepers_merged [A192756] [A192756.P9625340309807753950.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] []

end A192756

/-! ## A192756.P5035487006487162119

`∑[ogf((x+3x^2+x^3)/(1-2x+x^3))]`
-/

namespace A192756.P5035487006487162119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 1] [1, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192756.P5035487006487162119

namespace A192756

/-- `∑[ogf((x+3x^2+x^3)/(1-2x+x^3))]` -/
def P5035487006487162119.Spec : Prop :=
  ∀ n, P5035487006487162119.a n = A192756 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5035487006487162119.correct : P5035487006487162119.Spec := by
  sequence_tactic Tactics.keepers_merged [A192756] [A192756.P5035487006487162119.f1, A192756.P5035487006487162119.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] []

end A192756

/-! ## A192756.P6870849409060480500

`∑[round(ϕ*(a(n-1)+2))]` with `a(0)=0, a(1)=1`
-/

namespace A192756.P6870849409060480500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (f1 (n - 1) + 2 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192756.P6870849409060480500

namespace A192756

/-- `∑[round(ϕ*(a(n-1)+2))]` -/
def P6870849409060480500.Spec : Prop :=
  ∀ n, P6870849409060480500.a n = A192756 n

end A192756

/-! ## A192756.P13371494049112096954

`∑[ceil(ϕ*(a(n-1)+ϕ))]` with `a(0)=0, a(1)=1`
-/

namespace A192756.P13371494049112096954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  ⌈Real.goldenRatio * ((f1 (n - 1) : ℝ) + Real.goldenRatio)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192756.P13371494049112096954

namespace A192756

/-- `∑[ceil(ϕ*(a(n-1)+ϕ))]` -/
def P13371494049112096954.Spec : Prop :=
  ∀ n, P13371494049112096954.a n = A192756 n

end A192756

/-! ## A192756.P9626287346185296383

`∑[floor(ϕ*(a(n-1)+2))]` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A192756.P9626287346185296383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5] fun n f1 =>
  ⌊Real.goldenRatio * (f1 (n - 1) + 2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192756.P9626287346185296383

namespace A192756

/-- `∑[floor(ϕ*(a(n-1)+2))]` -/
def P9626287346185296383.Spec : Prop :=
  ∀ n, P9626287346185296383.a n = A192756 n

end A192756

/-! ## A192756.P11151559568311124792

`∑[3-round(-(ϕ*a(n-1)))]` with `a(0)=0, a(1)=1`
-/

namespace A192756.P11151559568311124792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  3 - SequenceMachineLib.roundAway (-(Real.goldenRatio * (f1 (n - 1) : ℝ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192756.P11151559568311124792

namespace A192756

/-- `∑[3-round(-(ϕ*a(n-1)))]` -/
def P11151559568311124792.Spec : Prop :=
  ∀ n, P11151559568311124792.a n = A192756 n

end A192756

/-! ## A192756.P6899909662621532497

`∑[a(n-1)+a(n-2)+5]` with `a(0)=0, a(1)=1, a(2)=5`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192756

/-- `∑[a(n-1)+a(n-2)+5]` -/
def P6899909662621532497.Spec : Prop :=
  ∀ n, (P6899909662621532497.a n : ℤ) = A192756 n

theorem P6899909662621532497.correct : P6899909662621532497.Spec := by
  intro n
  simp only [A192756]

end A192756

/-! ## A192756.P17158602464381051943

`∑[2*a(n-1)-a(n-3)]` with `a(0)=0, a(1)=1, a(2)=5, a(3)=11`
-/

namespace A192756.P17158602464381051943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 11] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192756.P17158602464381051943

namespace A192756

/-- `∑[2*a(n-1)-a(n-3)]` -/
def P17158602464381051943.Spec : Prop :=
  ∀ n, P17158602464381051943.a n = A192756 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17158602464381051943.correct : P17158602464381051943.Spec := by
  sequence_tactic Tactics.keepers_merged [A192756] [A192756.P17158602464381051943.f1, A192756.P17158602464381051943.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] []

end A192756

/-! ## A192756.P7886327354637052016

`∑[A168193(n)]-n`
-/

namespace A192756.P7886327354637052016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168193 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192756.P7886327354637052016

namespace A192756

/-- `∑[A168193(n)]-n` -/
def P7886327354637052016.Spec : Prop :=
  ∀ n, P7886327354637052016.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7886327354637052016.correct : P7886327354637052016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P7886327354637052016.f1, A192756.P7886327354637052016.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A168193, A168193.P10033512296613066054.a]

end A192756

/-! ## A192756.P9131562468359867063

`2*A001891(n)-n`
-/

namespace A192756.P9131562468359867063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001891 n - (n : ℤ)

end

end A192756.P9131562468359867063

namespace A192756

/-- `2*A001891(n)-n` -/
def P9131562468359867063.Spec : Prop :=
  ∀ n, P9131562468359867063.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9131562468359867063.correct : P9131562468359867063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P9131562468359867063.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A001891, A001891.P1203612219658713837.a]

end A192756

/-! ## A192756.P4009549198388094425

`∑[A154691(n)-2]+1`
-/

namespace A192756.P4009549198388094425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154691 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192756.P4009549198388094425

namespace A192756

/-- `∑[A154691(n)-2]+1` -/
def P4009549198388094425.Spec : Prop :=
  ∀ n, P4009549198388094425.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4009549198388094425.correct : P4009549198388094425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P4009549198388094425.f1, A192756.P4009549198388094425.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A154691, A154691.P6142259610213504236.a]

end A192756

/-! ## A192756.P10206174735898846461

`∑[2*A001911(n)]-n`
-/

namespace A192756.P10206174735898846461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001911 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A192756.P10206174735898846461

namespace A192756

/-- `∑[2*A001911(n)]-n` -/
def P10206174735898846461.Spec : Prop :=
  ∀ n, P10206174735898846461.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10206174735898846461.correct : P10206174735898846461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P10206174735898846461.f1, A192756.P10206174735898846461.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A001911, A001911.P2299546665043418976.a, A000045, A000045.P11838749114346432762.a]

end A192756

/-! ## A192756.P13208897489083731870

`n²+A192961(n)-n`
-/

namespace A192756.P13208897489083731870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A192961 n - (n : ℤ))

end

end A192756.P13208897489083731870

namespace A192756

/-- `n²+A192961(n)-n` -/
def P13208897489083731870.Spec : Prop :=
  ∀ n, P13208897489083731870.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13208897489083731870.correct : P13208897489083731870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P13208897489083731870.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A192961, A192961.P7004515102547489021.a, A000045, A000045.P11838749114346432762.a]

end A192756

/-! ## A192756.P12874652833669056227

`A192748(n+2)-Δ[n²]`
-/

namespace A192756.P12874652833669056227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192748 (n + 2) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A192756.P12874652833669056227

namespace A192756

/-- `A192748(n+2)-Δ[n²]` -/
def P12874652833669056227.Spec : Prop :=
  ∀ n, P12874652833669056227.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12874652833669056227.correct : P12874652833669056227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P12874652833669056227.f1, A192756.P12874652833669056227.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A192748, A192748.P11805300464972404301.f1, A192748.P11805300464972404301.a]

end A192756

/-! ## A192756.P12654288044938291749

`∑[∑[A019274(n+1)]]+n²`
-/

namespace A192756.P12654288044938291749
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A192756.P12654288044938291749

namespace A192756

/-- `∑[∑[A019274(n+1)]]+n²` -/
def P12654288044938291749.Spec : Prop :=
  ∀ n, P12654288044938291749.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12654288044938291749.correct : P12654288044938291749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P12654288044938291749.f2, A192756.P12654288044938291749.f1, A192756.P12654288044938291749.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A019274, A019274.P14139806031149399444.a]

end A192756

/-! ## A192756.P11828230575758004584

`A192960(n+1)-3*(n+1)`
-/

namespace A192756.P11828230575758004584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192960 (n + 1) - (3 * (n + 1) : ℤ)

end

end A192756.P11828230575758004584

namespace A192756

/-- `A192960(n+1)-3*(n+1)` -/
def P11828230575758004584.Spec : Prop :=
  ∀ n, P11828230575758004584.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11828230575758004584.correct : P11828230575758004584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P11828230575758004584.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A192960, A192960.P12818881350754432385.a]

end A192756

/-! ## A192756.P8860102755163950829

`∑[2*A000045(n+3)-5]+1`
-/

namespace A192756.P8860102755163950829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 3) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A192756.P8860102755163950829

namespace A192756

/-- `∑[2*A000045(n+3)-5]+1` -/
def P8860102755163950829.Spec : Prop :=
  ∀ n, P8860102755163950829.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8860102755163950829.correct : P8860102755163950829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P8860102755163950829.f1, A192756.P8860102755163950829.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A000045, A000045.P11838749114346432762.a]

end A192756

/-! ## A192756.P5798171706908542300

`2*A000045(n+5)-5*(n+2)`
-/

namespace A192756.P5798171706908542300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 5) - (5 * (n + 2) : ℤ)

end

end A192756.P5798171706908542300

namespace A192756

/-- `2*A000045(n+5)-5*(n+2)` -/
def P5798171706908542300.Spec : Prop :=
  ∀ n, P5798171706908542300.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5798171706908542300.correct : P5798171706908542300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P5798171706908542300.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A000045, A000045.P11838749114346432762.a]

end A192756

/-! ## A192756.P14206292246937975277

`A192751(n)+A065220(n)`
-/

namespace A192756.P14206292246937975277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192751 n + A065220 n

end

end A192756.P14206292246937975277

namespace A192756

/-- `A192751(n)+A065220(n)` -/
def P14206292246937975277.Spec : Prop :=
  ∀ n, P14206292246937975277.a n = A192756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14206292246937975277.correct : P14206292246937975277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192756] [A192756.P14206292246937975277.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A065220, A065220.P6653459094866898540.a, A192751, A192751.P18364548189008274517.a, A000045, A000045.P11838749114346432762.a]

end A192756

/-! ## A192756.P11644361971339240708

`A192963(n)-A014283(n)`
-/

namespace A192756.P11644361971339240708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192963 n - A014283 n

end

end A192756.P11644361971339240708

namespace A192756

/-- `A192963(n)-A014283(n)` -/
def P11644361971339240708.Spec : Prop :=
  ∀ n, P11644361971339240708.a n = A192756 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11644361971339240708.correct : P11644361971339240708.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192756] [A192756.P11644361971339240708.a, A192756.P6899909662621532497.f1, A192756.P6899909662621532497.a] [A014283, A014283.P650192608423277431.a, A192963, A192963.P4649034701834742543.a, A000045, A000045.P11838749114346432762.a]

end A192756

/-!
# A192757: Constant term of the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192757, the canonical program `A192757.P10346380195433472354` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192757 has offset 0).

The definition of A192757 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192757.P10346380195433472354

`Δ[A023611(n)]-A014675(n)-a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A192757

/-- `Δ[A023611(n)]-A014675(n)-a(n-1)` -/
def P10346380195433472354.Spec : Prop :=
  ∀ n, P10346380195433472354.a n = A192757 n

theorem P10346380195433472354.correct : P10346380195433472354.Spec := by
  intro n
  simp only [A192757]

end A192757

/-! ## A192757.P11829977872470452119

`A023611(n)+A023611(n)-A023653(n+1)`
-/

namespace A192757.P11829977872470452119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023611 n + (A023611 n - A023653 (n + 1))

end

end A192757.P11829977872470452119

namespace A192757

/-- `A023611(n)+A023611(n)-A023653(n+1)` -/
def P11829977872470452119.Spec : Prop :=
  ∀ n, P11829977872470452119.a n = A192757 n

end A192757

/-! ## A192757.P15898958377904006019

`Δ[A023653(n+1)-A023611(n)]`
-/

namespace A192757.P15898958377904006019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023653 (n + 1) - A023611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192757.P15898958377904006019

namespace A192757

/-- `Δ[A023653(n+1)-A023611(n)]` -/
def P15898958377904006019.Spec : Prop :=
  ∀ n, P15898958377904006019.a n = A192757 n

end A192757

/-! ## A192757.P2184570044588406308

`Δ[A023611(n+1)-A000201(n+2)-A023611(n)]`
-/

namespace A192757.P2184570044588406308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023611 (n + 1) - A000201 (n + 2) - A023611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192757.P2184570044588406308

namespace A192757

/-- `Δ[A023611(n+1)-A000201(n+2)-A023611(n)]` -/
def P2184570044588406308.Spec : Prop :=
  ∀ n, P2184570044588406308.a n = A192757 n

end A192757

/-! ## A192757.P1740448644357534966

`Δ[A023621(n+1)-A023653(n+1)]`
-/

namespace A192757.P1740448644357534966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023621 (n + 1) - A023653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192757.P1740448644357534966

namespace A192757

/-- `Δ[A023621(n+1)-A023653(n+1)]` -/
def P1740448644357534966.Spec : Prop :=
  ∀ n, P1740448644357534966.a n = A192757 n

end A192757

/-! ## A192757.P7086439280452186008

`Δ[(A023621(n+1)-A023611(n))/2]`
-/

namespace A192757.P7086439280452186008
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023621 (n + 1) - A023611 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192757.P7086439280452186008

namespace A192757

/-- `Δ[(A023621(n+1)-A023611(n))/2]` -/
def P7086439280452186008.Spec : Prop :=
  ∀ n, P7086439280452186008.a n = (A192757 n : ℚ)

end A192757

/-!
# A192758: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192758, the canonical program `A192758.P14548166972359364836` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192758 has offset 1).

The definition of A192758 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192758.P3172701319114763717

`ogf(x/(1-2x+x^3-x^4+2x^5-x^7))`
-/

namespace A192758.P3172701319114763717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -2, 0, 1, -1, 2, 0, -1] n

end

end A192758.P3172701319114763717

namespace A192758

/-- `ogf(x/(1-2x+x^3-x^4+2x^5-x^7))` -/
def P3172701319114763717.Spec : Prop :=
  ∀ n, P3172701319114763717.a n = A192758 (n + 1)

end A192758

/-! ## A192758.P14548166972359364836

`ceil(a(n-1)+a(n-2)+n/4)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192758

/-- `ceil(a(n-1)+a(n-2)+n/4)` -/
def P14548166972359364836.Spec : Prop :=
  ∀ n, P14548166972359364836.a n = A192758 (n + 1)

theorem P14548166972359364836.correct : P14548166972359364836.Spec := by
  intro n
  simp only [A192758, Nat.add_sub_cancel]

end A192758

/-! ## A192758.P9155832577321181122

`∑[floor(A293411(n)/2)]`
-/

namespace A192758.P9155832577321181122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A293411 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192758.P9155832577321181122

namespace A192758

/-- `∑[floor(A293411(n)/2)]` -/
def P9155832577321181122.Spec : Prop :=
  ∀ n, P9155832577321181122.a n = A192758 (n + 1)

end A192758

/-! ## A192758.P146458369839861295

`∑[round(∑[A000032(n)/5])]`
-/

namespace A192758.P146458369839861295
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 n : ℚ) / 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192758.P146458369839861295

namespace A192758

/-- `∑[round(∑[A000032(n)/5])]` -/
def P146458369839861295.Spec : Prop :=
  ∀ n, P146458369839861295.a n = A192758 (n + 1)

end A192758

/-! ## A192758.P5718353564511687415

`∑[A000045(n)+a(n-4)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A192758.P5718353564511687415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 2] fun n f1 =>
  A000045 n + f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192758.P5718353564511687415

namespace A192758

/-- `∑[A000045(n)+a(n-4)]` -/
def P5718353564511687415.Spec : Prop :=
  ∀ n, P5718353564511687415.a n = A192758 (n + 1)

end A192758

/-! ## A192758.P9737869450320906344

`A097083(n+1)-A008621(n)`
-/

namespace A192758.P9737869450320906344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097083 (n + 1) - A008621 n

end

end A192758.P9737869450320906344

namespace A192758

/-- `A097083(n+1)-A008621(n)` -/
def P9737869450320906344.Spec : Prop :=
  ∀ n, P9737869450320906344.a n = A192758 (n + 1)

end A192758

/-! ## A192758.P851900358044990338

`A080239(n+2)-A002265(n+5)`
-/

namespace A192758.P851900358044990338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080239 (n + 2) - A002265 (n + 5)

end

end A192758.P851900358044990338

namespace A192758

/-- `A080239(n+2)-A002265(n+5)` -/
def P851900358044990338.Spec : Prop :=
  ∀ n, P851900358044990338.a n = A192758 (n + 1)

end A192758

/-! ## A192758.P18387325337823122036

`A020695(n)-(A008619(A008619(n))+A006498(n))`
-/

namespace A192758.P18387325337823122036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - (A008619 (A008619 n).toNat + A006498 n)

end

end A192758.P18387325337823122036

namespace A192758

/-- `A020695(n)-(A008619(A008619(n))+A006498(n))` -/
def P18387325337823122036.Spec : Prop :=
  ∀ n, P18387325337823122036.a n = A192758 (n + 1)

end A192758

/-! ## A192758.P13648189364054614256

`∑[round(ceil(∑[ϕ^n])/5)]`
-/

namespace A192758.P13648189364054614256
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((⌈∑ j ∈ Finset.range (n + 1), f2 j⌉ : ℚ) / 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192758.P13648189364054614256

namespace A192758

/-- `∑[round(ceil(∑[ϕ^n])/5)]` -/
def P13648189364054614256.Spec : Prop :=
  ∀ n, P13648189364054614256.a n = A192758 (n + 1)

end A192758

/-! ## A192758.P10620600119019569831

`floor(A000032(n+4)/5)-∑[char[4*n]]`
-/

namespace A192758.P10620600119019569831
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000032 (n + 4) : ℚ) / 5⌋ - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A192758.P10620600119019569831

namespace A192758

/-- `floor(A000032(n+4)/5)-∑[char[4*n]]` -/
def P10620600119019569831.Spec : Prop :=
  ∀ n, P10620600119019569831.a n = A192758 (n + 1)

end A192758

/-!
# A192759: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192759, the canonical program `A192759.P1638705020545309869` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192759 has offset 0).

The definition of A192759 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192759.P6255909162056430559

`ogf(x/(1-2x+x^3-x^5+2x^6-x^8))`
-/

namespace A192759.P6255909162056430559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -2, 0, 1, 0, -1, 2, 0, -1] n

end

end A192759.P6255909162056430559

namespace A192759

/-- `ogf(x/(1-2x+x^3-x^5+2x^6-x^8))` -/
def P6255909162056430559.Spec : Prop :=
  ∀ n, P6255909162056430559.a n = A192759 n

end A192759

/-! ## A192759.P1638705020545309869

`ceil(a(n-1)+a(n-2)+n/5)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192759

/-- `ceil(a(n-1)+a(n-2)+n/5)` -/
def P1638705020545309869.Spec : Prop :=
  ∀ n, P1638705020545309869.a n = A192759 n

theorem P1638705020545309869.correct : P1638705020545309869.Spec := by
  intro n
  simp only [A192759]

end A192759

/-! ## A192759.P16272763564879994299

`∑[round(Δ[A020695(n)/(4-ϕ)])]`
-/

namespace A192759.P16272763564879994299
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A020695 n : ℝ) / (4 - Real.goldenRatio)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192759.P16272763564879994299

namespace A192759

/-- `∑[round(Δ[A020695(n)/(4-ϕ)])]` -/
def P16272763564879994299.Spec : Prop :=
  ∀ n, P16272763564879994299.a n = A192759 n

end A192759

/-! ## A192759.P15410074793386439832

`∑[round(A000285(n+2)/11)]`
-/

namespace A192759.P15410074793386439832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000285 (n + 2) : ℚ) / 11)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192759.P15410074793386439832

namespace A192759

/-- `∑[round(A000285(n+2)/11)]` -/
def P15410074793386439832.Spec : Prop :=
  ∀ n, P15410074793386439832.a n = A192759 n

end A192759

/-! ## A192759.P1808486197177711130

`∑[round(Δ[A022308(n+3)/11])]`
-/

namespace A192759.P1808486197177711130
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022308 (n + 3) : ℚ) / 11

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192759.P1808486197177711130

namespace A192759

/-- `∑[round(Δ[A022308(n+3)/11])]` -/
def P1808486197177711130.Spec : Prop :=
  ∀ n, P1808486197177711130.a n = A192759 n

end A192759

/-! ## A192759.P13627135654920965329

`∑[round(Δ[A104449(n+4)/11])]`
-/

namespace A192759.P13627135654920965329
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104449 (n + 4) : ℚ) / 11

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192759.P13627135654920965329

namespace A192759

/-- `∑[round(Δ[A104449(n+4)/11])]` -/
def P13627135654920965329.Spec : Prop :=
  ∀ n, P13627135654920965329.a n = A192759 n

end A192759

/-!
# A192760: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192760, the canonical program `A192760.P1234874715477310428` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192760 has offset 0).

The definition of A192760 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192760.P1234874715477310428

`2*A000045(n+3)-n-4`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A192760

/-- `2*A000045(n+3)-n-4` -/
def P1234874715477310428.Spec : Prop :=
  ∀ n, P1234874715477310428.a n = A192760 n

theorem P1234874715477310428.correct : P1234874715477310428.Spec := by
  intro n
  simp only [A192760]

end A192760

/-! ## A192760.P3096389450180464641

`∑[ceil(ϕ*a(n-1))]` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A192760.P3096389450180464641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n f1 =>
  ⌈Real.goldenRatio * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192760.P3096389450180464641

namespace A192760

/-- `∑[ceil(ϕ*a(n-1))]` -/
def P3096389450180464641.Spec : Prop :=
  ∀ n, P3096389450180464641.a n = A192760 n

end A192760

/-! ## A192760.P5475092849021685131

`ogf((x+x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192760.P5475092849021685131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, -1] [1, -3, 2, 1, -1] n

end

end A192760.P5475092849021685131

namespace A192760

/-- `ogf((x+x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P5475092849021685131.Spec : Prop :=
  ∀ n, P5475092849021685131.a n = A192760 n

end A192760

/-! ## A192760.P18076763364878559122

`floor((n+2)/ϕ+ϕ*a(n-1))` with `a(0)=0`
-/

namespace A192760.P18076763364878559122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(n + 2 : ℝ) / Real.goldenRatio + Real.goldenRatio * (a (n - 1) : ℝ)⌋

end

end A192760.P18076763364878559122

namespace A192760

/-- `floor((n+2)/ϕ+ϕ*a(n-1))` -/
def P18076763364878559122.Spec : Prop :=
  ∀ n, P18076763364878559122.a n = A192760 n

end A192760

/-! ## A192760.P17355774611942595853

`∑[a(n-1)+a(n-2)+1]` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A192760.P17355774611942595853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192760.P17355774611942595853

namespace A192760

/-- `∑[a(n-1)+a(n-2)+1]` -/
def P17355774611942595853.Spec : Prop :=
  ∀ n, (P17355774611942595853.a n : ℤ) = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17355774611942595853.correct : P17355774611942595853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P17355774611942595853.f1, A192760.P17355774611942595853.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a]

end A192760

/-! ## A192760.P297090327305535357

`n+1+a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192760.P297090327305535357
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  n + 1 + (a (n - 1) + a (n - 2))

end

end A192760.P297090327305535357

namespace A192760

/-- `n+1+a(n-1)+a(n-2)` -/
def P297090327305535357.Spec : Prop :=
  ∀ n, (P297090327305535357.a n : ℤ) = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P297090327305535357.correct : P297090327305535357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P297090327305535357.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a]

end A192760

/-! ## A192760.P12526264698808681242

`1-(a(n-3)-2*a(n-1))` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A192760.P12526264698808681242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  1 - (a (n - 3) - 2 * a (n - 1))

end

end A192760.P12526264698808681242

namespace A192760

/-- `1-(a(n-3)-2*a(n-1))` -/
def P12526264698808681242.Spec : Prop :=
  ∀ n, P12526264698808681242.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12526264698808681242.correct : P12526264698808681242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P12526264698808681242.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a]

end A192760

/-! ## A192760.P3304665472076381706

`n-∑[a(n-1)-(2-a(n-2))]` with `a(0)=0, a(1)=0`
-/

namespace A192760.P3304665472076381706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192760.P3304665472076381706

namespace A192760

/-- `n-∑[a(n-1)-(2-a(n-2))]` -/
def P3304665472076381706.Spec : Prop :=
  ∀ n, P3304665472076381706.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3304665472076381706.correct : P3304665472076381706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P3304665472076381706.f1, A192760.P3304665472076381706.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a]

end A192760

/-! ## A192760.P4813290137476471252

`1-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A192760.P4813290137476471252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  1 - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A192760.P4813290137476471252

namespace A192760

/-- `1-(a(n-3)-a(n-1)-a(n-1))` -/
def P4813290137476471252.Spec : Prop :=
  ∀ n, P4813290137476471252.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4813290137476471252.correct : P4813290137476471252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P4813290137476471252.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a]

end A192760

/-! ## A192760.P13143021128266621122

`A168193(n)-n`
-/

namespace A192760.P13143021128266621122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168193 n - (n : ℤ)

end

end A192760.P13143021128266621122

namespace A192760

/-- `A168193(n)-n` -/
def P13143021128266621122.Spec : Prop :=
  ∀ n, P13143021128266621122.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13143021128266621122.correct : P13143021128266621122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P13143021128266621122.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a, A168193, A168193.P10033512296613066054.a]

end A192760

/-! ## A192760.P17153641230806809931

`∑[A001595(n)]-1`
-/

namespace A192760.P17153641230806809931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A192760.P17153641230806809931

namespace A192760

/-- `∑[A001595(n)]-1` -/
def P17153641230806809931.Spec : Prop :=
  ∀ n, P17153641230806809931.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17153641230806809931.correct : P17153641230806809931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P17153641230806809931.f1, A192760.P17153641230806809931.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a, A001595, A001595.P7415644279485961533.a]

end A192760

/-! ## A192760.P5778455182172364282

`A104161(n+1)-1`
-/

namespace A192760.P5778455182172364282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104161 (n + 1) - 1

end

end A192760.P5778455182172364282

namespace A192760

/-- `A104161(n+1)-1` -/
def P5778455182172364282.Spec : Prop :=
  ∀ n, P5778455182172364282.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5778455182172364282.correct : P5778455182172364282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P5778455182172364282.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a, A104161, A104161.P5632195011433953415.a]

end A192760

/-! ## A192760.P836716950245509630

`A131269(n+1)-2`
-/

namespace A192760.P836716950245509630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131269 (n + 1) - 2

end

end A192760.P836716950245509630

namespace A192760

/-- `A131269(n+1)-2` -/
def P836716950245509630.Spec : Prop :=
  ∀ n, P836716950245509630.a n = A192760 n

end A192760

/-! ## A192760.P12988058916100648236

`A154691(n)-(n+1)`
-/

namespace A192760.P12988058916100648236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154691 n - (n + 1 : ℤ)

end

end A192760.P12988058916100648236

namespace A192760

/-- `A154691(n)-(n+1)` -/
def P12988058916100648236.Spec : Prop :=
  ∀ n, P12988058916100648236.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12988058916100648236.correct : P12988058916100648236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P12988058916100648236.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a, A154691, A154691.P6142259610213504236.a]

end A192760

/-! ## A192760.P4203345477295096474

`2*A001911(n)-n`
-/

namespace A192760.P4203345477295096474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001911 n - (n : ℤ)

end

end A192760.P4203345477295096474

namespace A192760

/-- `2*A001911(n)-n` -/
def P4203345477295096474.Spec : Prop :=
  ∀ n, P4203345477295096474.a n = A192760 n

/-- Found by the tactic `unfold_references`. -/
theorem P4203345477295096474.correct : P4203345477295096474.Spec := by
  intro n
  simp only [A192760, Nat.add_sub_cancel, A192760.P4203345477295096474.a, A192760.P1234874715477310428.a, A000045, A000045.P11838749114346432762.a, A001911, A001911.P2299546665043418976.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192760

/-! ## A192760.P3556651605828258413

`∑[∑[A006355(n)]]-1`
-/

namespace A192760.P3556651605828258413
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A192760.P3556651605828258413

namespace A192760

/-- `∑[∑[A006355(n)]]-1` -/
def P3556651605828258413.Spec : Prop :=
  ∀ n, P3556651605828258413.a n = A192760 n

end A192760

/-! ## A192760.P16011995426570723673

`∑[A128588(n+1)-1]`
-/

namespace A192760.P16011995426570723673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128588 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192760.P16011995426570723673

namespace A192760

/-- `∑[A128588(n+1)-1]` -/
def P16011995426570723673.Spec : Prop :=
  ∀ n, P16011995426570723673.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16011995426570723673.correct : P16011995426570723673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P16011995426570723673.f1, A192760.P16011995426570723673.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a, A128588, A128588.P3651552534347073619.a]

end A192760

/-! ## A192760.P18322041282342576859

`∑[A019274(n+1)]+n`
-/

namespace A192760.P18322041282342576859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A192760.P18322041282342576859

namespace A192760

/-- `∑[A019274(n+1)]+n` -/
def P18322041282342576859.Spec : Prop :=
  ∀ n, P18322041282342576859.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18322041282342576859.correct : P18322041282342576859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P18322041282342576859.f1, A192760.P18322041282342576859.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a, A019274, A019274.P14139806031149399444.a]

end A192760

/-! ## A192760.P3800769303854461522

`A001595(n+2)-(n+3)`
-/

namespace A192760.P3800769303854461522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 (n + 2) - (n + 3 : ℤ)

end

end A192760.P3800769303854461522

namespace A192760

/-- `A001595(n+2)-(n+3)` -/
def P3800769303854461522.Spec : Prop :=
  ∀ n, P3800769303854461522.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3800769303854461522.correct : P3800769303854461522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P3800769303854461522.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a, A001595, A001595.P7415644279485961533.a]

end A192760

/-! ## A192760.P16698556359000501483

`A019274(n+3)-(n+2)`
-/

namespace A192760.P16698556359000501483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 3) - (n + 2 : ℤ)

end

end A192760.P16698556359000501483

namespace A192760

/-- `A019274(n+3)-(n+2)` -/
def P16698556359000501483.Spec : Prop :=
  ∀ n, P16698556359000501483.a n = A192760 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16698556359000501483.correct : P16698556359000501483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192760] [A192760.P16698556359000501483.a, A192760.P1234874715477310428.a] [A000045, A000045.P11838749114346432762.a, A019274, A019274.P14139806031149399444.a]

end A192760

/-!
# A192761: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192761, the canonical program `A192761.P3688288370924065045` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192761 has offset 0).

The definition of A192761 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192761.P11978193609225171835

`ogf((x+2x^2-2x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192761.P11978193609225171835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, -2] [1, -3, 2, 1, -1] n

end

end A192761.P11978193609225171835

namespace A192761

/-- `ogf((x+2x^2-2x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P11978193609225171835.Spec : Prop :=
  ∀ n, P11978193609225171835.a n = A192761 n

/-- Found by the tactic `generating_function`. -/
theorem P11978193609225171835.correct : P11978193609225171835.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192761, Nat.add_sub_cancel, A192761.P11978193609225171835.a, A192761.P3688288370924065045.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192761

/-! ## A192761.P3688288370924065045

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=11`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192761

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P3688288370924065045.Spec : Prop :=
  ∀ n, P3688288370924065045.a n = A192761 n

theorem P3688288370924065045.correct : P3688288370924065045.Spec := by
  intro n
  simp only [A192761]

end A192761

/-! ## A192761.P16563502021975776916

`∑[a(n-1)+a(n-2)+1]` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A192761.P16563502021975776916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192761.P16563502021975776916

namespace A192761

/-- `∑[a(n-1)+a(n-2)+1]` -/
def P16563502021975776916.Spec : Prop :=
  ∀ n, (P16563502021975776916.a n : ℤ) = A192761 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16563502021975776916.correct : P16563502021975776916.Spec := by
  sequence_tactic Tactics.keepers_merged [A192761] [A192761.P16563502021975776916.f1, A192761.P16563502021975776916.a, A192761.P3688288370924065045.a] []

end A192761

/-! ## A192761.P8151085575409936413

`2+a(n-1)+a(n-2)+n` with `a(0)=0, a(1)=1`
-/

namespace A192761.P8151085575409936413
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 + (a (n - 1) + a (n - 2)) + n

end

end A192761.P8151085575409936413

namespace A192761

/-- `2+a(n-1)+a(n-2)+n` -/
def P8151085575409936413.Spec : Prop :=
  ∀ n, (P8151085575409936413.a n : ℤ) = A192761 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8151085575409936413.correct : P8151085575409936413.Spec := by
  sequence_tactic Tactics.keepers_merged [A192761] [A192761.P8151085575409936413.a, A192761.P3688288370924065045.a] []

end A192761

/-! ## A192761.P1756119899770522300

`∑[3-(2%n-a(n-1)-a(n-2))]` with `a(0)=0, a(1)=1`
-/

namespace A192761.P1756119899770522300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  3 - (((2 % n : ℕ) : ℤ) - f1 (n - 1) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192761.P1756119899770522300

namespace A192761

/-- `∑[3-(2%n-a(n-1)-a(n-2))]` -/
def P1756119899770522300.Spec : Prop :=
  ∀ n, P1756119899770522300.a n = A192761 n

end A192761

/-! ## A192761.P12492809045866053487

`1-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A192761.P12492809045866053487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5] fun n a =>
  1 - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A192761.P12492809045866053487

namespace A192761

/-- `1-(a(n-3)-a(n-1)-a(n-1))` -/
def P12492809045866053487.Spec : Prop :=
  ∀ n, P12492809045866053487.a n = A192761 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12492809045866053487.correct : P12492809045866053487.Spec := by
  sequence_tactic Tactics.keepers_merged [A192761] [A192761.P12492809045866053487.a, A192761.P3688288370924065045.a] []

end A192761

/-! ## A192761.P4905077323428253328

`A192969(n)-1`
-/

namespace A192761.P4905077323428253328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n - 1

end

end A192761.P4905077323428253328

namespace A192761

/-- `A192969(n)-1` -/
def P4905077323428253328.Spec : Prop :=
  ∀ n, P4905077323428253328.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4905077323428253328.correct : P4905077323428253328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P4905077323428253328.a, A192761.P3688288370924065045.a] [A192969, A192969.P7873228549813334430.a]

end A192761

/-! ## A192761.P13164842166162596599

`A192979(n)-1+n`
-/

namespace A192761.P13164842166162596599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 n - 1 + (n : ℤ)

end

end A192761.P13164842166162596599

namespace A192761

/-- `A192979(n)-1+n` -/
def P13164842166162596599.Spec : Prop :=
  ∀ n, P13164842166162596599.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13164842166162596599.correct : P13164842166162596599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P13164842166162596599.a, A192761.P3688288370924065045.a] [A192979, A192979.P5333389634435802646.a]

end A192761

/-! ## A192761.P52683925335135067

`∑[A013655(n)-1]-2`
-/

namespace A192761.P52683925335135067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A192761.P52683925335135067

namespace A192761

/-- `∑[A013655(n)-1]-2` -/
def P52683925335135067.Spec : Prop :=
  ∀ n, P52683925335135067.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P52683925335135067.correct : P52683925335135067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P52683925335135067.f1, A192761.P52683925335135067.a, A192761.P3688288370924065045.a] [A013655, A013655.P8111097168935384148.a]

end A192761

/-! ## A192761.P5788676241848265660

`A013915(n+2)-(2*n+7)`
-/

namespace A192761.P5788676241848265660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013915 (n + 2) - (2 * n + 7 : ℤ)

end

end A192761.P5788676241848265660

namespace A192761

/-- `A013915(n+2)-(2*n+7)` -/
def P5788676241848265660.Spec : Prop :=
  ∀ n, P5788676241848265660.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5788676241848265660.correct : P5788676241848265660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P5788676241848265660.a, A192761.P3688288370924065045.a] [A013915, A013915.P5526775988631183026.a, A013655, A013655.P8111097168935384148.a]

end A192761

/-! ## A192761.P2944791629474283296

`A210730(n)+A000045(n)`
-/

namespace A192761.P2944791629474283296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A000045 n

end

end A192761.P2944791629474283296

namespace A192761

/-- `A210730(n)+A000045(n)` -/
def P2944791629474283296.Spec : Prop :=
  ∀ n, P2944791629474283296.a n = A192761 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2944791629474283296.correct : P2944791629474283296.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192761] [A192761.P2944791629474283296.a, A192761.P3688288370924065045.a] [A000045, A000045.P11838749114346432762.a, A210730, A210730.P6473718467525883520.a]

end A192761

/-! ## A192761.P3369118006446687253

`A192979(n)+A023443(n)`
-/

namespace A192761.P3369118006446687253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 n + A023443 n

end

end A192761.P3369118006446687253

namespace A192761

/-- `A192979(n)+A023443(n)` -/
def P3369118006446687253.Spec : Prop :=
  ∀ n, P3369118006446687253.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3369118006446687253.correct : P3369118006446687253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P3369118006446687253.a, A192761.P3688288370924065045.a] [A023443, A023443.P2966051066474347068.a, A192979, A192979.P5333389634435802646.a]

end A192761

/-! ## A192761.P17811264390723480465

`A001891(n)-A065220(n)`
-/

namespace A192761.P17811264390723480465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n - A065220 n

end

end A192761.P17811264390723480465

namespace A192761

/-- `A001891(n)-A065220(n)` -/
def P17811264390723480465.Spec : Prop :=
  ∀ n, P17811264390723480465.a n = A192761 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17811264390723480465.correct : P17811264390723480465.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192761] [A192761.P17811264390723480465.a, A192761.P3688288370924065045.a] [A001891, A001891.P1203612219658713837.a, A065220, A065220.P6653459094866898540.a, A000045, A000045.P11838749114346432762.a]

end A192761

/-! ## A192761.P3289998453600034541

`A192979(n)-A024000(n)`
-/

namespace A192761.P3289998453600034541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 n - A024000 n

end

end A192761.P3289998453600034541

namespace A192761

/-- `A192979(n)-A024000(n)` -/
def P3289998453600034541.Spec : Prop :=
  ∀ n, P3289998453600034541.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3289998453600034541.correct : P3289998453600034541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P3289998453600034541.a, A192761.P3688288370924065045.a] [A024000, A024000.P8748414335487061084.a, A192979, A192979.P5333389634435802646.a]

end A192761

/-! ## A192761.P9575460801111114251

`A210678(n)-A212804(n)`
-/

namespace A192761.P9575460801111114251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 n - A212804 n

end

end A192761.P9575460801111114251

namespace A192761

/-- `A210678(n)-A212804(n)` -/
def P9575460801111114251.Spec : Prop :=
  ∀ n, P9575460801111114251.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9575460801111114251.correct : P9575460801111114251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P9575460801111114251.a, A192761.P3688288370924065045.a] [A210678, A210678.P13397637260736914319.a, A212804, A212804.P11720252403142705008.a]

end A192761

/-! ## A192761.P17544226514649848648

`A019274(n+1)+A001924(n)`
-/

namespace A192761.P17544226514649848648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 1) + A001924 n

end

end A192761.P17544226514649848648

namespace A192761

/-- `A019274(n+1)+A001924(n)` -/
def P17544226514649848648.Spec : Prop :=
  ∀ n, P17544226514649848648.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17544226514649848648.correct : P17544226514649848648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P17544226514649848648.a, A192761.P3688288370924065045.a] [A001924, A001924.P6748893244149044388.a, A019274, A019274.P14139806031149399444.a]

end A192761

/-! ## A192761.P6756747311694017640

`A192760(n)+A000071(n+1)`
-/

namespace A192761.P6756747311694017640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192760 n + A000071 (n + 1)

end

end A192761.P6756747311694017640

namespace A192761

/-- `A192760(n)+A000071(n+1)` -/
def P6756747311694017640.Spec : Prop :=
  ∀ n, P6756747311694017640.a n = A192761 n

end A192761

/-! ## A192761.P10580080221930916007

`A001595(n)+A001924(n)-1`
-/

namespace A192761.P10580080221930916007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n + (A001924 n - 1)

end

end A192761.P10580080221930916007

namespace A192761

/-- `A001595(n)+A001924(n)-1` -/
def P10580080221930916007.Spec : Prop :=
  ∀ n, P10580080221930916007.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10580080221930916007.correct : P10580080221930916007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P10580080221930916007.a, A192761.P3688288370924065045.a] [A001595, A001595.P7415644279485961533.a, A001924, A001924.P6748893244149044388.a]

end A192761

/-! ## A192761.P5655035399433716688

`A192762(n)-A000071(n+1)`
-/

namespace A192761.P5655035399433716688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192762 n - A000071 (n + 1)

end

end A192761.P5655035399433716688

namespace A192761

/-- `A192762(n)-A000071(n+1)` -/
def P5655035399433716688.Spec : Prop :=
  ∀ n, P5655035399433716688.a n = A192761 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5655035399433716688.correct : P5655035399433716688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192761] [A192761.P5655035399433716688.a, A192761.P3688288370924065045.a] [A000071, A000071.P17543778731970887199.a, A192762, A192762.P11696652505136177306.a, A000045, A000045.P11838749114346432762.a]

end A192761

/-! ## A192761.P414845283844311647

`A002062(n)+A192964(n)-1`
-/

namespace A192761.P414845283844311647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002062 n + (A192964 n - 1)

end

end A192761.P414845283844311647

namespace A192761

/-- `A002062(n)+A192964(n)-1` -/
def P414845283844311647.Spec : Prop :=
  ∀ n, P414845283844311647.a n = A192761 n

end A192761

/-!
# A192762: Coefficient of x in the reduction by x^2->x+1 of the polynomial p(n,x) defined below in Comments.

The programs for A192762, the canonical program `A192762.P11696652505136177306` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192762 has offset 0).

The definition of A192762 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192762.P9118139315917522949

`ogf((x+3x^2-3x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A192762.P9118139315917522949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, -3] [1, -3, 2, 1, -1] n

end

end A192762.P9118139315917522949

namespace A192762

/-- `ogf((x+3x^2-3x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P9118139315917522949.Spec : Prop :=
  ∀ n, P9118139315917522949.a n = A192762 n

/-- Found by the tactic `generating_function`. -/
theorem P9118139315917522949.correct : P9118139315917522949.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192762, Nat.add_sub_cancel, A192762.P9118139315917522949.a, A192762.P11696652505136177306.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192762

/-! ## A192762.P11696652505136177306

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=13`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192762

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P11696652505136177306.Spec : Prop :=
  ∀ n, P11696652505136177306.a n = A192762 n

theorem P11696652505136177306.correct : P11696652505136177306.Spec := by
  intro n
  simp only [A192762]

end A192762

/-! ## A192762.P16850044568277246987

`2*(round(ϕ^(n+2))-3)-n`
-/

namespace A192762.P16850044568277246987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.roundAway (Real.goldenRatio ^ (n + 2)) - 3) - (n : ℤ)

end

end A192762.P16850044568277246987

namespace A192762

/-- `2*(round(ϕ^(n+2))-3)-n` -/
def P16850044568277246987.Spec : Prop :=
  ∀ n, P16850044568277246987.a n = A192762 n

end A192762

/-! ## A192762.P5223540415538254647

`∑[a(n-1)+1+a(n-2)]` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A192762.P5223540415538254647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 5] fun n f1 =>
  f1 (n - 1) + 1 + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192762.P5223540415538254647

namespace A192762

/-- `∑[a(n-1)+1+a(n-2)]` -/
def P5223540415538254647.Spec : Prop :=
  ∀ n, (P5223540415538254647.a n : ℤ) = A192762 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5223540415538254647.correct : P5223540415538254647.Spec := by
  sequence_tactic Tactics.keepers_merged [A192762] [A192762.P5223540415538254647.f1, A192762.P5223540415538254647.a, A192762.P11696652505136177306.a] []

end A192762

/-! ## A192762.P16248201604216623830

`a(n-2)+a(n-1)+n+3` with `a(0)=0, a(1)=1`
-/

namespace A192762.P16248201604216623830
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + a (n - 1) + (n + 3)

end

end A192762.P16248201604216623830

namespace A192762

/-- `a(n-2)+a(n-1)+n+3` -/
def P16248201604216623830.Spec : Prop :=
  ∀ n, (P16248201604216623830.a n : ℤ) = A192762 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16248201604216623830.correct : P16248201604216623830.Spec := by
  sequence_tactic Tactics.keepers_merged [A192762] [A192762.P16248201604216623830.a, A192762.P11696652505136177306.a] []

end A192762

/-! ## A192762.P13474393257238182366

`abs(1-A210728(n))`
-/

namespace A192762.P13474393257238182366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A210728 n|

end

end A192762.P13474393257238182366

namespace A192762

/-- `abs(1-A210728(n))` -/
def P13474393257238182366.Spec : Prop :=
  ∀ n, P13474393257238182366.a n = A192762 n

end A192762

/-! ## A192762.P13978019845656500962

`abs(2-A179991(n+1))`
-/

namespace A192762.P13978019845656500962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A179991 (n + 1)|

end

end A192762.P13978019845656500962

namespace A192762

/-- `abs(2-A179991(n+1))` -/
def P13978019845656500962.Spec : Prop :=
  ∀ n, P13978019845656500962.a n = A192762 n

end A192762

/-! ## A192762.P11854385465270029954

`record[A179991(A123390(n+1))-2]`
-/

namespace A192762.P11854385465270029954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179991 (A123390 (n + 1)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192762.P11854385465270029954

namespace A192762

/-- `record[A179991(A123390(n+1))-2]` -/
def P11854385465270029954.Spec : Prop :=
  ∀ n, P11854385465270029954.a n = A192762 n

end A192762

/-! ## A192762.P3384485350153800629

`record[A192969(n)-A022095(n)]`
-/

namespace A192762.P3384485350153800629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n - A022095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192762.P3384485350153800629

namespace A192762

/-- `record[A192969(n)-A022095(n)]` -/
def P3384485350153800629.Spec : Prop :=
  ∀ n, P3384485350153800629.a n = A192762 n

end A192762

/-! ## A192762.P16299319109073363528

`(A210675(n)+A192761(n))/2`
-/

namespace A192762.P16299319109073363528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210675 n + A192761 n : ℚ) / 2

end

end A192762.P16299319109073363528

namespace A192762

/-- `(A210675(n)+A192761(n))/2` -/
def P16299319109073363528.Spec : Prop :=
  ∀ n, P16299319109073363528.a n = (A192762 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16299319109073363528.correct : P16299319109073363528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192762] [A192762.P16299319109073363528.a, A192762.P11696652505136177306.a] [A192761, A192761.P3688288370924065045.a, A210675, A210675.P1225516485260691960.a]

end A192762

/-!
# A192764: Numbers k such that 2^(k-1)+2*k-1 is a prime number.

The programs for A192764, there is no canonical definition to state claims against.
-/

/-! ## A192764.P16347873732760472917

`A301634(n+1)+1`
-/

namespace A192764.P16347873732760472917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301634 (n + 1) + 1

end

end A192764.P16347873732760472917

/-!
# A192765: Number of n X n symmetric 0..2 arrays with each element equal to at least one horizontal or vertical neighbor, containing at least one 2 and with new values 0..2 introduced in lower triangular row major order.

The programs for A192765, there is no canonical definition to state claims against.
-/

/-! ## A192765.P18295626035065530616

`A030568(C(C(2*n, n)/(n+1), n))`
-/

namespace A192765.P18295626035065530616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030568 (Nat.choose (SequenceMachineLib.roundAway ((Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ))).toNat n)

end

end A192765.P18295626035065530616

/-!
# A192766: Number of n X n symmetric 0..3 arrays with each element equal to at least one horizontal or vertical neighbor, containing at least one 3 and with new values 0..3 introduced in lower triangular row major order.

The programs for A192766, there is no canonical definition to state claims against.
-/

/-! ## A192766.P6218081161024636899

`A192640(n+1)-A192639(n+1)`
-/

namespace A192766.P6218081161024636899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192640 (n + 1) - A192639 (n + 1)

end

end A192766.P6218081161024636899

/-! ## A192766.P7653561429052718000

`A192640(n+1)-ceil(A211052(n+1)/2)`
-/

namespace A192766.P7653561429052718000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192640 (n + 1) - ⌈(A211052 (n + 1) : ℚ) / 2⌉

end

end A192766.P7653561429052718000

/-! ## A192766.P8269487794531108873

`A192640(n+1)-round(A211052(A299702(n+1))/2)`
-/

namespace A192766.P8269487794531108873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192640 (n + 1) - SequenceMachineLib.roundAway ((A211052 (A299702 (n + 1)).toNat : ℚ) / 2)

end

end A192766.P8269487794531108873

/-! ## A192766.P12601021961300676882

`A192640(n+1)-round(A211052(n+1)/A040000(n))`
-/

namespace A192766.P12601021961300676882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192640 (n + 1) - SequenceMachineLib.roundAway ((A211052 (n + 1) : ℚ) / (A040000 n : ℚ))

end

end A192766.P12601021961300676882

/-! ## A192766.P16292205082301245005

`A192640(n+1)-round(A211052(n+1)/A036453(n+1))`
-/

namespace A192766.P16292205082301245005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192640 (n + 1) - SequenceMachineLib.roundAway ((A211052 (n + 1) : ℚ) / (A036453 (n + 1) : ℚ))

end

end A192766.P16292205082301245005

/-!
# A192767: Number of n X n symmetric 0..4 arrays with each element equal to at least one horizontal or vertical neighbor, containing at least one 4 and with new values 0..4 introduced in lower triangular row major order.

The programs for A192767, there is no canonical definition to state claims against.
-/

/-! ## A192767.P13006873404956886739

`A192641(n+1)-A192640(n+1)`
-/

namespace A192767.P13006873404956886739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192641 (n + 1) - A192640 (n + 1)

end

end A192767.P13006873404956886739

/-! ## A192767.P6672180174087689578

`A192641(n+1)-(A192766(n+1)+A192639(n+1))`
-/

namespace A192767.P6672180174087689578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192641 (n + 1) - (A192766 (n + 1) + A192639 (n + 1))

end

end A192767.P6672180174087689578

/-! ## A192767.P16040379662883322334

`A192641(n+1)-(A192766(n+1)+ceil(A211052(n+1)/2))`
-/

namespace A192767.P16040379662883322334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192641 (n + 1) - (A192766 (n + 1) + ⌈(A211052 (n + 1) : ℚ) / 2⌉)

end

end A192767.P16040379662883322334

/-!
# A192768: G.f. satisfies: A(x) = Product_{n>=1} 1/(1 - x^n*A(x)^(n^2)).

The programs for A192768, there is no canonical definition to state claims against.
-/

/-! ## A192768.P5076367397561907121

`A265522(a(n-1))+n*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A192768.P5076367397561907121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A265522 (a (n - 1)).toNat + (n : ℤ) * a (n - 1)

end

end A192768.P5076367397561907121

/-! ## A192768.P12321668263112421232

`A108954(A370474(n))`
-/

namespace A192768.P12321668263112421232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (A370474 n).toNat

end

end A192768.P12321668263112421232

/-!
# A192769: G.f. satisfies: A(x) = exp( Sum_{n>=} (x^n/n)*[Sum_{d|n} d*A(x)^d]^n ).

The programs for A192769, there is no canonical definition to state claims against.
-/

/-! ## A192769.P13757993732233195971

`A131452((n-1)^(n+2)+n+1)`
-/

namespace A192769.P13757993732233195971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131452 (((n : ℤ) - 1) ^ (n + 2) + (n + 1 : ℤ)).toNat

end

end A192769.P13757993732233195971

/-!
# A192770: Numbers k such that k^2 + 1 is divisible by precisely four distinct primes where the sum of the largest and the smallest is equal to the sum of the other two.

The programs for A192770, there is no canonical definition to state claims against.
-/

/-! ## A192770.P9926068200361738948

`filter[A215950(n+1), A117567(#)]`
-/

namespace A192770.P9926068200361738948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A117567 (f1 j).toNat = 1) n)

end

end A192770.P9926068200361738948

/-! ## A192770.P11372789440097133865

`filter[A199924(n+1), A369048(#)]`
-/

namespace A192770.P11372789440097133865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369048 (f1 j).toNat = 1) n)

end

end A192770.P11372789440097133865

/-! ## A192770.P496204769242363024

`filter[A215950(n+1), A355447(#)]`
-/

namespace A192770.P496204769242363024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A192770.P496204769242363024

/-!
# A192771: Numbers k such that k^2 + 1 is divisible by precisely five distinct primes where the sum of the largest and the smallest is equal to the sum of the other three.

The programs for A192771, there is no canonical definition to state claims against.
-/

/-! ## A192771.P5053324158695871224

`filter[A199924(n+1), A039982(#)]`
-/

namespace A192771.P5053324158695871224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A192771.P5053324158695871224

/-! ## A192771.P8459316108794926474

`filter[A199924(n+1), A098725(#)]`
-/

namespace A192771.P8459316108794926474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A098725 (f1 j).toNat = 1) n)

end

end A192771.P8459316108794926474

/-! ## A192771.P5599264516799920583

`filter[A199924(n+1), A166486(#)]`
-/

namespace A192771.P5599264516799920583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A192771.P5599264516799920583

/-! ## A192771.P2452213120703765886

`filter[A199924(n+1), A323158(#)]`
-/

namespace A192771.P2452213120703765886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323158 (f1 j).toNat = 1) n)

end

end A192771.P2452213120703765886

/-! ## A192771.P1469065194984781694

`filter[A199924(n+1), A324908(#)]`
-/

namespace A192771.P1469065194984781694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A192771.P1469065194984781694

/-!
# A192772: Constant term in the reduction of the n-th Fibonacci polynomial by x^3->x^2+2x+1.

The programs for A192772, the canonical program `A192772.P9245300066432074561` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192772 has offset 1).

The definition of A192772 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192772.P9245300066432074561

`ogf((1-x-4x^2+x^3+x^4)/(1-x-5x^2+x^3+5x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192772

/-- `ogf((1-x-4x^2+x^3+x^4)/(1-x-5x^2+x^3+5x^4-x^5-x^6))` -/
def P9245300066432074561.Spec : Prop :=
  ∀ n, P9245300066432074561.a n = A192772 (n + 1)

theorem P9245300066432074561.correct : P9245300066432074561.Spec := by
  intro n
  simp only [A192772, Nat.add_sub_cancel]

end A192772

/-! ## A192772.P6417865441845739818

`A192774(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A192772.P6417865441845739818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A192774 n + a (n - 2)

end

end A192772.P6417865441845739818

namespace A192772

/-- `A192774(n)+a(n-2)` -/
def P6417865441845739818.Spec : Prop :=
  ∀ n, P6417865441845739818.a n = A192772 (n + 1)

end A192772

/-! ## A192772.P12122241301206077895

`A303788(A192777(n+1)^A273190(n))`
-/

namespace A192772.P12122241301206077895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303788 (SequenceMachineLib.roundAway ((A192777 (n + 1) : ℚ) ^ (A273190 n : ℤ))).toNat

end

end A192772.P12122241301206077895

namespace A192772

/-- `A303788(A192777(n+1)^A273190(n))` -/
def P12122241301206077895.Spec : Prop :=
  ∀ n, P12122241301206077895.a n = A192772 (n + 1)

end A192772

/-!
# A192773: Coefficient of x in the reduction of the n-th Fibonacci polynomial by x^3->x^2+2x+1.

The programs for A192773, the canonical program `A192773.P11885562422317401204` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192773 has offset 1).

The definition of A192773 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192773.P11885562422317401204

`ogf((x-x^2-x^3)/(1-x-5x^2+x^3+5x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192773

/-- `ogf((x-x^2-x^3)/(1-x-5x^2+x^3+5x^4-x^5-x^6))` -/
def P11885562422317401204.Spec : Prop :=
  ∀ n, P11885562422317401204.a n = A192773 (n + 1)

theorem P11885562422317401204.correct : P11885562422317401204.Spec := by
  intro n
  simp only [A192773, Nat.add_sub_cancel]

end A192773

/-!
# A192774: Coefficient of x^2 in the reduction of the n-th Fibonacci polynomial by x^3->x^2+2x+1.

The programs for A192774, the canonical program `A192774.P7588723252304189623` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192774 has offset 1).

The definition of A192774 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192774.P7588723252304189623

`ogf(x^2/(1-x-5x^2+x^3+5x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192774

/-- `ogf(x^2/(1-x-5x^2+x^3+5x^4-x^5-x^6))` -/
def P7588723252304189623.Spec : Prop :=
  ∀ n, P7588723252304189623.a n = A192774 (n + 1)

theorem P7588723252304189623.correct : P7588723252304189623.Spec := by
  intro n
  simp only [A192774, Nat.add_sub_cancel]

end A192774

/-!
# A192775: The numbers n^2 as n runs through the numbers which are palindromes in base 2.

The programs for A192775, the canonical program `A192775.P7199559005328822962` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192775 has offset 1).

The definition of A192775 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A192775.P7199559005328822962

`A006995(1+n)²`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A192775

/-- `A006995(1+n)²` -/
def P7199559005328822962.Spec : Prop :=
  ∀ n, P7199559005328822962.a n = A192775 (n + 1)

theorem P7199559005328822962.correct : P7199559005328822962.Spec := by
  intro n
  simp only [A192775, Nat.add_sub_cancel]

end A192775

/-! ## A192775.P13393825153327934961

`A006995(n+1)*A006995(n+1)`
-/

namespace A192775.P13393825153327934961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1) * A006995 (n + 1)

end

end A192775.P13393825153327934961

namespace A192775

/-- `A006995(n+1)*A006995(n+1)` -/
def P13393825153327934961.Spec : Prop :=
  ∀ n, P13393825153327934961.a n = A192775 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13393825153327934961.correct : P13393825153327934961.Spec := by
  intro n
  simp only [A192775, Nat.add_sub_cancel, A192775.P13393825153327934961.a, A192775.P7199559005328822962.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A192775

/-! ## A192775.P8568526214797105795

`eq[0, A178226(n)]²`
-/

namespace A192775.P8568526214797105795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A192775.P8568526214797105795

namespace A192775

/-- `eq[0, A178226(n)]²` -/
def P8568526214797105795.Spec : Prop :=
  ∀ n, (P8568526214797105795.a n : ℤ) = A192775 (n + 1)

end A192775

/-! ## A192775.P10524747152588201706

`eq[0, A303534(n)]²`
-/

namespace A192775.P10524747152588201706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303534 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A192775.P10524747152588201706

namespace A192775

/-- `eq[0, A303534(n)]²` -/
def P10524747152588201706.Spec : Prop :=
  ∀ n, (P10524747152588201706.a n : ℤ) = A192775 (n + 1)

end A192775

/-! ## A192775.P10182039272026728643

`eq[0, A055945(n)]²`
-/

namespace A192775.P10182039272026728643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055945 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A192775.P10182039272026728643

namespace A192775

/-- `eq[0, A055945(n)]²` -/
def P10182039272026728643.Spec : Prop :=
  ∀ n, (P10182039272026728643.a n : ℤ) = A192775 (n + 1)

end A192775

/-! ## A192775.P6284442424177059108

`eq[0, A175919(n)]²`
-/

namespace A192775.P6284442424177059108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175919 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A192775.P6284442424177059108

namespace A192775

/-- `eq[0, A175919(n)]²` -/
def P6284442424177059108.Spec : Prop :=
  ∀ n, (P6284442424177059108.a n : ℤ) = A192775 (n + 1)

end A192775

/-! ## A192775.P2598265348049280000

`fp[A206915(n)]²`
-/

namespace A192775.P2598265348049280000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206915 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 ^ 2

end

end A192775.P2598265348049280000

namespace A192775

/-- `fp[A206915(n)]²` -/
def P2598265348049280000.Spec : Prop :=
  ∀ n, (P2598265348049280000.a n : ℤ) = A192775 (n + 1)

end A192775

/-! ## A192775.P1411210547286817875

`eq[0, A193239(n)]²`
-/

namespace A192775.P1411210547286817875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193239 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A192775.P1411210547286817875

namespace A192775

/-- `eq[0, A193239(n)]²` -/
def P1411210547286817875.Spec : Prop :=
  ∀ n, (P1411210547286817875.a n : ℤ) = A192775 (n + 1)

end A192775

/-! ## A192775.P14796312325918782701

`A000290(A006995(n+1))`
-/

namespace A192775.P14796312325918782701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A006995 (n + 1)).toNat

end

end A192775.P14796312325918782701

namespace A192775

/-- `A000290(A006995(n+1))` -/
def P14796312325918782701.Spec : Prop :=
  ∀ n, P14796312325918782701.a n = A192775 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14796312325918782701.correct : P14796312325918782701.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192775] [A192775.P14796312325918782701.a, A192775.P7199559005328822962.a] [A000290, A000290.P12206242496348924484.a, A006995, A006995.P15003658570251687479.f1, A006995.P15003658570251687479.f2, A006995.P15003658570251687479.a, A048700, A048700.P10408481580196912706.a, A048701, A048701.P12021779623566832141.a, A004755, A004755.P18071614157387427853.a, A030101, A030101.P16184294017372777612.a, A044918, A044918.P15631491038652286374.a, A062383, A062383.P4595411753464333460.a, A055945, A055945.P5963763732554067333.a, A281379, A281379.P7269018797134553829.f1, A281379.P7269018797134553829.f2, A281379.P7269018797134553829.a]

end A192775

/-! ## A192775.P8859820823900779198

`record[A330717(n)²]`
-/

namespace A192775.P8859820823900779198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330717 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192775.P8859820823900779198

namespace A192775

/-- `record[A330717(n)²]` -/
def P8859820823900779198.Spec : Prop :=
  ∀ n, P8859820823900779198.a n = A192775 (n + 1)

end A192775

/-! ## A192775.P6765431554743950349

`record[A331471(n)²]`
-/

namespace A192775.P6765431554743950349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331471 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192775.P6765431554743950349

namespace A192775

/-- `record[A331471(n)²]` -/
def P6765431554743950349.Spec : Prop :=
  ∀ n, P6765431554743950349.a n = A192775 (n + 1)

end A192775

/-! ## A192775.P14512347693249216001

`record[A331804(n)²]`
-/

namespace A192775.P14512347693249216001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331804 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192775.P14512347693249216001

namespace A192775

/-- `record[A331804(n)²]` -/
def P14512347693249216001.Spec : Prop :=
  ∀ n, P14512347693249216001.a n = A192775 (n + 1)

end A192775

/-! ## A192775.P8145951567751076680

`eq[0, A344220(n)]²`
-/

namespace A192775.P8145951567751076680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344220 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A192775.P8145951567751076680

namespace A192775

/-- `eq[0, A344220(n)]²` -/
def P8145951567751076680.Spec : Prop :=
  ∀ n, (P8145951567751076680.a n : ℤ) = A192775 (n + 1)

end A192775

/-!
# A192776: Squares of binary palindromes.

The programs for A192776, there is no canonical definition to state claims against.
-/

/-! ## A192776.P8216177937106832844

`A001737(A006995(n+1))`
-/

namespace A192776.P8216177937106832844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001737 (A006995 (n + 1)).toNat

end

end A192776.P8216177937106832844

/-! ## A192776.P14300287676754243256

`A007088(A192775(n+1))`
-/

namespace A192776.P14300287676754243256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A192775 (n + 1)).toNat

end

end A192776.P14300287676754243256

/-!
# A192777: Constant term in the reduction of the n-th Fibonacci polynomial by x^3->x^2+3x+1. See Comments.

The programs for A192777, the canonical program `A192777.P489343629822052599` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192777 has offset 1).

The definition of A192777 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192777.P489343629822052599

`ogf((1-x-5x^2+x^3+x^4)/(1-x-6x^2+x^3+6x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192777

/-- `ogf((1-x-5x^2+x^3+x^4)/(1-x-6x^2+x^3+6x^4-x^5-x^6))` -/
def P489343629822052599.Spec : Prop :=
  ∀ n, P489343629822052599.a n = A192777 (n + 1)

theorem P489343629822052599.correct : P489343629822052599.Spec := by
  intro n
  simp only [A192777, Nat.add_sub_cancel]

end A192777

/-! ## A192777.P4710030691512955994

`A192779(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A192777.P4710030691512955994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A192779 n + a (n - 2)

end

end A192777.P4710030691512955994

namespace A192777

/-- `A192779(n)+a(n-2)` -/
def P4710030691512955994.Spec : Prop :=
  ∀ n, P4710030691512955994.a n = A192777 (n + 1)

end A192777

/-!
# A192778: Coefficient of x in the reduction of the n-th Fibonacci polynomial by x^3->x^2+3x+1.

The programs for A192778, the canonical program `A192778.P7193371749793794055` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192778 has offset 1).

The definition of A192778 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192778.P7193371749793794055

`ogf((x-x^2-x^3)/(1-x-6x^2+x^3+6x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192778

/-- `ogf((x-x^2-x^3)/(1-x-6x^2+x^3+6x^4-x^5-x^6))` -/
def P7193371749793794055.Spec : Prop :=
  ∀ n, P7193371749793794055.a n = A192778 (n + 1)

theorem P7193371749793794055.correct : P7193371749793794055.Spec := by
  intro n
  simp only [A192778, Nat.add_sub_cancel]

end A192778

/-! ## A192778.P7002253718822646883

`A099626(n)-2*A192779(n+1)`
-/

namespace A192778.P7002253718822646883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099626 n - 2 * A192779 (n + 1)

end

end A192778.P7002253718822646883

namespace A192778

/-- `A099626(n)-2*A192779(n+1)` -/
def P7002253718822646883.Spec : Prop :=
  ∀ n, P7002253718822646883.a n = A192778 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7002253718822646883.correct : P7002253718822646883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192778, Nat.add_sub_cancel, A192778.P7002253718822646883.a, A192778.P7193371749793794055.a, A099626, A099626.P15757167408035421568.a, A192779, A192779.P3603163468867730150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -1, -1] [1, -1, -6, 1, 6, -1, -1] [1] [1, -1, -6, 1, 6, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -1, -6, 1, 6, -1, -1] [1] [1, -1, -6, 1, 6, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192778

/-! ## A192778.P7635586953986744246

`Δ[A192779(n+1)]-A192779(A028310(n))`
-/

namespace A192778.P7635586953986744246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192779 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A192779 (A028310 n).toNat

end

end A192778.P7635586953986744246

namespace A192778

/-- `Δ[A192779(n+1)]-A192779(A028310(n))` -/
def P7635586953986744246.Spec : Prop :=
  ∀ n, P7635586953986744246.a n = A192778 (n + 1)

end A192778

/-! ## A192778.P2143518997097330395

`A099626(n)-A005843(A192779(n+1))`
-/

namespace A192778.P2143518997097330395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099626 n - A005843 (A192779 (n + 1)).toNat

end

end A192778.P2143518997097330395

namespace A192778

/-- `A099626(n)-A005843(A192779(n+1))` -/
def P2143518997097330395.Spec : Prop :=
  ∀ n, P2143518997097330395.a n = A192778 (n + 1)

end A192778

/-!
# A192779: Coefficient of x^2 in the reduction of the n-th Fibonacci polynomial by x^3->x^2+3x+1.

The programs for A192779, the canonical program `A192779.P3603163468867730150` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192779 has offset 1).

The definition of A192779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192779.P3603163468867730150

`ogf(x^2/(1-x-6x^2+x^3+6x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192779

/-- `ogf(x^2/(1-x-6x^2+x^3+6x^4-x^5-x^6))` -/
def P3603163468867730150.Spec : Prop :=
  ∀ n, P3603163468867730150.a n = A192779 (n + 1)

theorem P3603163468867730150.correct : P3603163468867730150.Spec := by
  intro n
  simp only [A192779, Nat.add_sub_cancel]

end A192779

/-! ## A192779.P6805020117405690727

`(A099626(n)-A192778(n+1))/2`
-/

namespace A192779.P6805020117405690727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099626 n - A192778 (n + 1) : ℚ) / 2

end

end A192779.P6805020117405690727

namespace A192779

/-- `(A099626(n)-A192778(n+1))/2` -/
def P6805020117405690727.Spec : Prop :=
  ∀ n, P6805020117405690727.a n = (A192779 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6805020117405690727.correct : P6805020117405690727.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192779, Nat.add_sub_cancel, A192779.P6805020117405690727.a, A192779.P3603163468867730150.a, A099626, A099626.P15757167408035421568.a, A192778, A192778.P7193371749793794055.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -1, -6, 1, 6, -1, -1] [1] [1, -1, -6, 1, 6, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -1, -1] [1, -1, -6, 1, 6, -1, -1] [1] [1, -1, -6, 1, 6, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192779

/-! ## A192779.P4984364091125488209

`A004525(A099626(n)-A192778(n+1))`
-/

namespace A192779.P4984364091125488209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A099626 n - A192778 (n + 1)).toNat

end

end A192779.P4984364091125488209

namespace A192779

/-- `A004525(A099626(n)-A192778(n+1))` -/
def P4984364091125488209.Spec : Prop :=
  ∀ n, P4984364091125488209.a n = A192779 (n + 1)

end A192779

/-! ## A192779.P814863187513060469

`A004526(A099626(n)-A192778(n+1))`
-/

namespace A192779.P814863187513060469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A099626 n - A192778 (n + 1)).toNat

end

end A192779.P814863187513060469

namespace A192779

/-- `A004526(A099626(n)-A192778(n+1))` -/
def P814863187513060469.Spec : Prop :=
  ∀ n, P814863187513060469.a n = A192779 (n + 1)

end A192779

/-!
# A192780: Constant term in the reduction of the n-th Fibonacci polynomial by x^3->x^2+1. See Comments.

The programs for A192780, the canonical program `A192780.P11536434329921440005` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192780 has offset 1).

The definition of A192780 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192780.P11536434329921440005

`ogf((1-x-2x^2+x^3+x^4)/(1-x-3x^2+x^3+3x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192780

/-- `ogf((1-x-2x^2+x^3+x^4)/(1-x-3x^2+x^3+3x^4-x^5-x^6))` -/
def P11536434329921440005.Spec : Prop :=
  ∀ n, P11536434329921440005.a n = A192780 (n + 1)

theorem P11536434329921440005.correct : P11536434329921440005.Spec := by
  intro n
  simp only [A192780, Nat.add_sub_cancel]

end A192780

/-! ## A192780.P10571551093289373629

`A192782(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A192780.P10571551093289373629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A192782 n + a (n - 2)

end

end A192780.P10571551093289373629

namespace A192780

/-- `A192782(n)+a(n-2)` -/
def P10571551093289373629.Spec : Prop :=
  ∀ n, P10571551093289373629.a n = A192780 (n + 1)

end A192780

/-! ## A192780.P3244201830900705882

`A192781(2+n)-A192781(A028310(n))`
-/

namespace A192780.P3244201830900705882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192781 (2 + n) - A192781 (A028310 n).toNat

end

end A192780.P3244201830900705882

namespace A192780

/-- `A192781(2+n)-A192781(A028310(n))` -/
def P3244201830900705882.Spec : Prop :=
  ∀ n, P3244201830900705882.a n = A192780 (n + 1)

end A192780

/-! ## A192780.P11923049146017078967

`Δ[A192781(n+1)+A192781(A028310(n))]`
-/

namespace A192780.P11923049146017078967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192781 (n + 1) + A192781 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192780.P11923049146017078967

namespace A192780

/-- `Δ[A192781(n+1)+A192781(A028310(n))]` -/
def P11923049146017078967.Spec : Prop :=
  ∀ n, P11923049146017078967.a n = A192780 (n + 1)

end A192780

/-! ## A192780.P9035124817235107223

`∑[A291219(n+2)-Δ[A291219(n+2)]]`
-/

namespace A192780.P9035124817235107223
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291219 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291219 (n + 2) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192780.P9035124817235107223

namespace A192780

/-- `∑[A291219(n+2)-Δ[A291219(n+2)]]` -/
def P9035124817235107223.Spec : Prop :=
  ∀ n, P9035124817235107223.a n = A192780 (n + 1)

end A192780

/-!
# A192781: Coefficient of x in the reduction of the n-th Fibonacci polynomial by x^3->x^2+1.

The programs for A192781, the canonical program `A192781.P5852281648511185946` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192781 has offset 1).

The definition of A192781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192781.P5852281648511185946

`ogf((x-x^2-x^3)/(1-x-3x^2+x^3+3x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192781

/-- `ogf((x-x^2-x^3)/(1-x-3x^2+x^3+3x^4-x^5-x^6))` -/
def P5852281648511185946.Spec : Prop :=
  ∀ n, P5852281648511185946.a n = A192781 (n + 1)

theorem P5852281648511185946.correct : P5852281648511185946.Spec := by
  intro n
  simp only [A192781, Nat.add_sub_cancel]

end A192781

/-! ## A192781.P689142296370772135

`A192780(n)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192781.P689142296370772135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A192780 n + a (n - 2)

end

end A192781.P689142296370772135

namespace A192781

/-- `A192780(n)+a(n-2)` -/
def P689142296370772135.Spec : Prop :=
  ∀ n, P689142296370772135.a n = A192781 (n + 1)

end A192781

/-! ## A192781.P9870183227570402608

`Δ[A192782(n+1)]-A192782(A028310(n))`
-/

namespace A192781.P9870183227570402608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A192782 (A028310 n).toNat

end

end A192781.P9870183227570402608

namespace A192781

/-- `Δ[A192782(n+1)]-A192782(A028310(n))` -/
def P9870183227570402608.Spec : Prop :=
  ∀ n, P9870183227570402608.a n = A192781 (n + 1)

end A192781

/-! ## A192781.P13349418613428471058

`Δ[A192782(n+1)]-A192782(A233583(n+1))`
-/

namespace A192781.P13349418613428471058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A192782 (A233583 (n + 1)).toNat

end

end A192781.P13349418613428471058

namespace A192781

/-- `Δ[A192782(n+1)]-A192782(A233583(n+1))` -/
def P13349418613428471058.Spec : Prop :=
  ∀ n, P13349418613428471058.a n = A192781 (n + 1)

end A192781

/-! ## A192781.P18208284123335696954

`A192782(n+4)%(A192782(n+2)+A192780(n+4))`
-/

namespace A192781.P18208284123335696954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A192782 (n + 4)) (A192782 (n + 2) + A192780 (n + 4))

end

end A192781.P18208284123335696954

namespace A192781

/-- `A192782(n+4)%(A192782(n+2)+A192780(n+4))` -/
def P18208284123335696954.Spec : Prop :=
  ∀ n, P18208284123335696954.a n = A192781 (n + 1)

end A192781

/-!
# A192782: Coefficient of x in the reduction of the n-th Fibonacci polynomial by x^3->x^2+1.

The programs for A192782, the canonical program `A192782.P7563566928484637646` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192782 has offset 1).

The definition of A192782 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192782.P7563566928484637646

`ogf(x^2/(1-x-3x^2+x^3+3x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192782

/-- `ogf(x^2/(1-x-3x^2+x^3+3x^4-x^5-x^6))` -/
def P7563566928484637646.Spec : Prop :=
  ∀ n, P7563566928484637646.a n = A192782 (n + 1)

theorem P7563566928484637646.correct : P7563566928484637646.Spec := by
  intro n
  simp only [A192782, Nat.add_sub_cancel]

end A192782

/-! ## A192782.P5352585045854845434

`floor(A233583(gcd(n+1, ∑[n])+2^n)/5)`
-/

namespace A192782.P5352585045854845434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A233583 (Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j) + 2 ^ n) : ℚ) / 5⌋

end

end A192782.P5352585045854845434

namespace A192782

/-- `floor(A233583(gcd(n+1, ∑[n])+2^n)/5)` -/
def P5352585045854845434.Spec : Prop :=
  ∀ n, P5352585045854845434.a n = A192782 (n + 1)

end A192782

/-! ## A192782.P5976763194666036436

`A287524(A054391(n))+A136444(n)`
-/

namespace A192782.P5976763194666036436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287524 (A054391 n).toNat + A136444 n

end

end A192782.P5976763194666036436

namespace A192782

/-- `A287524(A054391(n))+A136444(n)` -/
def P5976763194666036436.Spec : Prop :=
  ∀ n, P5976763194666036436.a n = A192782 (n + 1)

end A192782

/-! ## A192782.P7237882997612551771

`A321402(n+1)-A214526(A323436(3*n+1))`
-/

namespace A192782.P7237882997612551771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321402 (n + 1) - A214526 (A323436 (3 * n + 1)).toNat

end

end A192782.P7237882997612551771

namespace A192782

/-- `A321402(n+1)-A214526(A323436(3*n+1))` -/
def P7237882997612551771.Spec : Prop :=
  ∀ n, P7237882997612551771.a n = A192782 (n + 1)

end A192782

/-! ## A192782.P3365054350043290295

`A135664(Δ[A056292(n+1)])`
-/

namespace A192782.P3365054350043290295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056292 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135664 (f1 (n + 1) - f1 n).toNat

end

end A192782.P3365054350043290295

namespace A192782

/-- `A135664(Δ[A056292(n+1)])` -/
def P3365054350043290295.Spec : Prop :=
  ∀ n, P3365054350043290295.a n = A192782 (n + 1)

end A192782

/-!
# A192783: G.f. satisfies: A(x) = Product_{n>=1} 1/(1 - x^n*A(x)^(n^3)).

The programs for A192783, there is no canonical definition to state claims against.
-/

/-! ## A192783.P2528441247263853826

`A239467(A005727(n))+A112936(n)`
-/

namespace A192783.P2528441247263853826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239467 (A005727 n).toNat + A112936 n

end

end A192783.P2528441247263853826

/-! ## A192783.P4090456995259557116

`A083920(A340903(n))+A015113(n)`
-/

namespace A192783.P4090456995259557116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083920 (A340903 n).toNat + A015113 n

end

end A192783.P4090456995259557116

/-!
# A192784: G.f. satisfies: A(x) = Product_{n>=1} (1 + x^n*A(x)^(n^2)).

The programs for A192784, there is no canonical definition to state claims against.
-/

/-! ## A192784.P6048718300970215314

`A008620(A134664(n+1)+1-n)`
-/

namespace A192784.P6048718300970215314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A134664 (n + 1) + (1 - (n : ℤ))).toNat

end

end A192784.P6048718300970215314

/-! ## A192784.P15488487058068980690

`A034887(A122951(n)+A086953(n))`
-/

namespace A192784.P15488487058068980690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034887 (A122951 n + A086953 n).toNat

end

end A192784.P15488487058068980690

/-!
# A192785: G.f. satisfies: A(x) = Product_{n>=1} (1 + x^n)*(1 + x^(2*n)*A(x)^2).

The programs for A192785, there is no canonical definition to state claims against.
-/

/-! ## A192785.P1973446222973702472

`A032539(A178578(n))`
-/

namespace A192785.P1973446222973702472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032539 (A178578 n).toNat

end

end A192785.P1973446222973702472

/-! ## A192785.P6173507912262827512

`A062005(A055086(n!))`
-/

namespace A192785.P6173507912262827512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062005 (A055086 (Nat.factorial n)).toNat

end

end A192785.P6173507912262827512

/-! ## A192785.P12074275647274910219

`A100196(A151468(n)+1)`
-/

namespace A192785.P12074275647274910219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A151468 n + 1).toNat

end

end A192785.P12074275647274910219

/-!
# A192789: Number of distinct solutions of 4/p = 1/a + 1/b + 1/c in positive integers satisfying 1<=a<=b<=c where p is the n-th prime.

The programs for A192789, there is no canonical definition to state claims against.
-/

/-! ## A192789.P5053063661234371640

`A192787(A000040(n+1))`
-/

namespace A192789.P5053063661234371640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192787 (A000040 (n + 1)).toNat

end

end A192789.P5053063661234371640

/-! ## A192789.P13440055101584871130

`A192787(p?[comp[n²]])`
-/

namespace A192789.P13440055101584871130
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192787 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A192789.P13440055101584871130

/-!
# A192790: Molecular topological index of the Andrásfai graphs.

The programs for A192790, the canonical program `A192790.P7698422218087813221` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192790 has offset 1).

The definition of A192790 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192790.P8062968171137472480

`ogf((4+64x+40x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A192790.P8062968171137472480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 64, 40] [1, -4, 6, -4, 1] n

end

end A192790.P8062968171137472480

namespace A192790

/-- `ogf((4+64x+40x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P8062968171137472480.Spec : Prop :=
  ∀ n, P8062968171137472480.a n = A192790 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8062968171137472480.correct : P8062968171137472480.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192790, Nat.add_sub_cancel, A192790.P8062968171137472480.a, A192790.P7698422218087813221.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192790

/-! ## A192790.P7698422218087813221

`2*(n+1)*(3*(n+1)-2)*(3*(n+1)-1)`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192790

/-- `2*(n+1)*(3*(n+1)-2)*(3*(n+1)-1)` -/
def P7698422218087813221.Spec : Prop :=
  ∀ n, P7698422218087813221.a n = A192790 (n + 1)

theorem P7698422218087813221.correct : P7698422218087813221.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel]

end A192790

/-! ## A192790.P11342110336591739361

`4*C((1+n)*3, 3)`
-/

namespace A192790.P11342110336591739361
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose ((1 + n) * 3) 3

end

end A192790.P11342110336591739361

namespace A192790

/-- `4*C((1+n)*3, 3)` -/
def P11342110336591739361.Spec : Prop :=
  ∀ n, (P11342110336591739361.a n : ℤ) = A192790 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11342110336591739361.correct : P11342110336591739361.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P11342110336591739361.a, A192790.P7698422218087813221.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P8000126473117167255

`∑[4*Δ[C(3*n, 3)]]`
-/

namespace A192790.P8000126473117167255
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n) 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192790.P8000126473117167255

namespace A192790

/-- `∑[4*Δ[C(3*n, 3)]]` -/
def P8000126473117167255.Spec : Prop :=
  ∀ n, P8000126473117167255.a n = A192790 (n + 1)

end A192790

/-! ## A192790.P8076357813005605869

`Δ[4*C(Δ[n*C(n, 2)], 2)]`
-/

namespace A192790.P8076357813005605869
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose n 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A192790.P8076357813005605869

namespace A192790

/-- `Δ[4*C(Δ[n*C(n, 2)], 2)]` -/
def P8076357813005605869.Spec : Prop :=
  ∀ n, P8076357813005605869.a n = A192790 (n + 1)

end A192790

/-! ## A192790.P5230345281581408707

`∑[4*A093485(n)]`
-/

namespace A192790.P5230345281581408707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A093485 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192790.P5230345281581408707

namespace A192790

/-- `∑[4*A093485(n)]` -/
def P5230345281581408707.Spec : Prop :=
  ∀ n, P5230345281581408707.a n = A192790 (n + 1)

end A192790

/-! ## A192790.P10840608733866089113

`2*A054776(n+1)/3`
-/

namespace A192790.P10840608733866089113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A054776 (n + 1) : ℚ) / 3

end

end A192790.P10840608733866089113

namespace A192790

/-- `2*A054776(n+1)/3` -/
def P10840608733866089113.Spec : Prop :=
  ∀ n, P10840608733866089113.a n = (A192790 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10840608733866089113.correct : P10840608733866089113.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P10840608733866089113.a, A192790.P7698422218087813221.a, A054776, A054776.P18099874300018265278.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P826175512424357770

`(n+1)*A144410(n)/2`
-/

namespace A192790.P826175512424357770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A144410 n : ℚ) / 2

end

end A192790.P826175512424357770

namespace A192790

/-- `(n+1)*A144410(n)/2` -/
def P826175512424357770.Spec : Prop :=
  ∀ n, P826175512424357770.a n = (A192790 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P826175512424357770.correct : P826175512424357770.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P826175512424357770.a, A192790.P7698422218087813221.a, A144410, A144410.P8365255097243004447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P14919586848755097406

`lcm(∑[12*n+2], A016957(n))`
-/

namespace A192790.P14919586848755097406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A016957 n)

end

end A192790.P14919586848755097406

namespace A192790

/-- `lcm(∑[12*n+2], A016957(n))` -/
def P14919586848755097406.Spec : Prop :=
  ∀ n, (P14919586848755097406.a n : ℤ) = A192790 (n + 1)

end A192790

/-! ## A192790.P14373006592973170809

`(n+1)*(A001513(n)+3)/2`
-/

namespace A192790.P14373006592973170809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (A001513 n + 3) : ℚ) / 2

end

end A192790.P14373006592973170809

namespace A192790

/-- `(n+1)*(A001513(n)+3)/2` -/
def P14373006592973170809.Spec : Prop :=
  ∀ n, P14373006592973170809.a n = (A192790 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14373006592973170809.correct : P14373006592973170809.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P14373006592973170809.a, A192790.P7698422218087813221.a, A001513, A001513.P5743200650267435422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P11814460303075376521

`A016777(n)*A201279(n)-A016777(n)`
-/

namespace A192790.P11814460303075376521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n * A201279 n - A016777 n

end

end A192790.P11814460303075376521

namespace A192790

/-- `A016777(n)*A201279(n)-A016777(n)` -/
def P11814460303075376521.Spec : Prop :=
  ∀ n, P11814460303075376521.a n = A192790 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11814460303075376521.correct : P11814460303075376521.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P11814460303075376521.a, A192790.P7698422218087813221.a, A016777, A016777.P9931792138852554157.a, A201279, A201279.P16312239377750251695.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P5503978008208212555

`A016933(n)+A016933(n)*A144390(n+1)`
-/

namespace A192790.P5503978008208212555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016933 n + A016933 n * A144390 (n + 1)

end

end A192790.P5503978008208212555

namespace A192790

/-- `A016933(n)+A016933(n)*A144390(n+1)` -/
def P5503978008208212555.Spec : Prop :=
  ∀ n, P5503978008208212555.a n = A192790 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5503978008208212555.correct : P5503978008208212555.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P5503978008208212555.a, A192790.P7698422218087813221.a, A016933, A016933.P15647137774340761443.a, A144390, A144390.P15660437449972073638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P7782580733558921091

`A000326(n+1)*A017581(n)-A000326(n+1)`
-/

namespace A192790.P7782580733558921091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 (n + 1) * A017581 n - A000326 (n + 1)

end

end A192790.P7782580733558921091

namespace A192790

/-- `A000326(n+1)*A017581(n)-A000326(n+1)` -/
def P7782580733558921091.Spec : Prop :=
  ∀ n, P7782580733558921091.a n = A192790 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7782580733558921091.correct : P7782580733558921091.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P7782580733558921091.a, A192790.P7698422218087813221.a, A000326, A000326.P15785277619453972366.a, A017581, A017581.P8854877261644846518.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P6113577411515831487

`Δ[4*A116689(n)]`
-/

namespace A192790.P6113577411515831487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A116689 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192790.P6113577411515831487

namespace A192790

/-- `Δ[4*A116689(n)]` -/
def P6113577411515831487.Spec : Prop :=
  ∀ n, P6113577411515831487.a n = A192790 (n + 1)

end A192790

/-! ## A192790.P15795275181342762830

`Δ[Δ[A152015(n)]²/2]`
-/

namespace A192790.P15795275181342762830
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152015 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) - f2 n) ^ 2 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192790.P15795275181342762830

namespace A192790

/-- `Δ[Δ[A152015(n)]²/2]` -/
def P15795275181342762830.Spec : Prop :=
  ∀ n, P15795275181342762830.a n = (A192790 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15795275181342762830.correct : P15795275181342762830.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P15795275181342762830.f2, A192790.P15795275181342762830.f1, A192790.P15795275181342762830.a, A192790.P7698422218087813221.a, A152015, A152015.P10693124433547333661.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P14432660968875981920

`Δ[(3*n+1)*A007586(n)]`
-/

namespace A192790.P14432660968875981920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 1 : ℤ) * A007586 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192790.P14432660968875981920

namespace A192790

/-- `Δ[(3*n+1)*A007586(n)]` -/
def P14432660968875981920.Spec : Prop :=
  ∀ n, P14432660968875981920.a n = A192790 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14432660968875981920.correct : P14432660968875981920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192790] [A192790.P14432660968875981920.f1, A192790.P14432660968875981920.a, A192790.P7698422218087813221.a] [A007586, A007586.P12384902928216137703.a]

end A192790

/-! ## A192790.P526562218339571444

`lcm(∑[A017569(n)], A139267(n+1))`
-/

namespace A192790.P526562218339571444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017569 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A139267 (n + 1))

end

end A192790.P526562218339571444

namespace A192790

/-- `lcm(∑[A017569(n)], A139267(n+1))` -/
def P526562218339571444.Spec : Prop :=
  ∀ n, (P526562218339571444.a n : ℤ) = A192790 (n + 1)

end A192790

/-! ## A192790.P3494445994859005008

`A008586(n+1)+A001105(n+1)*A008591(n)`
-/

namespace A192790.P3494445994859005008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (n + 1) + A001105 (n + 1) * A008591 n

end

end A192790.P3494445994859005008

namespace A192790

/-- `A008586(n+1)+A001105(n+1)*A008591(n)` -/
def P3494445994859005008.Spec : Prop :=
  ∀ n, P3494445994859005008.a n = A192790 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3494445994859005008.correct : P3494445994859005008.Spec := by
  intro n
  simp only [A192790, Nat.add_sub_cancel, A192790.P3494445994859005008.a, A192790.P7698422218087813221.a, A001105, A001105.P6098599260439307493.a, A008586, A008586.P15642444062404201100.a, A008591, A008591.P8937864482545511630.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192790

/-! ## A192790.P17637076159711951245

`A046092(n+1)+A008586(n)*A022266(n+1)`
-/

namespace A192790.P17637076159711951245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 (n + 1) + A008586 n * A022266 (n + 1)

end

end A192790.P17637076159711951245

namespace A192790

/-- `A046092(n+1)+A008586(n)*A022266(n+1)` -/
def P17637076159711951245.Spec : Prop :=
  ∀ n, P17637076159711951245.a n = A192790 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17637076159711951245.correct : P17637076159711951245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192790] [A192790.P17637076159711951245.a, A192790.P7698422218087813221.a] [A008586, A008586.P15642444062404201100.a, A022266, A022266.P7379945511447748601.a, A046092, A046092.P16411658895297056450.a]

end A192790

/-! ## A192790.P8315965087071076281

`A181617(2*(n+1))+A035006(n+1)`
-/

namespace A192790.P8315965087071076281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181617 (2 * (n + 1)) + A035006 (n + 1)

end

end A192790.P8315965087071076281

namespace A192790

/-- `A181617(2*(n+1))+A035006(n+1)` -/
def P8315965087071076281.Spec : Prop :=
  ∀ n, P8315965087071076281.a n = A192790 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8315965087071076281.correct : P8315965087071076281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192790] [A192790.P8315965087071076281.a, A192790.P7698422218087813221.a] [A035006, A035006.P8233523708171598530.a, A181617, A181617.P16189160245016811923.a]

end A192790

/-!
# A192791: Molecular topological index of the n-antiprism graph.

The programs for A192791, the canonical program `A192791.P14640264182925885651` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192791 has offset 1).

The definition of A192791 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192791.P17092306186075666504

`ogf((40-48x+32x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A192791.P17092306186075666504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [40, -48, 32] [1, -4, 6, -4, 1] n

end

end A192791.P17092306186075666504

namespace A192791

/-- `ogf((40-48x+32x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P17092306186075666504.Spec : Prop :=
  ∀ n, P17092306186075666504.a n = A192791 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17092306186075666504.correct : P17092306186075666504.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192791, Nat.add_sub_cancel, A192791.P17092306186075666504.a, A192791.P14640264182925885651.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192791

/-! ## A192791.P14563364697346846132

`4*(n+1)*((n+1)²+n+1+8)`
-/

namespace A192791.P14563364697346846132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1) * ((n + 1) ^ 2 + (n + 1) + 8)

end

end A192791.P14563364697346846132

namespace A192791

/-- `4*(n+1)*((n+1)²+n+1+8)` -/
def P14563364697346846132.Spec : Prop :=
  ∀ n, (P14563364697346846132.a n : ℤ) = A192791 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P14563364697346846132.correct : P14563364697346846132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A192791, Nat.add_sub_cancel, A192791.P14563364697346846132.a, A192791.P14640264182925885651.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A192791, Nat.add_sub_cancel, A192791.P14563364697346846132.a, A192791.P14640264182925885651.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A192791

/-! ## A192791.P14640264182925885651

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=40, a(1)=112, a(2)=240, a(3)=448`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192791

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P14640264182925885651.Spec : Prop :=
  ∀ n, P14640264182925885651.a n = A192791 (n + 1)

theorem P14640264182925885651.correct : P14640264182925885651.Spec := by
  intro n
  simp only [A192791, Nat.add_sub_cancel]

end A192791

/-! ## A192791.P4229202575291666370

`∑[∑[a(n-1)+24]]` with `a(0)=40, a(1)=32`
-/

namespace A192791.P4229202575291666370
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [40, 32] fun n f2 =>
  f2 (n - 1) + 24

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192791.P4229202575291666370

namespace A192791

/-- `∑[∑[a(n-1)+24]]` -/
def P4229202575291666370.Spec : Prop :=
  ∀ n, (P4229202575291666370.a n : ℤ) = A192791 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4229202575291666370.correct : P4229202575291666370.Spec := by
  sequence_tactic Tactics.keepers_merged [A192791] [A192791.P4229202575291666370.f2, A192791.P4229202575291666370.f1, A192791.P4229202575291666370.a, A192791.P14640264182925885651.a] []

end A192791

/-! ## A192791.P11027553918195514277

`∑[8*(∑[A016777(n)]+4)]`
-/

namespace A192791.P11027553918195514277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (∑ j ∈ Finset.range (n + 1), f2 j + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192791.P11027553918195514277

namespace A192791

/-- `∑[8*(∑[A016777(n)]+4)]` -/
def P11027553918195514277.Spec : Prop :=
  ∀ n, P11027553918195514277.a n = A192791 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11027553918195514277.correct : P11027553918195514277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192791] [A192791.P11027553918195514277.f2, A192791.P11027553918195514277.f1, A192791.P11027553918195514277.a, A192791.P14640264182925885651.a] [A016777, A016777.P9931792138852554157.a]

end A192791

/-! ## A192791.P15366907362698371690

`A167561(n+1)+4*4*(n+1)`
-/

namespace A192791.P15366907362698371690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167561 (n + 1) + (4 * (4 * (n + 1)) : ℤ)

end

end A192791.P15366907362698371690

namespace A192791

/-- `A167561(n+1)+4*4*(n+1)` -/
def P15366907362698371690.Spec : Prop :=
  ∀ n, P15366907362698371690.a n = A192791 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P15366907362698371690.correct : P15366907362698371690.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A192791, Nat.add_sub_cancel, A192791.P15366907362698371690.a, A192791.P14640264182925885651.a, A167561, A167561.P17839987085415951587.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A192791, Nat.add_sub_cancel, A192791.P15366907362698371690.a, A192791.P14640264182925885651.a, A167561, A167561.P17839987085415951587.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A192791

/-! ## A192791.P3555991448127999035

`(n+1)*(A016754(n+1)+32)-(n+1)`
-/

namespace A192791.P3555991448127999035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A016754 (n + 1) + 32) - (n + 1 : ℤ)

end

end A192791.P3555991448127999035

namespace A192791

/-- `(n+1)*(A016754(n+1)+32)-(n+1)` -/
def P3555991448127999035.Spec : Prop :=
  ∀ n, P3555991448127999035.a n = A192791 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3555991448127999035.correct : P3555991448127999035.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A192791, Nat.add_sub_cancel, A192791.P3555991448127999035.a, A192791.P14640264182925885651.a, A016754, A016754.P2987865549988322084.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A192791, Nat.add_sub_cancel, A192791.P3555991448127999035.a, A192791.P14640264182925885651.a, A016754, A016754.P2987865549988322084.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A192791

/-! ## A192791.P16526303262879555462

`∑[A016802(n+1)+33-A016754(n+1)]`
-/

namespace A192791.P16526303262879555462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016802 (n + 1) + (33 - A016754 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192791.P16526303262879555462

namespace A192791

/-- `∑[A016802(n+1)+33-A016754(n+1)]` -/
def P16526303262879555462.Spec : Prop :=
  ∀ n, P16526303262879555462.a n = A192791 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16526303262879555462.correct : P16526303262879555462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192791] [A192791.P16526303262879555462.f1, A192791.P16526303262879555462.a, A192791.P14640264182925885651.a] [A016754, A016754.P2987865549988322084.a, A016802, A016802.P8146297889048034948.a]

end A192791

/-! ## A192791.P4152686290926631053

`(n+1)*A114964(2*n+3)+n+1`
-/

namespace A192791.P4152686290926631053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A114964 (2 * n + 3) + (n + 1 : ℤ)

end

end A192791.P4152686290926631053

namespace A192791

/-- `(n+1)*A114964(2*n+3)+n+1` -/
def P4152686290926631053.Spec : Prop :=
  ∀ n, P4152686290926631053.a n = A192791 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P4152686290926631053.correct : P4152686290926631053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A192791, Nat.add_sub_cancel, A192791.P4152686290926631053.a, A192791.P14640264182925885651.a, A114964, A114964.P7235840719688910436.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A192791, Nat.add_sub_cancel, A192791.P4152686290926631053.a, A192791.P14640264182925885651.a, A114964, A114964.P7235840719688910436.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A192791

/-!
# A192793: Molecular topological indices of the crossed prism graphs.

The programs for A192793, the canonical program `A192793.P50660454118742065` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192793 has offset 1).

The definition of A192793 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192793.P1441120858761087458

`ogf((108-72x+108x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A192793.P1441120858761087458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [108, -72, 108] [1, -4, 6, -4, 1] n

end

end A192793.P1441120858761087458

namespace A192793

/-- `ogf((108-72x+108x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P1441120858761087458.Spec : Prop :=
  ∀ n, P1441120858761087458.a n = A192793 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1441120858761087458.correct : P1441120858761087458.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192793, Nat.add_sub_cancel, A192793.P1441120858761087458.a, A192793.P50660454118742065.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192793

/-! ## A192793.P50660454118742065

`12*(n+1)*(2*(n+1)²+7)`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192793

/-- `12*(n+1)*(2*(n+1)²+7)` -/
def P50660454118742065.Spec : Prop :=
  ∀ n, (P50660454118742065.a n : ℤ) = A192793 (n + 1)

theorem P50660454118742065.correct : P50660454118742065.Spec := by
  intro n
  simp only [A192793, Nat.add_sub_cancel]

end A192793

/-! ## A192793.P9237967377726328003

`Δ[∑[12*n]*A027692(n)]`
-/

namespace A192793.P9237967377726328003
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A027692 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192793.P9237967377726328003

namespace A192793

/-- `Δ[∑[12*n]*A027692(n)]` -/
def P9237967377726328003.Spec : Prop :=
  ∀ n, P9237967377726328003.a n = A192793 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9237967377726328003.correct : P9237967377726328003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192793] [A192793.P9237967377726328003.f2, A192793.P9237967377726328003.f1, A192793.P9237967377726328003.a, A192793.P50660454118742065.a] [A027692, A027692.P12934424659793957535.a]

end A192793

/-! ## A192793.P1121023548572698294

`A180413(n+2)-A162940(2*n+1)`
-/

namespace A192793.P1121023548572698294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180413 (n + 2) - A162940 (2 * n + 1)

end

end A192793.P1121023548572698294

namespace A192793

/-- `A180413(n+2)-A162940(2*n+1)` -/
def P1121023548572698294.Spec : Prop :=
  ∀ n, P1121023548572698294.a n = A192793 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1121023548572698294.correct : P1121023548572698294.Spec := by
  intro n
  simp only [A192793, Nat.add_sub_cancel, A192793.P1121023548572698294.a, A192793.P50660454118742065.a, A162940, A162940.P6076576400821307123.a, A180413, A180413.P18421869834577463688.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A192793

/-! ## A192793.P12141408542889792045

`Δ[12*A014106(A000124(n))]`
-/

namespace A192793.P12141408542889792045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A014106 (A000124 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192793.P12141408542889792045

namespace A192793

/-- `Δ[12*A014106(A000124(n))]` -/
def P12141408542889792045.Spec : Prop :=
  ∀ n, P12141408542889792045.a n = A192793 (n + 1)

end A192793

/-! ## A192793.P17533781894684761566

`Δ[A103115(2*(∑[n]+2))]`
-/

namespace A192793.P17533781894684761566
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103115 (2 * (∑ j ∈ Finset.range (n + 1), f2 j + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192793.P17533781894684761566

namespace A192793

/-- `Δ[A103115(2*(∑[n]+2))]` -/
def P17533781894684761566.Spec : Prop :=
  ∀ n, P17533781894684761566.a n = A192793 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17533781894684761566.correct : P17533781894684761566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192793] [A192793.P17533781894684761566.f2, A192793.P17533781894684761566.f1, A192793.P17533781894684761566.a, A192793.P50660454118742065.a] [A103115, A103115.P1586163232865090376.a]

end A192793

/-! ## A192793.P16250196993027250155

`Δ[A027865(n²+1+n)]`
-/

namespace A192793.P16250196993027250155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027865 (n ^ 2 + 1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192793.P16250196993027250155

namespace A192793

/-- `Δ[A027865(n²+1+n)]` -/
def P16250196993027250155.Spec : Prop :=
  ∀ n, P16250196993027250155.a n = A192793 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16250196993027250155.correct : P16250196993027250155.Spec := by
  intro n
  simp only [A192793, Nat.add_sub_cancel, A192793.P16250196993027250155.f1, A192793.P16250196993027250155.a, A192793.P50660454118742065.a, A027865, A027865.P1460701069745137995.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192793

/-! ## A192793.P3814043619679254874

`Δ[A049598(n²+3+n)]`
-/

namespace A192793.P3814043619679254874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049598 (n ^ 2 + 3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192793.P3814043619679254874

namespace A192793

/-- `Δ[A049598(n²+3+n)]` -/
def P3814043619679254874.Spec : Prop :=
  ∀ n, P3814043619679254874.a n = A192793 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3814043619679254874.correct : P3814043619679254874.Spec := by
  intro n
  simp only [A192793, Nat.add_sub_cancel, A192793.P3814043619679254874.f1, A192793.P3814043619679254874.a, A192793.P50660454118742065.a, A049598, A049598.P15670095646145140517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192793

/-!
# A192794: Numbers k such that k + 2 and k^2 + 4 are primes.

The programs for A192794, there is no canonical definition to state claims against.
-/

/-! ## A192794.P7495219874091988083

`p?[A089747(n+1)+1]-2`
-/

namespace A192794.P7495219874091988083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089747 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A192794.P7495219874091988083

/-! ## A192794.P5562932317395818668

`p?[A007591(n+1)+2]-2`
-/

namespace A192794.P5562932317395818668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A192794.P5562932317395818668

/-! ## A192794.P1348462155664719330

`∩[A007591(n+1), A042991(n+1)-2]`
-/

namespace A192794.P1348462155664719330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042991 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P1348462155664719330

/-! ## A192794.P10097604004592952651

`∩[A007591(n+1), A040179(n+1)-2]`
-/

namespace A192794.P10097604004592952651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P10097604004592952651

/-! ## A192794.P1101936672590847640

`∩[A007591(n+1), A040161(n+1)-2]`
-/

namespace A192794.P1101936672590847640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040161 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P1101936672590847640

/-! ## A192794.P6354200927323602386

`∩[A007591(n+1), A040970(n+1)-2]`
-/

namespace A192794.P6354200927323602386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040970 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P6354200927323602386

/-! ## A192794.P10145852373583997339

`∩[A007591(n+1), A040972(n+1)-2]`
-/

namespace A192794.P10145852373583997339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040972 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P10145852373583997339

/-! ## A192794.P1320038286345123251

`∩[A007591(n+1), A040986(n+1)-2]`
-/

namespace A192794.P1320038286345123251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040986 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P1320038286345123251

/-! ## A192794.P13810094527319059560

`∩[A007591(n+1), A040990(n+1)-2]`
-/

namespace A192794.P13810094527319059560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040990 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P13810094527319059560

/-! ## A192794.P5656174946413732355

`∩[A007591(n+1), A040159(n+1)-2]`
-/

namespace A192794.P5656174946413732355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040159 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P5656174946413732355

/-! ## A192794.P760698314340680100

`∩[A007591(n+1), A040169(n+1)-2]`
-/

namespace A192794.P760698314340680100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040169 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P760698314340680100

/-! ## A192794.P17294743578646920321

`∩[A007591(n+1), A040980(n+1)-2]`
-/

namespace A192794.P17294743578646920321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040980 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P17294743578646920321

/-! ## A192794.P14868125489966648703

`∩[A007591(n+1), A040165(n+1)-2]`
-/

namespace A192794.P14868125489966648703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040165 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P14868125489966648703

/-! ## A192794.P10853849044727632401

`∩[A007591(n+1), A040171(n+1)-2]`
-/

namespace A192794.P10853849044727632401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040171 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P10853849044727632401

/-! ## A192794.P15296846314816040494

`∩[A007591(n+1), A040177(n+1)-2]`
-/

namespace A192794.P15296846314816040494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040177 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P15296846314816040494

/-! ## A192794.P16366149610021909995

`∩[A007591(n+1), A040976(n+1)]`
-/

namespace A192794.P16366149610021909995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P16366149610021909995

/-! ## A192794.P12959365813515231902

`record[A006530(A007591(n+1)+2)]-2`
-/

namespace A192794.P12959365813515231902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A007591 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 2

end

end A192794.P12959365813515231902

/-! ## A192794.P15379504190860929792

`record[A020639(A007591(n+1)+2)-2]`
-/

namespace A192794.P15379504190860929792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A007591 (n + 1) + 2).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192794.P15379504190860929792

/-! ## A192794.P15256014453491301597

`record[A006530(A089747(n+2)+1)]-2`
-/

namespace A192794.P15256014453491301597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A089747 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 2

end

end A192794.P15256014453491301597

/-! ## A192794.P7425250647354106910

`∩[A007591(n+1), A030173(n+1)]`
-/

namespace A192794.P7425250647354106910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030173 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A192794.P7425250647354106910

/-!
# A192795: Number of equivalence classes of permutations under the combined operations of rotating, adding, multiplying, and reversing.

The programs for A192795, there is no canonical definition to state claims against.
-/

/-! ## A192795.P1149912767716119957

`A337144(4-A335813(n))`
-/

namespace A192795.P1149912767716119957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337144 (4 - A335813 n).toNat

end

end A192795.P1149912767716119957

/-! ## A192795.P13999227584948071927

`A274888(2*(∑[n]+1)-A275333(n))`
-/

namespace A192795.P13999227584948071927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274888 (((2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℕ) : ℤ) - A275333 n).toNat

end

end A192795.P13999227584948071927

/-! ## A192795.P8239206363041273388

`A003638(A137828(n)+A007097(n))`
-/

namespace A192795.P8239206363041273388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003638 (A137828 n + A007097 n).toNat

end

end A192795.P8239206363041273388

/-! ## A192795.P3038889098881716934

`A112564(A319646(n)+A026796(n))`
-/

namespace A192795.P3038889098881716934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112564 (A319646 n + A026796 n).toNat

end

end A192795.P3038889098881716934

/-!
# A192796: Molecular topological indices of the crown graphs.

The programs for A192796, the canonical program `A192796.P4390862184938156974` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192796 has offset 1).

The definition of A192796 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192796.P1686749599712832829

`ogf((28x+20x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A192796.P1686749599712832829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 28, 20] [1, -4, 6, -4, 1] n

end

end A192796.P1686749599712832829

namespace A192796

/-- `ogf((28x+20x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P1686749599712832829.Spec : Prop :=
  ∀ n, P1686749599712832829.a n = A192796 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1686749599712832829.correct : P1686749599712832829.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192796, Nat.add_sub_cancel, A192796.P1686749599712832829.a, A192796.P4390862184938156974.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A192796

/-! ## A192796.P4390862184938156974

`2*(n+1)*n*(4*(n+1)-1)`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192796

/-- `2*(n+1)*n*(4*(n+1)-1)` -/
def P4390862184938156974.Spec : Prop :=
  ∀ n, P4390862184938156974.a n = A192796 (n + 1)

theorem P4390862184938156974.correct : P4390862184938156974.Spec := by
  intro n
  simp only [A192796, Nat.add_sub_cancel]

end A192796

/-! ## A192796.P14803473986302824878

`∑[or(4, 24*n)*n]`
-/

namespace A192796.P14803473986302824878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 4 (24 * n) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192796.P14803473986302824878

namespace A192796

/-- `∑[or(4, 24*n)*n]` -/
def P14803473986302824878.Spec : Prop :=
  ∀ n, (P14803473986302824878.a n : ℤ) = A192796 (n + 1)

end A192796

/-! ## A192796.P13823107869502137725

`∑[xor(4, 24*n)*n]`
-/

namespace A192796.P13823107869502137725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 (24 * n) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192796.P13823107869502137725

namespace A192796

/-- `∑[xor(4, 24*n)*n]` -/
def P13823107869502137725.Spec : Prop :=
  ∀ n, (P13823107869502137725.a n : ℤ) = A192796 (n + 1)

end A192796

/-! ## A192796.P9755281579825089646

`C((1+n)*4, 2)*n`
-/

namespace A192796.P9755281579825089646
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((1 + n) * 4) 2 * n

end

end A192796.P9755281579825089646

namespace A192796

/-- `C((1+n)*4, 2)*n` -/
def P9755281579825089646.Spec : Prop :=
  ∀ n, (P9755281579825089646.a n : ℤ) = A192796 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9755281579825089646.correct : P9755281579825089646.Spec := by
  intro n
  simp only [A192796, Nat.add_sub_cancel, A192796.P9755281579825089646.a, A192796.P4390862184938156974.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A192796

/-! ## A192796.P9060138783684221158

`4*∑[lcm(n, 6*n+1)]`
-/

namespace A192796.P9060138783684221158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (6 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192796.P9060138783684221158

namespace A192796

/-- `4*∑[lcm(n, 6*n+1)]` -/
def P9060138783684221158.Spec : Prop :=
  ∀ n, (P9060138783684221158.a n : ℤ) = A192796 (n + 1)

end A192796

/-! ## A192796.P10682817073578720012

`∑[a(n-1)+16]*n` with `a(0)=6`
-/

namespace A192796.P10682817073578720012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) + 16

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * n

end

end A192796.P10682817073578720012

namespace A192796

/-- `∑[a(n-1)+16]*n` -/
def P10682817073578720012.Spec : Prop :=
  ∀ n, (P10682817073578720012.a n : ℤ) = A192796 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10682817073578720012.correct : P10682817073578720012.Spec := by
  sequence_tactic Tactics.keepers_merged [A192796] [A192796.P10682817073578720012.f1, A192796.P10682817073578720012.a, A192796.P4390862184938156974.a] []

end A192796

/-! ## A192796.P393005243921206248

`2*(n²+n)*record[xor(3, n)]`
-/

namespace A192796.P393005243921206248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n ^ 2 + n) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A192796.P393005243921206248

namespace A192796

/-- `2*(n²+n)*record[xor(3, n)]` -/
def P393005243921206248.Spec : Prop :=
  ∀ n, (P393005243921206248.a n : ℤ) = A192796 (n + 1)

end A192796

/-! ## A192796.P5305725348480121843

`lcm((2*n+1)*2*n+n, (n+1)*2*n)`
-/

namespace A192796.P5305725348480121843
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm ((2 * n + 1) * (2 * n) + n) ((n + 1) * (2 * n))

end

end A192796.P5305725348480121843

namespace A192796

/-- `lcm((2*n+1)*2*n+n, (n+1)*2*n)` -/
def P5305725348480121843.Spec : Prop :=
  ∀ n, (P5305725348480121843.a n : ℤ) = A192796 (n + 1)

end A192796

/-! ## A192796.P10632705685326025813

`∑[4*A049453(n)]`
-/

namespace A192796.P10632705685326025813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A049453 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192796.P10632705685326025813

namespace A192796

/-- `∑[4*A049453(n)]` -/
def P10632705685326025813.Spec : Prop :=
  ∀ n, P10632705685326025813.a n = A192796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10632705685326025813.correct : P10632705685326025813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192796] [A192796.P10632705685326025813.f1, A192796.P10632705685326025813.a, A192796.P4390862184938156974.a] [A049453, A049453.P17699736680454431626.a]

end A192796

/-! ## A192796.P5180894272496331990

`A079588(n)-(n+1)`
-/

namespace A192796.P5180894272496331990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079588 n - (n + 1 : ℤ)

end

end A192796.P5180894272496331990

namespace A192796

/-- `A079588(n)-(n+1)` -/
def P5180894272496331990.Spec : Prop :=
  ∀ n, P5180894272496331990.a n = A192796 (n + 1)

end A192796

/-! ## A192796.P7207384255622736716

`n*A181890(n)+n`
-/

namespace A192796.P7207384255622736716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A181890 n + (n : ℤ)

end

end A192796.P7207384255622736716

namespace A192796

/-- `n*A181890(n)+n` -/
def P7207384255622736716.Spec : Prop :=
  ∀ n, P7207384255622736716.a n = A192796 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7207384255622736716.correct : P7207384255622736716.Spec := by
  intro n
  simp only [A192796, Nat.add_sub_cancel, A192796.P7207384255622736716.a, A192796.P4390862184938156974.a, A181890, A181890.P1272920625310695173.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192796

/-! ## A192796.P2533441517610868080

`∑[2*(A194454(n)-1)]`
-/

namespace A192796.P2533441517610868080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A194454 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192796.P2533441517610868080

namespace A192796

/-- `∑[2*(A194454(n)-1)]` -/
def P2533441517610868080.Spec : Prop :=
  ∀ n, P2533441517610868080.a n = A192796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2533441517610868080.correct : P2533441517610868080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192796] [A192796.P2533441517610868080.f1, A192796.P2533441517610868080.a, A192796.P4390862184938156974.a] [A194454, A194454.P11085170661089486753.a]

end A192796

/-! ## A192796.P4009910578867342286

`∑[n*A063140(n+1)]`
-/

namespace A192796.P4009910578867342286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A063140 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192796.P4009910578867342286

namespace A192796

/-- `∑[n*A063140(n+1)]` -/
def P4009910578867342286.Spec : Prop :=
  ∀ n, P4009910578867342286.a n = A192796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4009910578867342286.correct : P4009910578867342286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192796] [A192796.P4009910578867342286.f1, A192796.P4009910578867342286.a, A192796.P4390862184938156974.a] [A063140, A063140.P4768188737432247978.a]

end A192796

/-! ## A192796.P9184360377244832764

`∑[2*(A063436(n)-n)]`
-/

namespace A192796.P9184360377244832764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A063436 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192796.P9184360377244832764

namespace A192796

/-- `∑[2*(A063436(n)-n)]` -/
def P9184360377244832764.Spec : Prop :=
  ∀ n, P9184360377244832764.a n = A192796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9184360377244832764.correct : P9184360377244832764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192796] [A192796.P9184360377244832764.f1, A192796.P9184360377244832764.a, A192796.P4390862184938156974.a] [A063436, A063436.P6856054806736193048.a]

end A192796

/-! ## A192796.P4352243286804456711

`∑[2*n*A017545(n)]`
-/

namespace A192796.P4352243286804456711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * A017545 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192796.P4352243286804456711

namespace A192796

/-- `∑[2*n*A017545(n)]` -/
def P4352243286804456711.Spec : Prop :=
  ∀ n, P4352243286804456711.a n = A192796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4352243286804456711.correct : P4352243286804456711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192796] [A192796.P4352243286804456711.f1, A192796.P4352243286804456711.a, A192796.P4390862184938156974.a] [A017545, A017545.P14965093399951293214.a]

end A192796

/-! ## A192796.P5966830619393340458

`∑[4*n*A016921(n)]`
-/

namespace A192796.P5966830619393340458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) * A016921 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192796.P5966830619393340458

namespace A192796

/-- `∑[4*n*A016921(n)]` -/
def P5966830619393340458.Spec : Prop :=
  ∀ n, P5966830619393340458.a n = A192796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5966830619393340458.correct : P5966830619393340458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192796] [A192796.P5966830619393340458.f1, A192796.P5966830619393340458.a, A192796.P4390862184938156974.a] [A016921, A016921.P18318603358862595186.a]

end A192796

/-! ## A192796.P5279505823423613528

`A100147(n+1)-(n+1)`
-/

namespace A192796.P5279505823423613528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100147 (n + 1) - (n + 1 : ℤ)

end

end A192796.P5279505823423613528

namespace A192796

/-- `A100147(n+1)-(n+1)` -/
def P5279505823423613528.Spec : Prop :=
  ∀ n, P5279505823423613528.a n = A192796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5279505823423613528.correct : P5279505823423613528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192796] [A192796.P5279505823423613528.a, A192796.P4390862184938156974.a] [A100147, A100147.P7949043288334720192.a]

end A192796

/-! ## A192796.P12992986180314837304

`A056220(n)+A016755(n)`
-/

namespace A192796.P12992986180314837304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 n + A016755 n

end

end A192796.P12992986180314837304

namespace A192796

/-- `A056220(n)+A016755(n)` -/
def P12992986180314837304.Spec : Prop :=
  ∀ n, P12992986180314837304.a n = A192796 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12992986180314837304.correct : P12992986180314837304.Spec := by
  intro n
  simp only [A192796, Nat.add_sub_cancel, A192796.P12992986180314837304.a, A192796.P4390862184938156974.a, A016755, A016755.P5941101717872313811.a, A056220, A056220.P5045014962229294692.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192796

/-! ## A192796.P1276699471583424434

`A195027(n)+A144138(n)`
-/

namespace A192796.P1276699471583424434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195027 n + A144138 n

end

end A192796.P1276699471583424434

namespace A192796

/-- `A195027(n)+A144138(n)` -/
def P1276699471583424434.Spec : Prop :=
  ∀ n, P1276699471583424434.a n = A192796 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1276699471583424434.correct : P1276699471583424434.Spec := by
  intro n
  simp only [A192796, Nat.add_sub_cancel, A192796.P1276699471583424434.a, A192796.P4390862184938156974.a, A144138, A144138.P7220908367457548337.a, A195027, A195027.P6256653771461667195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A192796

/-!
# A192797: Molecular topological indices of the cycle graphs.

The programs for A192797, the canonical program `A192797.P4000605185043097898` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192797 has offset 1).

The definition of A192797 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192797.P4000605185043097898

`ogf((4+4x-4x^2+4x^3+4x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192797

/-- `ogf((4+4x-4x^2+4x^3+4x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P4000605185043097898.Spec : Prop :=
  ∀ n, P4000605185043097898.a n = A192797 (n + 1)

theorem P4000605185043097898.correct : P4000605185043097898.Spec := by
  intro n
  simp only [A192797, Nat.add_sub_cancel]

end A192797

/-! ## A192797.P650975185067354010

`(n+1)*(2*(n+1)²+(-1)^(n+1)+15)/4`
-/

namespace A192797.P650975185067354010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((2 * (n + 1) ^ 2 : ℤ) + (-1) ^ (n + 1) + 15) : ℚ) / 4

end

end A192797.P650975185067354010

namespace A192797

/-- `(n+1)*(2*(n+1)²+(-1)^(n+1)+15)/4` -/
def P650975185067354010.Spec : Prop :=
  ∀ n, P650975185067354010.a n = (A192797 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P650975185067354010.correct : P650975185067354010.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192797, Nat.add_sub_cancel, A192797.P650975185067354010.a, A192797.P4000605185043097898.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192797

/-! ## A192797.P9410718644181036247

`2*∑[2+∑[lcm(2, n)]]`
-/

namespace A192797.P9410718644181036247
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192797.P9410718644181036247

namespace A192797

/-- `2*∑[2+∑[lcm(2, n)]]` -/
def P9410718644181036247.Spec : Prop :=
  ∀ n, (P9410718644181036247.a n : ℤ) = A192797 (n + 1)

end A192797

/-! ## A192797.P1918368643932857007

`∑[∑[lcm(4, n+n)]+4]`
-/

namespace A192797.P1918368643932857007
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (n + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192797.P1918368643932857007

namespace A192797

/-- `∑[∑[lcm(4, n+n)]+4]` -/
def P1918368643932857007.Spec : Prop :=
  ∀ n, (P1918368643932857007.a n : ℤ) = A192797 (n + 1)

end A192797

/-! ## A192797.P10541813742372125367

`4*∑[1+∑[gcd(n, ∑[n])]]`
-/

namespace A192797.P10541813742372125367
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192797.P10541813742372125367

namespace A192797

/-- `4*∑[1+∑[gcd(n, ∑[n])]]` -/
def P10541813742372125367.Spec : Prop :=
  ∀ n, (P10541813742372125367.a n : ℤ) = A192797 (n + 1)

end A192797

/-! ## A192797.P16225579028593575098

`(n+1)*∑[a(n-2)+2]` with `a(0)=4, a(1)=2, a(2)=2`
-/

namespace A192797.P16225579028593575098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 2, 2] fun n f1 =>
  f1 (n - 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A192797.P16225579028593575098

namespace A192797

/-- `(n+1)*∑[a(n-2)+2]` -/
def P16225579028593575098.Spec : Prop :=
  ∀ n, (P16225579028593575098.a n : ℤ) = A192797 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16225579028593575098.correct : P16225579028593575098.Spec := by
  sequence_tactic Tactics.keepers_merged [A192797] [A192797.P16225579028593575098.f1, A192797.P16225579028593575098.a, A192797.P4000605185043097898.a] []

end A192797

/-! ## A192797.P7625954891908834488

`∑[A319384(n)+3]`
-/

namespace A192797.P7625954891908834488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319384 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192797.P7625954891908834488

namespace A192797

/-- `∑[A319384(n)+3]` -/
def P7625954891908834488.Spec : Prop :=
  ∀ n, P7625954891908834488.a n = A192797 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7625954891908834488.correct : P7625954891908834488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192797, Nat.add_sub_cancel, A192797.P7625954891908834488.f1, A192797.P7625954891908834488.a, A192797.P4000605185043097898.a, A319384, A319384.P10157944300359546244.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [4, 4, -4, 4, 4] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192797

/-! ## A192797.P16264238835045725108

`∑[4*A319390(n)]`
-/

namespace A192797.P16264238835045725108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A319390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192797.P16264238835045725108

namespace A192797

/-- `∑[4*A319390(n)]` -/
def P16264238835045725108.Spec : Prop :=
  ∀ n, P16264238835045725108.a n = A192797 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16264238835045725108.correct : P16264238835045725108.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192797, Nat.add_sub_cancel, A192797.P16264238835045725108.f1, A192797.P16264238835045725108.a, A192797.P4000605185043097898.a, A319390, A319390.P15060225293002748640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [4, 4, -4, 4, 4] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192797

/-! ## A192797.P12319868752852228369

`∑[A062717(n+1)+4]`
-/

namespace A192797.P12319868752852228369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062717 (n + 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A192797.P12319868752852228369

namespace A192797

/-- `∑[A062717(n+1)+4]` -/
def P12319868752852228369.Spec : Prop :=
  ∀ n, P12319868752852228369.a n = A192797 (n + 1)

end A192797

/-! ## A192797.P10924008757899005982

`A074149(n+1)+3*(n+1)`
-/

namespace A192797.P10924008757899005982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074149 (n + 1) + (3 * (n + 1) : ℤ)

end

end A192797.P10924008757899005982

namespace A192797

/-- `A074149(n+1)+3*(n+1)` -/
def P10924008757899005982.Spec : Prop :=
  ∀ n, P10924008757899005982.a n = A192797 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10924008757899005982.correct : P10924008757899005982.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192797, Nat.add_sub_cancel, A192797.P10924008757899005982.a, A192797.P4000605185043097898.a, A074149, A074149.P9738795167365219013.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [4, 4, -4, 4, 4] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 4, 2, 4, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192797

/-! ## A192797.P16094121124342235426

`(n+1)*(A080827(n+1)+3)`
-/

namespace A192797.P16094121124342235426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A080827 (n + 1) + 3)

end

end A192797.P16094121124342235426

namespace A192797

/-- `(n+1)*(A080827(n+1)+3)` -/
def P16094121124342235426.Spec : Prop :=
  ∀ n, P16094121124342235426.a n = A192797 (n + 1)

end A192797

/-! ## A192797.P3826310484581493393

`2*(n+1)*A290743(n+1)`
-/

namespace A192797.P3826310484581493393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * A290743 (n + 1))

end

end A192797.P3826310484581493393

namespace A192797

/-- `2*(n+1)*A290743(n+1)` -/
def P3826310484581493393.Spec : Prop :=
  ∀ n, P3826310484581493393.a n = A192797 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3826310484581493393.correct : P3826310484581493393.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A192797] [A192797.P3826310484581493393.a, A192797.P4000605185043097898.a] [A290743, A290743.P8327156519044207070.a]

end A192797

/-! ## A192797.P12736033615406007140

`A290743(n+1)*A317440(n+1)`
-/

namespace A192797.P12736033615406007140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290743 (n + 1) * A317440 (n + 1)

end

end A192797.P12736033615406007140

namespace A192797

/-- `A290743(n+1)*A317440(n+1)` -/
def P12736033615406007140.Spec : Prop :=
  ∀ n, P12736033615406007140.a n = A192797 (n + 1)

end A192797

/-! ## A192797.P17381147257798622699

`A055232(n+1)-A212965(n)`
-/

namespace A192797.P17381147257798622699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055232 (n + 1) - A212965 n

end

end A192797.P17381147257798622699

namespace A192797

/-- `A055232(n+1)-A212965(n)` -/
def P17381147257798622699.Spec : Prop :=
  ∀ n, P17381147257798622699.a n = A192797 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17381147257798622699.correct : P17381147257798622699.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192797, Nat.add_sub_cancel, A192797.P17381147257798622699.a, A192797.P4000605185043097898.a, A055232, A055232.P7558294619880354767.a, A212965, A212965.P15082766301879811929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [4, 4, -4, 4, 4] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 2, 3] [1, -3, 2, 2, -3, 1] [1, 1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A192797

/-! ## A192797.P12556822935033776279

`A213399(n+1)+A212975(n)-A213399(n)`
-/

namespace A192797.P12556822935033776279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213399 (n + 1) + (A212975 n - A213399 n)

end

end A192797.P12556822935033776279

namespace A192797

/-- `A213399(n+1)+A212975(n)-A213399(n)` -/
def P12556822935033776279.Spec : Prop :=
  ∀ n, P12556822935033776279.a n = A192797 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12556822935033776279.correct : P12556822935033776279.Spec := by
  sequence_tactic Tactics.window7_closers_references [A192797] [A192797.P12556822935033776279.a, A192797.P4000605185043097898.a] [A212975, A212975.P3093176066139169382.f1, A212975.P3093176066139169382.a, A213399, A213399.P2825780221275054206.a]

end A192797

/-! ## A192797.P3573299169859847418

`A246697(n+1)+A006003(n)-A006003(n+1)`
-/

namespace A192797.P3573299169859847418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246697 (n + 1) + (A006003 n - A006003 (n + 1))

end

end A192797.P3573299169859847418

namespace A192797

/-- `A246697(n+1)+A006003(n)-A006003(n+1)` -/
def P3573299169859847418.Spec : Prop :=
  ∀ n, P3573299169859847418.a n = A192797 (n + 1)

end A192797

/-! ## A192797.P11655988882486027934

`A317614(n+2)-A186423(2*n)`
-/

namespace A192797.P11655988882486027934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317614 (n + 2) - A186423 (2 * n)

end

end A192797.P11655988882486027934

namespace A192797

/-- `A317614(n+2)-A186423(2*n)` -/
def P11655988882486027934.Spec : Prop :=
  ∀ n, P11655988882486027934.a n = A192797 (n + 1)

end A192797

/-!
# A192798: Constant term in the reduction of the n-th Fibonacci polynomial by x^3->x^2+2. See Comments.

The programs for A192798, the canonical program `A192798.P10106109617847757644` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192798 has offset 1).

The definition of A192798 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192798.P3086325526734550612

`ogf((1-x-2x^2+x^3+x^4)/(1-x-3x^2+3x^4-x^5-x^6))`
-/

namespace A192798.P3086325526734550612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -2, 1, 1] [1, -1, -3, 0, 3, -1, -1] n

end

end A192798.P3086325526734550612

namespace A192798

/-- `ogf((1-x-2x^2+x^3+x^4)/(1-x-3x^2+3x^4-x^5-x^6))` -/
def P3086325526734550612.Spec : Prop :=
  ∀ n, P3086325526734550612.a n = A192798 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3086325526734550612.correct : P3086325526734550612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192798, Nat.add_sub_cancel, A192798.P3086325526734550612.a, A192798.P10106109617847757644.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192798

/-! ## A192798.P10106109617847757644

`a(n-1)+3*a(n-2)-3*a(n-4)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2, a(4)=3, a(5)=10`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192798

/-- `a(n-1)+3*a(n-2)-3*a(n-4)+a(n-5)+a(n-6)` -/
def P10106109617847757644.Spec : Prop :=
  ∀ n, P10106109617847757644.a n = A192798 (n + 1)

theorem P10106109617847757644.correct : P10106109617847757644.Spec := by
  intro n
  simp only [A192798, Nat.add_sub_cancel]

end A192798

/-! ## A192798.P11925178118606425522

`A192799(n+2)-A192799(A028310(n))`
-/

namespace A192798.P11925178118606425522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192799 (n + 2) - A192799 (A028310 n).toNat

end

end A192798.P11925178118606425522

namespace A192798

/-- `A192799(n+2)-A192799(A028310(n))` -/
def P11925178118606425522.Spec : Prop :=
  ∀ n, P11925178118606425522.a n = A192798 (n + 1)

end A192798

/-! ## A192798.P3198162156068476352

`Δ[A192799(n+1)+A192799(A028310(n))]`
-/

namespace A192798.P3198162156068476352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192799 (n + 1) + A192799 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A192798.P3198162156068476352

namespace A192798

/-- `Δ[A192799(n+1)+A192799(A028310(n))]` -/
def P3198162156068476352.Spec : Prop :=
  ∀ n, P3198162156068476352.a n = A192798 (n + 1)

end A192798

/-!
# A192799: Coefficient of x in the reduction of the n-th Fibonacci polynomial by x^3->x^2+2.

The programs for A192799, the canonical program `A192799.P14849266154241046476` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A192799 has offset 1).

The definition of A192799 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A192799.P6932991684110394042

`ogf((x-x^2-x^3)/(1-x-3x^2+3x^4-x^5-x^6))`
-/

namespace A192799.P6932991684110394042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, -1] [1, -1, -3, 0, 3, -1, -1] n

end

end A192799.P6932991684110394042

namespace A192799

/-- `ogf((x-x^2-x^3)/(1-x-3x^2+3x^4-x^5-x^6))` -/
def P6932991684110394042.Spec : Prop :=
  ∀ n, P6932991684110394042.a n = A192799 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6932991684110394042.correct : P6932991684110394042.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A192799, Nat.add_sub_cancel, A192799.P6932991684110394042.a, A192799.P14849266154241046476.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A192799

/-! ## A192799.P14849266154241046476

`a(n-1)+3*a(n-2)-3*a(n-4)+a(n-5)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=2, a(4)=2, a(5)=5`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A192799

/-- `a(n-1)+3*a(n-2)-3*a(n-4)+a(n-5)+a(n-6)` -/
def P14849266154241046476.Spec : Prop :=
  ∀ n, P14849266154241046476.a n = A192799 (n + 1)

theorem P14849266154241046476.correct : P14849266154241046476.Spec := by
  intro n
  simp only [A192799, Nat.add_sub_cancel]

end A192799

/-! ## A192799.P5452735454175472637

`A192798(n)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A192799.P5452735454175472637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A192798 n + a (n - 2)

end

end A192799.P5452735454175472637

namespace A192799

/-- `A192798(n)+a(n-2)` -/
def P5452735454175472637.Spec : Prop :=
  ∀ n, P5452735454175472637.a n = A192799 (n + 1)

end A192799

/-! ## A192799.P11026186840373945681

`Δ[A192800(n+1)]-A192800(A028310(n))`
-/

namespace A192799.P11026186840373945681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A192800 (A028310 n).toNat

end

end A192799.P11026186840373945681

namespace A192799

/-- `Δ[A192800(n+1)]-A192800(A028310(n))` -/
def P11026186840373945681.Spec : Prop :=
  ∀ n, P11026186840373945681.a n = A192799 (n + 1)

end A192799

/-! ## A192799.P12082291749292567419

`A115318(A068011(n))-A289978(n)`
-/

namespace A192799.P12082291749292567419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115318 (A068011 n).toNat - A289978 n

end

end A192799.P12082291749292567419

namespace A192799

/-- `A115318(A068011(n))-A289978(n)` -/
def P12082291749292567419.Spec : Prop :=
  ∀ n, P12082291749292567419.a n = A192799 (n + 1)

end A192799

