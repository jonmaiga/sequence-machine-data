import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C011
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C003
import Seq.B004.C000
import Seq.Opaque.C000
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C015
import Seq.Opaque.C018
import Seq.Opaque.C021
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A223300: 4X4X4 triangular graph coloring a rectangular array: number of nX3 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223300, there is no canonical definition to state claims against.
-/

/-! ## A223300.P16782756811801701442

`A223305(∑[n+2]+4)`
-/

namespace A223300.P16782756811801701442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223300.P16782756811801701442

/-! ## A223300.P5970203548895705312

`record[A223305(A198464(n+1))]`
-/

namespace A223300.P5970203548895705312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223300.P5970203548895705312

/-!
# A223301: 4X4X4 triangular graph coloring a rectangular array: number of nX4 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223301, there is no canonical definition to state claims against.
-/

/-! ## A223301.P10079698746713688558

`A223305(A052905(n)+9)`
-/

namespace A223301.P10079698746713688558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (A052905 n + 9).toNat

end

end A223301.P10079698746713688558

/-! ## A223301.P6149339387100650497

`A223305(A141214(n+1))`
-/

namespace A223301.P6149339387100650497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (A141214 (n + 1)).toNat

end

end A223301.P6149339387100650497

/-!
# A223302: 4X4X4 triangular graph coloring a rectangular array: number of nX5 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223302, there is no canonical definition to state claims against.
-/

/-! ## A223302.P8540347009700951981

`A223305(A155212(n)+13)`
-/

namespace A223302.P8540347009700951981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (A155212 n + 13).toNat

end

end A223302.P8540347009700951981

/-! ## A223302.P4419490680128154307

`A223305(Δ[A264443(n)])`
-/

namespace A223302.P4419490680128154307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (f1 (n + 1) - f1 n).toNat

end

end A223302.P4419490680128154307

/-!
# A223303: 4X4X4 triangular graph coloring a rectangular array: number of nX6 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223303, there is no canonical definition to state claims against.
-/

/-! ## A223303.P18186961356249141240

`A223305(Δ[A264443(n)]+10)`
-/

namespace A223303.P18186961356249141240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (f1 (n + 1) - f1 n + 10).toNat

end

end A223303.P18186961356249141240

/-! ## A223303.P14030574207977335300

`A223305(A374007(n+1))`
-/

namespace A223303.P14030574207977335300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (A374007 (n + 1)).toNat

end

end A223303.P14030574207977335300

/-!
# A223304: 4X4X4 triangular graph coloring a rectangular array: number of nX7 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223304, there is no canonical definition to state claims against.
-/

/-! ## A223304.P4762195424578249429

`A223305(eq[6, A002262(n)]+1)`
-/

namespace A223304.P4762195424578249429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A223304.P4762195424578249429

/-!
# A223305: T(n,k)=4X4X4 triangular graph coloring a rectangular array: number of nXk 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223305, there is no canonical definition to state claims against.
-/

/-! ## A223305.P17735467346465023512

`A081449(A000041(n))%A262107(n+1)`
-/

namespace A223305.P17735467346465023512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A081449 (A000041 n).toNat) (A262107 (n + 1))

end

end A223305.P17735467346465023512

/-! ## A223305.P15140609931426497040

`A081449(A347573(n))%A262107(n+1)`
-/

namespace A223305.P15140609931426497040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A081449 (A347573 (n + 21)).toNat) (A262107 (n + 1))

end

end A223305.P15140609931426497040

/-!
# A223306: Number of nX3 0..2 arrays with every row least squares fitting to a positive slope straight line and every column least squares fitting to a zero or positive slope straight line, with a single point array taken as having zero slope.

The programs for A223306, there is no canonical definition to state claims against.
-/

/-! ## A223306.P10859129672501029694

`A222856(n+1)*A223044(n+1)`
-/

namespace A223306.P10859129672501029694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222856 (n + 1) * A223044 (n + 1)

end

end A223306.P10859129672501029694

/-! ## A223306.P13445866787465468786

`A222857(n+1)/A222855(n+1)*A223044(n+1)`
-/

namespace A223306.P13445866787465468786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222857 (n + 1) : ℚ) / (A222855 (n + 1) : ℚ) * (A223044 (n + 1) : ℚ)

end

end A223306.P13445866787465468786

/-! ## A223306.P9701294424962441606

`A222857(n+1)/(2^n+A222955(n+1)/2)*A223044(n+1)`
-/

namespace A223306.P9701294424962441606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222857 (n + 1) : ℚ) / ((2 ^ n : ℚ) + (A222955 (n + 1) : ℚ) / 2) * (A223044 (n + 1) : ℚ)

end

end A223306.P9701294424962441606

/-! ## A223306.P15841853436411114256

`A222857(n+1)/(A133406(n+1)+A000079(n))*A223044(n+1)`
-/

namespace A223306.P15841853436411114256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222857 (n + 1) : ℚ) / (A133406 (n + 1) + A000079 n : ℚ) * (A223044 (n + 1) : ℚ)

end

end A223306.P15841853436411114256

/-! ## A223306.P14908571482779517024

`A222856(n+1)/A223045(n+1)*A223046(n+1)`
-/

namespace A223306.P14908571482779517024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222856 (n + 1) : ℚ) / (A223045 (n + 1) : ℚ) * (A223046 (n + 1) : ℚ)

end

end A223306.P14908571482779517024

/-!
# A223307: Number of nX4 0..2 arrays with every row least squares fitting to a positive slope straight line and every column least squares fitting to a zero or positive slope straight line, with a single point array taken as having zero slope.

The programs for A223307, there is no canonical definition to state claims against.
-/

/-! ## A223307.P8823223938506408448

`A223309(∑[n+3]+1)`
-/

namespace A223307.P8823223938506408448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223309 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223307.P8823223938506408448

/-!
# A223308: Number of nX5 0..2 arrays with every row least squares fitting to a positive slope straight line and every column least squares fitting to a zero or positive slope straight line, with a single point array taken as having zero slope.

The programs for A223308, there is no canonical definition to state claims against.
-/

/-! ## A223308.P1197591780725855900

`A223309(A141214(n+1))`
-/

namespace A223308.P1197591780725855900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223309 (A141214 (n + 1)).toNat

end

end A223308.P1197591780725855900

/-!
# A223310: Number of 1X(n+1) 0..2 arrays with every row least squares fitting to a positive slope straight line and every column least squares fitting to a zero or positive slope straight line, with a single point array taken as having zero slope.

The programs for A223310, there is no canonical definition to state claims against.
-/

/-! ## A223310.P9892546615187873201

`3^(n+2)-A223044(n+2)`
-/

namespace A223310.P9892546615187873201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 2) : ℤ) - A223044 (n + 2)

end

end A223310.P9892546615187873201

/-! ## A223310.P6198514917417911325

`A222844(n+1)/A222843(n+1)`
-/

namespace A223310.P6198514917417911325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222844 (n + 1) : ℚ) / (A222843 (n + 1) : ℚ)

end

end A223310.P6198514917417911325

/-! ## A223310.P9521351765550120789

`A222844(n+1)*A222970(n+1)/A222971(n+1)`
-/

namespace A223310.P9521351765550120789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222844 (n + 1) * A222970 (n + 1) : ℚ) / (A222971 (n + 1) : ℚ)

end

end A223310.P9521351765550120789

/-! ## A223310.P15877177220860463678

`A222844(n+1)/abs(A222971(n+1)/(2^(n+1)-A133406(n+2)))`
-/

namespace A223310.P15877177220860463678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222844 (n + 1) : ℚ) / |(A222971 (n + 1) : ℚ) / ((2 ^ (n + 1) : ℤ) - A133406 (n + 2) : ℚ)|

end

end A223310.P15877177220860463678

/-! ## A223310.P13101587353947847297

`A222844(n+1)/abs(A222971(n+1)/(2^(n+2)-A222855(n+2)))`
-/

namespace A223310.P13101587353947847297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222844 (n + 1) : ℚ) / |(A222971 (n + 1) : ℚ) / ((2 ^ (n + 2) : ℤ) - A222855 (n + 2) : ℚ)|

end

end A223310.P13101587353947847297

/-!
# A223311: Number of 3X(n+1) 0..2 arrays with every row least squares fitting to a positive slope straight line and every column least squares fitting to a zero or positive slope straight line, with a single point array taken as having zero slope.

The programs for A223311, there is no canonical definition to state claims against.
-/

/-! ## A223311.P10656999282519258124

`A222925(n+1)*A223310(n+1)`
-/

namespace A223311.P10656999282519258124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222925 (n + 1) * A223310 (n + 1)

end

end A223311.P10656999282519258124

/-! ## A223311.P13350128043890033469

`A222925(n+1)*A223309(∑[n]+1)`
-/

namespace A223311.P13350128043890033469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222925 (n + 1) * A223309 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223311.P13350128043890033469

/-! ## A223311.P8453216236183958432

`A222929(∑[n]+1)*A223310(n+1)`
-/

namespace A223311.P8453216236183958432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222929 (∑ j ∈ Finset.range (n + 1), f1 j + 1) * A223310 (n + 1)

end

end A223311.P8453216236183958432

/-! ## A223311.P12692216798735813234

`(3^(n+2)-A223044(n+2))*A222925(n+1)`
-/

namespace A223311.P12692216798735813234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 ^ (n + 2) : ℤ) - A223044 (n + 2)) * A222925 (n + 1)

end

end A223311.P12692216798735813234

/-! ## A223311.P5410283924078855998

`A222929(∑[n]+1)*A223309(A000124(n))`
-/

namespace A223311.P5410283924078855998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222929 (∑ j ∈ Finset.range (n + 1), f1 j + 1) * A223309 (A000124 n).toNat

end

end A223311.P5410283924078855998

/-!
# A223312: Number of nX3 0..1 arrays with successive rows and columns fitting to straight lines with nondecreasing slope, with a single point array taken as having zero slope.

The programs for A223312, there is no canonical definition to state claims against.
-/

/-! ## A223312.P10549773580558204863

`A223317(∑[n+2]+4)`
-/

namespace A223312.P10549773580558204863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223317 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223312.P10549773580558204863

/-!
# A223313: Number of n X 4 0..1 arrays with successive rows and columns fitting to straight lines with nondecreasing slope, with a single point array taken as having zero slope.

The programs for A223313, there is no canonical definition to state claims against.
-/

/-! ## A223313.P9855127909081661134

`A223317(A374004(n+1))`
-/

namespace A223313.P9855127909081661134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223317 (A374004 (n + 1)).toNat

end

end A223313.P9855127909081661134

/-! ## A223313.P2676647144916244092

`A223317(A141214(n+1))`
-/

namespace A223313.P2676647144916244092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223317 (A141214 (n + 1)).toNat

end

end A223313.P2676647144916244092

/-!
# A223314: Number of nX5 0..1 arrays with successive rows and columns fitting to straight lines with nondecreasing slope, with a single point array taken as having zero slope.

The programs for A223314, there is no canonical definition to state claims against.
-/

/-! ## A223314.P4206469284976870194

`A223317(A374005(n+1))`
-/

namespace A223314.P4206469284976870194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223317 (A374005 (n + 1)).toNat

end

end A223314.P4206469284976870194

/-!
# A223315: Number of nX6 0..1 arrays with successive rows and columns fitting to straight lines with nondecreasing slope, with a single point array taken as having zero slope.

The programs for A223315, there is no canonical definition to state claims against.
-/

/-! ## A223315.P14501842185132858443

`A223317(A374007(n+1))`
-/

namespace A223315.P14501842185132858443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223317 (A374007 (n + 1)).toNat

end

end A223315.P14501842185132858443

/-!
# A223316: Number of nX7 0..1 arrays with successive rows and columns fitting to straight lines with nondecreasing slope, with a single point array taken as having zero slope.

The programs for A223316, there is no canonical definition to state claims against.
-/

/-! ## A223316.P11027039740715473416

`A223317(A374008(n+1))`
-/

namespace A223316.P11027039740715473416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223317 (A374008 (n + 1)).toNat

end

end A223316.P11027039740715473416

/-!
# A223317: T(n,k)=Number of nXk 0..1 arrays with successive rows and columns fitting to straight lines with nondecreasing slope, with a single point array taken as having zero slope.

The programs for A223317, there is no canonical definition to state claims against.
-/

/-! ## A223317.P14359913932875491013

`A202873(n+1)+A114294(A223256(n))`
-/

namespace A223317.P14359913932875491013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202873 (n + 1) + A114294 (A223256 n).toNat

end

end A223317.P14359913932875491013

/-! ## A223317.P4360886381972427843

`ceil(A157933(n)+acot(A128675(n+1)))`
-/

namespace A223317.P4360886381972427843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157933 n : ℝ) + SequenceMachineLib.acot (A128675 (n + 1) : ℝ)⌉

end

end A223317.P4360886381972427843

/-! ## A223317.P13940254933823967651

`A157933(n)-(A112919(2*n+7)-1)`
-/

namespace A223317.P13940254933823967651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157933 n - (A112919 (2 * n + 7) - 1)

end

end A223317.P13940254933823967651

/-! ## A223317.P13961627114636019728

`A157933(n)+A054977(lcm(4, 2^(n+2))-(n+3))`
-/

namespace A223317.P13961627114636019728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157933 n + A054977 (Nat.lcm 4 (2 ^ (n + 2)) - (n + 3))

end

end A223317.P13961627114636019728

/-! ## A223317.P17727777023436473462

`A157933(n)+A054977(abs(or(n+3, -2^(n+2))))`
-/

namespace A223317.P17727777023436473462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157933 n + A054977 |Int.lor (n + 3 : ℤ) (-(2 ^ (n + 2) : ℤ))|.toNat

end

end A223317.P17727777023436473462

/-!
# A223318: Rolling icosahedron footprints: number of n X 5 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223318, there is no canonical definition to state claims against.
-/

/-! ## A223318.P3838097721901769673

`A223321(Δ[A264443(n)])`
-/

namespace A223318.P3838097721901769673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223321 (f1 (n + 1) - f1 n).toNat

end

end A223318.P3838097721901769673

/-!
# A223319: Rolling icosahedron footprints: number of n X 6 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223319, there is no canonical definition to state claims against.
-/

/-! ## A223319.P15983986977402081776

`A223321(A052905(n+3))`
-/

namespace A223319.P15983986977402081776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223321 (A052905 (n + 3)).toNat

end

end A223319.P15983986977402081776

/-!
# A223320: Rolling icosahedron footprints: number of nX7 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223320, there is no canonical definition to state claims against.
-/

/-! ## A223320.P8715132157886893494

`A223321(A000217(n+6)+n+1)`
-/

namespace A223320.P8715132157886893494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223321 (A000217 (n + 6) + (n + 1 : ℤ)).toNat

end

end A223320.P8715132157886893494

/-!
# A223321: T(n,k)=Rolling icosahedron footprints: number of nXk 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223321, there is no canonical definition to state claims against.
-/

/-! ## A223321.P18157436661696134576

`A186746(A055998(n))+A038254(n)`
-/

namespace A223321.P18157436661696134576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186746 (A055998 n).toNat + A038254 n

end

end A223321.P18157436661696134576

/-! ## A223321.P3976810675308343152

`A061391(A166920(n)+A098627(n))`
-/

namespace A223321.P3976810675308343152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061391 (A166920 n + A098627 n).toNat

end

end A223321.P3976810675308343152

/-! ## A223321.P5516759725892851961

`or(A038254(n), A056250(A173882(n)))`
-/

namespace A223321.P5516759725892851961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A038254 n) (A056250 (A173882 n).toNat)

end

end A223321.P5516759725892851961

/-!
# A223322: Rolling icosahedron footprints: number of 2 X n 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223322, there is no canonical definition to state claims against.
-/

/-! ## A223322.P3480142647665184465

`ogf((12-31x)/(1-13x))`
-/

namespace A223322.P3480142647665184465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -31] [1, -13] n

end

end A223322.P3480142647665184465

/-! ## A223322.P8286597565386800403

`13*a(n-1)` with `a(0)=12, a(1)=125`
-/

namespace A223322.P8286597565386800403
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [12, 125] fun n a =>
  13 * a (n - 1)

end

end A223322.P8286597565386800403

/-! ## A223322.P15018508983193450343

`A223321(∑[n+1]+2)`
-/

namespace A223322.P15018508983193450343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223321 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223322.P15018508983193450343

/-! ## A223322.P15580672135885013240

`record[gcd(A025581(n), A223321(n+3))]`
-/

namespace A223322.P15580672135885013240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A223321 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223322.P15580672135885013240

/-!
# A223323: Rolling icosahedron footprints: number of 3 X n 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223323, there is no canonical definition to state claims against.
-/

/-! ## A223323.P6367511041382129079

`A223321(∑[n+2]+4)`
-/

namespace A223323.P6367511041382129079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223321 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223323.P6367511041382129079

/-!
# A223324: Rolling icosahedron footprints: number of 4Xn 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223324, there is no canonical definition to state claims against.
-/

/-! ## A223324.P5702222789768143028

`A223321(A141214(n)+7)`
-/

namespace A223324.P5702222789768143028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223321 (A141214 n + 7).toNat

end

end A223324.P5702222789768143028

/-!
# A223325: Rolling icosahedron footprints: number of 5Xn 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223325, there is no canonical definition to state claims against.
-/

/-! ## A223325.P14537570474326017288

`A223321(A155212(n)+13)`
-/

namespace A223325.P14537570474326017288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223321 (A155212 n + 13).toNat

end

end A223325.P14537570474326017288

/-!
# A223326: Rolling icosahedron footprints: number of 6Xn 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223326, there is no canonical definition to state claims against.
-/

/-! ## A223326.P7288939857692470473

`A223321(A000217(n+6)-n)`
-/

namespace A223326.P7288939857692470473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223321 (A000217 (n + 6) - (n : ℤ)).toNat

end

end A223326.P7288939857692470473

/-!
# A223327: Rolling cube footprints: number of n X n 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223327, there is no canonical definition to state claims against.
-/

/-! ## A223327.P10207847642618625324

`2*A233076(n+1)-1`
-/

namespace A223327.P10207847642618625324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A233076 (n + 1) - 1

end

end A223327.P10207847642618625324

/-! ## A223327.P16997936956020140113

`A223331((n+1)²+n²)`
-/

namespace A223327.P16997936956020140113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 ((n + 1) ^ 2 + n ^ 2)

end

end A223327.P16997936956020140113

/-!
# A223328: Rolling cube footprints: number of n X 5 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223328, there is no canonical definition to state claims against.
-/

/-! ## A223328.P9769208764119761996

`ogf((81-216x)/(1-117x+294x^2))`
-/

namespace A223328.P9769208764119761996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [81, -216] [1, -117, 294] n

end

end A223328.P9769208764119761996

/-! ## A223328.P6959023725657266033

`2*A233079(n+1)-1`
-/

namespace A223328.P6959023725657266033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A233079 (n + 1) - 1

end

end A223328.P6959023725657266033

/-! ## A223328.P14750807939233951391

`A223331(A046691(n+3))`
-/

namespace A223328.P14750807939233951391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 (A046691 (n + 3)).toNat

end

end A223328.P14750807939233951391

/-!
# A223329: Rolling cube footprints: number of n X 6 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223329, there is no canonical definition to state claims against.
-/

/-! ## A223329.P7247024720833541802

`2*A233080(n+1)-1`
-/

namespace A223329.P7247024720833541802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A233080 (n + 1) - 1

end

end A223329.P7247024720833541802

/-! ## A223329.P12197619589233948745

`A223331(A000096(n+5)-4)`
-/

namespace A223329.P12197619589233948745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 (A000096 (n + 5) - 4).toNat

end

end A223329.P12197619589233948745

/-!
# A223330: Rolling cube footprints: number of nX7 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223330, there is no canonical definition to state claims against.
-/

/-! ## A223330.P11301736999399129580

`2*A233081(n+1)-1`
-/

namespace A223330.P11301736999399129580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A233081 (n + 1) - 1

end

end A223330.P11301736999399129580

/-! ## A223330.P13118243747016741028

`A223331(A000124(n+6)+n)`
-/

namespace A223330.P13118243747016741028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 (A000124 (n + 6) + (n : ℤ)).toNat

end

end A223330.P13118243747016741028

/-!
# A223332: Rolling cube footprints: number of 3 X n 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223332, there is no canonical definition to state claims against.
-/

/-! ## A223332.P15126827541137291478

`A223331(∑[n+2]+4)`
-/

namespace A223332.P15126827541137291478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223332.P15126827541137291478

/-!
# A223333: Rolling cube footprints: number of 4 X n 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223333, there is no canonical definition to state claims against.
-/

/-! ## A223333.P142877549625872801

`A223331(A141214(n)+7)`
-/

namespace A223333.P142877549625872801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 (A141214 n + 7).toNat

end

end A223333.P142877549625872801

/-!
# A223334: Rolling cube footprints: number of 5Xn 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223334, there is no canonical definition to state claims against.
-/

/-! ## A223334.P18042424645141272999

`A223331(A167499(n+3))`
-/

namespace A223334.P18042424645141272999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 (A167499 (n + 3)).toNat

end

end A223334.P18042424645141272999

/-!
# A223335: Rolling cube footprints: number of 6 X n 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223335, there is no canonical definition to state claims against.
-/

/-! ## A223335.P4560307976330618187

`A223331(∑[n+5]+16)`
-/

namespace A223335.P4560307976330618187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A223335.P4560307976330618187

/-!
# A223336: Rolling cube footprints: number of 7Xn 0..7 arrays starting with 0 where 0..7 label vertices of a cube and every array movement to a horizontal or antidiagonal neighbor moves along a corresponding cube edge.

The programs for A223336, there is no canonical definition to state claims against.
-/

/-! ## A223336.P15398813862813023297

`A223331(A166136(n+5)+1)`
-/

namespace A223336.P15398813862813023297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223331 (A166136 (n + 5) + 1).toNat

end

end A223336.P15398813862813023297

/-!
# A223337: 5 X 5 X 5 triangular graph coloring a rectangular array: number of n X 1 0..14 arrays where 0..14 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 6,10 6,11 7,11 10,11 7,12 8,12 11,12 11,12 8,13 9,13 12,13 9,14 13,14 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223337, the canonical program `A223337.P2831077391564944027` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223337 has offset 1).

The definition of A223337 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 152 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223337.P2862039813992310279

`ogf((15-36x^2)/(1-4x-4x^2+8x^3))`
-/

namespace A223337.P2862039813992310279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [15, 0, -36] [1, -4, -4, 8] n

end

end A223337.P2862039813992310279

namespace A223337

/-- `ogf((15-36x^2)/(1-4x-4x^2+8x^3))` -/
def P2862039813992310279.Spec : Prop :=
  ∀ n, P2862039813992310279.a n = A223337 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2862039813992310279.correct : P2862039813992310279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223337, Nat.add_sub_cancel, A223337.P2862039813992310279.a, A223337.P2831077391564944027.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223337

/-! ## A223337.P2831077391564944027

`4*a(n-1)+4*a(n-2)-8*a(n-3)` with `a(0)=15, a(1)=60, a(2)=264`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223337

/-- `4*a(n-1)+4*a(n-2)-8*a(n-3)` -/
def P2831077391564944027.Spec : Prop :=
  ∀ n, P2831077391564944027.a n = A223337 (n + 1)

theorem P2831077391564944027.correct : P2831077391564944027.Spec := by
  intro n
  simp only [A223337, Nat.add_sub_cancel]

end A223337

/-! ## A223337.P10060242919880995718

`A223344(∑[n]+1)`
-/

namespace A223337.P10060242919880995718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223337.P10060242919880995718

namespace A223337

/-- `A223344(∑[n]+1)` -/
def P10060242919880995718.Spec : Prop :=
  ∀ n, P10060242919880995718.a n = A223337 (n + 1)

end A223337

/-! ## A223337.P3871001783017915936

`record[A010054(n)*A223344(n+1)]`
-/

namespace A223337.P3871001783017915936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A223344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223337.P3871001783017915936

namespace A223337

/-- `record[A010054(n)*A223344(n+1)]` -/
def P3871001783017915936.Spec : Prop :=
  ∀ n, P3871001783017915936.a n = A223337 (n + 1)

end A223337

/-!
# A223338: 5 X 5 X 5 triangular graph coloring a rectangular array: number of n X 2 0..14 arrays where 0..14 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 6,10 6,11 7,11 10,11 7,12 8,12 11,12 11,12 8,13 9,13 12,13 9,14 13,14 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223338, there is no canonical definition to state claims against.
-/

/-! ## A223338.P4939642402555023158

`ogf((60-168x-600x^2+60x^3+492x^4-24x^5)/(1-13x+11x^2+94x^3+7x^4-79x^5+3x^6))`
-/

namespace A223338.P4939642402555023158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [60, -168, -600, 60, 492, -24] [1, -13, 11, 94, 7, -79, 3] n

end

end A223338.P4939642402555023158

/-! ## A223338.P16734251838865730325

`A223344(∑[n+1]+2)`
-/

namespace A223338.P16734251838865730325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223338.P16734251838865730325

/-! ## A223338.P2711856593000398502

`record[A223344(A008795(n)+2)]`
-/

namespace A223338.P2711856593000398502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (A008795 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223338.P2711856593000398502

/-! ## A223338.P13995035845817031517

`record[A010054(n)*A223344(n+2)]`
-/

namespace A223338.P13995035845817031517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A223344 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223338.P13995035845817031517

/-! ## A223338.P13653941035530813183

`record[gcd(A002262(n), A223344(n+2))]`
-/

namespace A223338.P13653941035530813183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A223344 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223338.P13653941035530813183

/-!
# A223339: 5X5X5 triangular graph coloring a rectangular array: number of nX3 0..14 arrays where 0..14 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 6,10 6,11 7,11 10,11 7,12 8,12 11,12 11,12 8,13 9,13 12,13 9,14 13,14 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223339, there is no canonical definition to state claims against.
-/

/-! ## A223339.P10069928827191371653

`A223344(∑[n+2]+4)`
-/

namespace A223339.P10069928827191371653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223339.P10069928827191371653

/-! ## A223339.P7481964708747058344

`record[A223344(A008795(n)+3)]`
-/

namespace A223339.P7481964708747058344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (A008795 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223339.P7481964708747058344

/-!
# A223340: 5 X 5 X 5 triangular graph coloring a rectangular array: number of n X 4 0..14 arrays where 0..14 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 6,10 6,11 7,11 10,11 7,12 8,12 11,12 11,12 8,13 9,13 12,13 9,14 13,14 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223340, there is no canonical definition to state claims against.
-/

/-! ## A223340.P13412392096205205391

`A223344(A374004(n+1))`
-/

namespace A223340.P13412392096205205391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (A374004 (n + 1)).toNat

end

end A223340.P13412392096205205391

/-! ## A223340.P17520337876229203247

`A223344(A141214(n+1))`
-/

namespace A223340.P17520337876229203247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (A141214 (n + 1)).toNat

end

end A223340.P17520337876229203247

/-!
# A223341: 5X5X5 triangular graph coloring a rectangular array: number of nX5 0..14 arrays where 0..14 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 6,10 6,11 7,11 10,11 7,12 8,12 11,12 11,12 8,13 9,13 12,13 9,14 13,14 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223341, there is no canonical definition to state claims against.
-/

/-! ## A223341.P16402342178942800117

`A223344(A374005(n+1))`
-/

namespace A223341.P16402342178942800117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (A374005 (n + 1)).toNat

end

end A223341.P16402342178942800117

/-!
# A223342: 5X5X5 triangular graph coloring a rectangular array: number of nX6 0..14 arrays where 0..14 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 6,10 6,11 7,11 10,11 7,12 8,12 11,12 11,12 8,13 9,13 12,13 9,14 13,14 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223342, there is no canonical definition to state claims against.
-/

/-! ## A223342.P7050275394960240052

`A223344(A374007(n+1))`
-/

namespace A223342.P7050275394960240052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (A374007 (n + 1)).toNat

end

end A223342.P7050275394960240052

/-!
# A223343: 5X5X5 triangular graph coloring a rectangular array: number of nX7 0..14 arrays where 0..14 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 6,10 6,11 7,11 10,11 7,12 8,12 11,12 11,12 8,13 9,13 12,13 9,14 13,14 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223343, there is no canonical definition to state claims against.
-/

/-! ## A223343.P11756404055991892222

`A223344(A056119(n)+28)`
-/

namespace A223343.P11756404055991892222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223344 (A056119 n + 28).toNat

end

end A223343.P11756404055991892222

/-!
# A223345: 3X3X3 triangular graph without horizontal edges coloring a rectangular array: number of n X n 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,3 1,4 2,4 2,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223345, there is no canonical definition to state claims against.
-/

/-! ## A223345.P1042919012087797176

`A223352((n+1)²+n²)`
-/

namespace A223345.P1042919012087797176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223352 ((n + 1) ^ 2 + n ^ 2)

end

end A223345.P1042919012087797176

/-!
# A223346: 3 X 3 X 3 triangular graph without horizontal edges coloring a rectangular array: number of n X 1 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,3 1,4 2,4 2,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223346, the canonical program `A223346.P2908638774498009666` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223346 has offset 1).

The definition of A223346 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A223346.P2908638774498009666

`ogf((6+12x-2x^2)/(1-5x^2))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223346

/-- `ogf((6+12x-2x^2)/(1-5x^2))` -/
def P2908638774498009666.Spec : Prop :=
  ∀ n, P2908638774498009666.a n = A223346 (n + 1)

theorem P2908638774498009666.correct : P2908638774498009666.Spec := by
  intro n
  simp only [A223346, Nat.add_sub_cancel]

end A223346

/-! ## A223346.P16993182343780945087

`5*a(n-2)` with `a(0)=6, a(1)=12, a(2)=28`
-/

namespace A223346.P16993182343780945087
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6, 12, 28] fun n a =>
  5 * a (n - 2)

end

end A223346.P16993182343780945087

namespace A223346

/-- `5*a(n-2)` -/
def P16993182343780945087.Spec : Prop :=
  ∀ n, (P16993182343780945087.a n : ℤ) = A223346 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16993182343780945087.correct : P16993182343780945087.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223346, Nat.add_sub_cancel, A223346.P16993182343780945087.a, A223346.P2908638774498009666.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A223346

/-! ## A223346.P16860417244286709361

`∏[6-a(n-1)]+lcm(4, 5^floor(n/2))` with `a(0)=2, a(1)=4, a(2)=1`
-/

namespace A223346.P16860417244286709361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 1] fun n f1 =>
  6 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + (Int.lcm 4 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))) : ℤ)

end

end A223346.P16860417244286709361

namespace A223346

/-- `∏[6-a(n-1)]+lcm(4, 5^floor(n/2))` -/
def P16860417244286709361.Spec : Prop :=
  ∀ n, P16860417244286709361.a n = A223346 (n + 1)

end A223346

/-! ## A223346.P2538148358850019990

`(A040001(n)+5)*A026395(n)`
-/

namespace A223346.P2538148358850019990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040001 n + 5) * A026395 n

end

end A223346.P2538148358850019990

namespace A223346

/-- `(A040001(n)+5)*A026395(n)` -/
def P2538148358850019990.Spec : Prop :=
  ∀ n, P2538148358850019990.a n = A223346 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2538148358850019990.correct : P2538148358850019990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223346] [A223346.P2538148358850019990.a, A223346.P2908638774498009666.a] [A026395, A026395.P16262965714225979875.a, A040001, A040001.P3736219326973752799.a]

end A223346

/-! ## A223346.P4652984615948868830

`2*(A026395(n+1)+A026395(n))`
-/

namespace A223346.P4652984615948868830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A026395 (n + 1) + A026395 n)

end

end A223346.P4652984615948868830

namespace A223346

/-- `2*(A026395(n+1)+A026395(n))` -/
def P4652984615948868830.Spec : Prop :=
  ∀ n, P4652984615948868830.a n = A223346 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4652984615948868830.correct : P4652984615948868830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223346] [A223346.P4652984615948868830.a, A223346.P2908638774498009666.a] [A026395, A026395.P16262965714225979875.a]

end A223346

/-!
# A223347: 3 X 3 X 3 triangular graph without horizontal edges coloring a rectangular array: number of n X 3 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,3 1,4 2,4 2,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223347, the canonical program `A223347.P8521015967235741897` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223347 has offset 1).

The definition of A223347 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223347.P8521015967235741897

`ogf((28+236x-268x^2-640x^3+160x^4+256x^5)/(1-91x^2+192x^4-64x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223347

/-- `ogf((28+236x-268x^2-640x^3+160x^4+256x^5)/(1-91x^2+192x^4-64x^6))` -/
def P8521015967235741897.Spec : Prop :=
  ∀ n, P8521015967235741897.a n = A223347 (n + 1)

theorem P8521015967235741897.correct : P8521015967235741897.Spec := by
  intro n
  simp only [A223347, Nat.add_sub_cancel]

end A223347

/-! ## A223347.P9351884160039563406

`A223352(∑[n+2]+4)`
-/

namespace A223347.P9351884160039563406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223352 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223347.P9351884160039563406

namespace A223347

/-- `A223352(∑[n+2]+4)` -/
def P9351884160039563406.Spec : Prop :=
  ∀ n, P9351884160039563406.a n = A223347 (n + 1)

end A223347

/-!
# A223348: 3 X 3 X 3 triangular graph without horizontal edges coloring a rectangular array: number of n X 4 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,3 1,4 2,4 2,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223348, there is no canonical definition to state claims against.
-/

/-! ## A223348.P11445426864693143419

`ogf((60-304x+48x^2+896x^3-128x^4-512x^5)/(1-23x+66x^2+52x^3-208x^4-32x^5+128x^6))`
-/

namespace A223348.P11445426864693143419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [60, -304, 48, 896, -128, -512] [1, -23, 66, 52, -208, -32, 128] n

end

end A223348.P11445426864693143419

/-! ## A223348.P12777676192904932160

`A223352(A374004(n+1))`
-/

namespace A223348.P12777676192904932160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223352 (A374004 (n + 1)).toNat

end

end A223348.P12777676192904932160

/-! ## A223348.P3329526557016092271

`A223352(A141214(n+1))`
-/

namespace A223348.P3329526557016092271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223352 (A141214 (n + 1)).toNat

end

end A223348.P3329526557016092271

/-!
# A223349: 3X3X3 triangular graph without horizontal edges coloring a rectangular array: number of nX5 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,3 1,4 2,4 2,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223349, there is no canonical definition to state claims against.
-/

/-! ## A223349.P12177406021934432832

`A223352(A374005(n+1))`
-/

namespace A223349.P12177406021934432832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223352 (A374005 (n + 1)).toNat

end

end A223349.P12177406021934432832

/-!
# A223350: 3X3X3 triangular graph without horizontal edges coloring a rectangular array: number of nX6 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,3 1,4 2,4 2,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223350, there is no canonical definition to state claims against.
-/

/-! ## A223350.P16364096952104099180

`A223352(A374007(n+1))`
-/

namespace A223350.P16364096952104099180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223352 (A374007 (n + 1)).toNat

end

end A223350.P16364096952104099180

/-!
# A223351: 3X3X3 triangular graph without horizontal edges coloring a rectangular array: number of nX7 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,3 1,4 2,4 2,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223351, there is no canonical definition to state claims against.
-/

/-! ## A223351.P16188208993978172500

`A223352(A374008(n+1))`
-/

namespace A223351.P16188208993978172500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223352 (A374008 (n + 1)).toNat

end

end A223351.P16188208993978172500

/-!
# A223353: Rolling cube footprints: number of n X n 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223353, there is no canonical definition to state claims against.
-/

/-! ## A223353.P16916831266980444327

`A223357((n+1)²+n²)`
-/

namespace A223353.P16916831266980444327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 ((n + 1) ^ 2 + n ^ 2)

end

end A223353.P16916831266980444327

/-!
# A223354: Rolling cube footprints: number of n X 5 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223354, there is no canonical definition to state claims against.
-/

/-! ## A223354.P1342307861761865757

`A223357(A056115(n)+11)`
-/

namespace A223354.P1342307861761865757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 (A056115 n + 11).toNat

end

end A223354.P1342307861761865757

/-!
# A223355: Rolling cube footprints: number of n X 6 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223355, there is no canonical definition to state claims against.
-/

/-! ## A223355.P12005999288063759720

`A223357(A052905(n+3))`
-/

namespace A223355.P12005999288063759720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 (A052905 (n + 3)).toNat

end

end A223355.P12005999288063759720

/-!
# A223356: Rolling cube footprints: number of nX7 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223356, there is no canonical definition to state claims against.
-/

/-! ## A223356.P5282981564782953806

`A223357(eq[6, A193592(n)])`
-/

namespace A223356.P5282981564782953806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A223356.P5282981564782953806

/-!
# A223358: Rolling cube footprints: number of 3 X n 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223358, there is no canonical definition to state claims against.
-/

/-! ## A223358.P9732822743385707602

`A223357(∑[n+2]+4)`
-/

namespace A223358.P9732822743385707602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223358.P9732822743385707602

/-!
# A223359: Rolling cube footprints: number of 4 X n 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223359, there is no canonical definition to state claims against.
-/

/-! ## A223359.P11895543063450060240

`A223357(eq[4, col(n)+1]+1)`
-/

namespace A223359.P11895543063450060240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A223359.P11895543063450060240

/-!
# A223360: Rolling cube footprints: number of 5Xn 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223360, there is no canonical definition to state claims against.
-/

/-! ## A223360.P10299521641387667777

`A223357(Δ[A034857(n+1)]+8)`
-/

namespace A223360.P10299521641387667777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034857 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 (f1 (n + 1) - f1 n + 8).toNat

end

end A223360.P10299521641387667777

/-!
# A223361: Rolling cube footprints: number of 6Xn 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223361, there is no canonical definition to state claims against.
-/

/-! ## A223361.P10990140638780060783

`A223357(A166136(n+4))`
-/

namespace A223361.P10990140638780060783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 (A166136 (n + 4)).toNat

end

end A223361.P10990140638780060783

/-!
# A223362: Rolling cube footprints: number of 7Xn 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223362, there is no canonical definition to state claims against.
-/

/-! ## A223362.P9715133252786864941

`A223357(A056119(n)+28)`
-/

namespace A223362.P9715133252786864941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223357 (A056119 n + 28).toNat

end

end A223362.P9715133252786864941

/-!
# A223363: 6 X 6 X 6 triangular graph coloring a rectangular array: number of n X 1 0..20 arrays where 0..20 label nodes of the fully triangulated graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223363, the canonical program `A223363.P14137441231812979484` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223363 has offset 1).

The definition of A223363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223363.P8951086415466964468

`ogf((21-36x-36x^2)/(1-6x+4x^2+8x^3))`
-/

namespace A223363.P8951086415466964468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [21, -36, -36] [1, -6, 4, 8] n

end

end A223363.P8951086415466964468

namespace A223363

/-- `ogf((21-36x-36x^2)/(1-6x+4x^2+8x^3))` -/
def P8951086415466964468.Spec : Prop :=
  ∀ n, P8951086415466964468.a n = A223363 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8951086415466964468.correct : P8951086415466964468.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223363, Nat.add_sub_cancel, A223363.P8951086415466964468.a, A223363.P14137441231812979484.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223363

/-! ## A223363.P14137441231812979484

`6*a(n-1)-4*a(n-2)-8*a(n-3)` with `a(0)=21, a(1)=90, a(2)=420`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223363

/-- `6*a(n-1)-4*a(n-2)-8*a(n-3)` -/
def P14137441231812979484.Spec : Prop :=
  ∀ n, P14137441231812979484.a n = A223363 (n + 1)

theorem P14137441231812979484.correct : P14137441231812979484.Spec := by
  intro n
  simp only [A223363, Nat.add_sub_cancel]

end A223363

/-! ## A223363.P9466932344970050203

`3*(A108051(n+2)+2^n)`
-/

namespace A223363.P9466932344970050203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A108051 (n + 2) + (2 ^ n : ℤ))

end

end A223363.P9466932344970050203

namespace A223363

/-- `3*(A108051(n+2)+2^n)` -/
def P9466932344970050203.Spec : Prop :=
  ∀ n, P9466932344970050203.a n = A223363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9466932344970050203.correct : P9466932344970050203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223363] [A223363.P9466932344970050203.a, A223363.P14137441231812979484.a] [A108051, A108051.P6197140555649183950.a]

end A223363

/-! ## A223363.P822478178260984861

`3*(A084137(n+2)-2^n)`
-/

namespace A223363.P822478178260984861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A084137 (n + 2) - (2 ^ n : ℤ))

end

end A223363.P822478178260984861

namespace A223363

/-- `3*(A084137(n+2)-2^n)` -/
def P822478178260984861.Spec : Prop :=
  ∀ n, P822478178260984861.a n = A223363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P822478178260984861.correct : P822478178260984861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223363] [A223363.P822478178260984861.a, A223363.P14137441231812979484.a] [A084137, A084137.P5848545648375498633.a]

end A223363

/-! ## A223363.P6674987799959034172

`A007283(n)*A124696(n+2)`
-/

namespace A223363.P6674987799959034172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n * A124696 (n + 2)

end

end A223363.P6674987799959034172

namespace A223363

/-- `A007283(n)*A124696(n+2)` -/
def P6674987799959034172.Spec : Prop :=
  ∀ n, P6674987799959034172.a n = A223363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6674987799959034172.correct : P6674987799959034172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223363] [A223363.P6674987799959034172.a, A223363.P14137441231812979484.a] [A007283, A007283.P7218590649391847614.a, A124696, A124696.P12068987899315503259.a]

end A223363

/-! ## A223363.P17523758914329162102

`A007283(n)+A001333(n+2)*A007283(n+1)`
-/

namespace A223363.P17523758914329162102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n + A001333 (n + 2) * A007283 (n + 1)

end

end A223363.P17523758914329162102

namespace A223363

/-- `A007283(n)+A001333(n+2)*A007283(n+1)` -/
def P17523758914329162102.Spec : Prop :=
  ∀ n, P17523758914329162102.a n = A223363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17523758914329162102.correct : P17523758914329162102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223363] [A223363.P17523758914329162102.a, A223363.P14137441231812979484.a] [A001333, A001333.P7655660048620087713.a, A007283, A007283.P7218590649391847614.a]

end A223363

/-! ## A223363.P17156403601400797596

`3*or(A167762(n)+A038754(n), A108051(n+2))`
-/

namespace A223363.P17156403601400797596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * Int.lor (A167762 n + A038754 n) (A108051 (n + 2))

end

end A223363.P17156403601400797596

namespace A223363

/-- `3*or(A167762(n)+A038754(n), A108051(n+2))` -/
def P17156403601400797596.Spec : Prop :=
  ∀ n, P17156403601400797596.a n = A223363 (n + 1)

end A223363

/-!
# A223364: 6X6X6 triangular graph coloring a rectangular array: number of nX2 0..20 arrays where 0..20 label nodes of the fully triangulated graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223364, there is no canonical definition to state claims against.
-/

/-! ## A223364.P10821613396236187099

`A223370(∑[n+1]+2)`
-/

namespace A223364.P10821613396236187099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223370 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223364.P10821613396236187099

/-! ## A223364.P2249865310667527079

`record[A010054(n)*A223370(n+2)]`
-/

namespace A223364.P2249865310667527079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A223370 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223364.P2249865310667527079

/-! ## A223364.P11482126714929427648

`record[gcd(A211357(n+1), A223370(n+2))]`
-/

namespace A223364.P11482126714929427648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A211357 (n + 1)) (A223370 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223364.P11482126714929427648

/-!
# A223365: 6X6X6 triangular graph coloring a rectangular array: number of nX3 0..20 arrays where 0..20 label nodes of the fully triangulated graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223365, there is no canonical definition to state claims against.
-/

/-! ## A223365.P8660822771926567346

`A223370(∑[n+2]+4)`
-/

namespace A223365.P8660822771926567346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223370 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223365.P8660822771926567346

/-!
# A223366: 6 X 6 X 6 triangular graph coloring a rectangular array: number of n X 4 0..20 arrays where 0..20 label nodes of the fully triangulated graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223366, there is no canonical definition to state claims against.
-/

/-! ## A223366.P2580994751451322155

`A223370(A374004(n+1))`
-/

namespace A223366.P2580994751451322155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223370 (A374004 (n + 1)).toNat

end

end A223366.P2580994751451322155

/-! ## A223366.P5739348997571460292

`A223370(A141214(n+1))`
-/

namespace A223366.P5739348997571460292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223370 (A141214 (n + 1)).toNat

end

end A223366.P5739348997571460292

/-!
# A223367: 6X6X6 triangular graph coloring a rectangular array: number of nX5 0..20 arrays where 0..20 label nodes of the fully triangulated graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223367, there is no canonical definition to state claims against.
-/

/-! ## A223367.P3962822345755699437

`A223370(A374005(n+1))`
-/

namespace A223367.P3962822345755699437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223370 (A374005 (n + 1)).toNat

end

end A223367.P3962822345755699437

/-!
# A223368: 6 X 6 X 6 triangular graph coloring a rectangular array: number of n X 6 0..20 arrays where 0..20 label nodes of the fully triangulated graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223368, there is no canonical definition to state claims against.
-/

/-! ## A223368.P5053695344604725708

`A223370(A374007(n+1))`
-/

namespace A223368.P5053695344604725708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223370 (A374007 (n + 1)).toNat

end

end A223368.P5053695344604725708

/-!
# A223369: 6X6X6 triangular graph coloring a rectangular array: number of nX7 0..20 arrays where 0..20 label nodes of the fully triangulated graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223369, there is no canonical definition to state claims against.
-/

/-! ## A223369.P12017568444152415823

`A223370(A056119(n)+28)`
-/

namespace A223369.P12017568444152415823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223370 (A056119 n + 28).toNat

end

end A223369.P12017568444152415823

/-!
# A223371: 3X3 square grid graph coloring a rectangular array: number of n X n 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223371, there is no canonical definition to state claims against.
-/

/-! ## A223371.P6570863994365664014

`A223379((n+1)²+n²)`
-/

namespace A223371.P6570863994365664014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223379 ((n + 1) ^ 2 + n ^ 2)

end

end A223371.P6570863994365664014

/-!
# A223372: 3X3 square grid graph coloring a rectangular array: number of nX1 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223372, the canonical program `A223372.P4802662297023561632` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223372 has offset 1).

The definition of A223372 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 220 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223372.P4802662297023561632

`8*a(n-2)` with `a(0)=9, a(1)=24, a(2)=68`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223372

/-- `8*a(n-2)` -/
def P4802662297023561632.Spec : Prop :=
  ∀ n, (P4802662297023561632.a n : ℤ) = A223372 (n + 1)

theorem P4802662297023561632.correct : P4802662297023561632.Spec := by
  intro n
  simp only [A223372, Nat.add_sub_cancel]

end A223372

/-! ## A223372.P2260699967180614785

`A228305(A016777(n))+A163978(3*(n+1))`
-/

namespace A223372.P2260699967180614785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228305 (A016777 n).toNat + A163978 (3 * (n + 1))

end

end A223372.P2260699967180614785

namespace A223372

/-- `A228305(A016777(n))+A163978(3*(n+1))` -/
def P2260699967180614785.Spec : Prop :=
  ∀ n, P2260699967180614785.a n = A223372 (n + 1)

end A223372

/-! ## A223372.P10485649193621828341

`(A137206(n)+A134693(n+1))*A084221(n)`
-/

namespace A223372.P10485649193621828341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A137206 n + A134693 (n + 1)) * A084221 n

end

end A223372.P10485649193621828341

namespace A223372

/-- `(A137206(n)+A134693(n+1))*A084221(n)` -/
def P10485649193621828341.Spec : Prop :=
  ∀ n, P10485649193621828341.a n = A223372 (n + 1)

end A223372

/-! ## A223372.P38565313545039513

`A164090(A008486(n))+A070875(A016777(n))`
-/

namespace A223372.P38565313545039513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164090 (A008486 n).toNat + A070875 (A016777 n).toNat

end

end A223372.P38565313545039513

namespace A223372

/-- `A164090(A008486(n))+A070875(A016777(n))` -/
def P38565313545039513.Spec : Prop :=
  ∀ n, P38565313545039513.a n = A223372 (n + 1)

end A223372

/-! ## A223372.P3748616039891830341

`A070875(A016789(n))-A029744(A016777(n))`
-/

namespace A223372.P3748616039891830341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070875 (A016789 n).toNat - A029744 (A016777 n).toNat

end

end A223372.P3748616039891830341

namespace A223372

/-- `A070875(A016789(n))-A029744(A016777(n))` -/
def P3748616039891830341.Spec : Prop :=
  ∀ n, P3748616039891830341.a n = A223372 (n + 1)

end A223372

/-!
# A223373: 3 X 3 square grid graph coloring a rectangular array: number of n X 2 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223373, the canonical program `A223373.P15280993736744581091` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223373 has offset 1).

The definition of A223373 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223373.P1235831392280324033

`ogf((24-24x)/(1-7x+4x^2))`
-/

namespace A223373.P1235831392280324033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, -24] [1, -7, 4] n

end

end A223373.P1235831392280324033

namespace A223373

/-- `ogf((24-24x)/(1-7x+4x^2))` -/
def P1235831392280324033.Spec : Prop :=
  ∀ n, P1235831392280324033.a n = A223373 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1235831392280324033.correct : P1235831392280324033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223373, Nat.add_sub_cancel, A223373.P1235831392280324033.a, A223373.P15280993736744581091.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223373

/-! ## A223373.P15280993736744581091

`7*a(n-1)-4*a(n-2)` with `a(0)=24, a(1)=144`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223373

/-- `7*a(n-1)-4*a(n-2)` -/
def P15280993736744581091.Spec : Prop :=
  ∀ n, P15280993736744581091.a n = A223373 (n + 1)

theorem P15280993736744581091.correct : P15280993736744581091.Spec := by
  intro n
  simp only [A223373, Nat.add_sub_cancel]

end A223373

/-! ## A223373.P4215647817361030729

`A269048(n+1)-A269031(n+1)`
-/

namespace A223373.P4215647817361030729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269048 (n + 1) - A269031 (n + 1)

end

end A223373.P4215647817361030729

namespace A223373

/-- `A269048(n+1)-A269031(n+1)` -/
def P4215647817361030729.Spec : Prop :=
  ∀ n, P4215647817361030729.a n = A223373 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4215647817361030729.correct : P4215647817361030729.Spec := by
  intro n
  simp only [A223373, Nat.add_sub_cancel, A223373.P4215647817361030729.a, A223373.P15280993736744581091.a, A269031, A269031.P6220414311641273728.a, A269048, A269048.P10214764849750222702.a, A229530, A229530.P1023103085469675362.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A223373

/-! ## A223373.P7783795261140135940

`A232920(A141214(n+1))`
-/

namespace A223373.P7783795261140135940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232920 (A141214 (n + 1)).toNat

end

end A223373.P7783795261140135940

namespace A223373

/-- `A232920(A141214(n+1))` -/
def P7783795261140135940.Spec : Prop :=
  ∀ n, P7783795261140135940.a n = A223373 (n + 1)

end A223373

/-! ## A223373.P7366224989210991456

`A223379(∑[n+1]+2)`
-/

namespace A223373.P7366224989210991456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223379 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223373.P7366224989210991456

namespace A223373

/-- `A223379(∑[n+1]+2)` -/
def P7366224989210991456.Spec : Prop :=
  ∀ n, P7366224989210991456.a n = A223373 (n + 1)

end A223373

/-!
# A223374: 3 X 3 square grid graph coloring a rectangular array: number of n X 3 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223374, there is no canonical definition to state claims against.
-/

/-! ## A223374.P16166016358820278975

`A223379(∑[n+2]+4)`
-/

namespace A223374.P16166016358820278975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223379 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223374.P16166016358820278975

/-!
# A223375: 3X3 square grid graph coloring a rectangular array: number of nX4 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223375, there is no canonical definition to state claims against.
-/

/-! ## A223375.P4863858711549553169

`A223379(A374004(n+1))`
-/

namespace A223375.P4863858711549553169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223379 (A374004 (n + 1)).toNat

end

end A223375.P4863858711549553169

/-! ## A223375.P2591795625793487249

`A223379(A141214(n+1))`
-/

namespace A223375.P2591795625793487249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223379 (A141214 (n + 1)).toNat

end

end A223375.P2591795625793487249

/-!
# A223376: 3X3 square grid graph coloring a rectangular array: number of nX5 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223376, there is no canonical definition to state claims against.
-/

/-! ## A223376.P9247193277847565772

`A223379(A374005(n+1))`
-/

namespace A223376.P9247193277847565772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223379 (A374005 (n + 1)).toNat

end

end A223376.P9247193277847565772

/-!
# A223377: 3X3 square grid graph coloring a rectangular array: number of nX6 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223377, there is no canonical definition to state claims against.
-/

/-! ## A223377.P10354807219416402812

`A223379(A374007(n+1))`
-/

namespace A223377.P10354807219416402812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223379 (A374007 (n + 1)).toNat

end

end A223377.P10354807219416402812

/-!
# A223378: 3X3 square grid graph coloring a rectangular array: number of nX7 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223378, there is no canonical definition to state claims against.
-/

/-! ## A223378.P1032857034804972504

`A223379(A374008(n+1))`
-/

namespace A223378.P1032857034804972504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223379 (A374008 (n + 1)).toNat

end

end A223378.P1032857034804972504

/-!
# A223379: T(n,k)=3X3 square grid graph coloring a rectangular array: number of nXk 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223379, there is no canonical definition to state claims against.
-/

/-! ## A223379.P2537296064503362424

`A134105(n+3)*A309447(A014417(n+4))`
-/

namespace A223379.P2537296064503362424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134105 (n + 3) * A309447 (A014417 (n + 4)).toNat

end

end A223379.P2537296064503362424

/-!
# A223380: Number of n X n 0..2 arrays with all horizontally or vertically connected equal values in a straight line, and new values 0..2 introduced in row major order.

The programs for A223380, there is no canonical definition to state claims against.
-/

/-! ## A223380.P13683885374848985264

`A223387((n+1)²+n²)`
-/

namespace A223380.P13683885374848985264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223387 ((n + 1) ^ 2 + n ^ 2)

end

end A223380.P13683885374848985264

/-!
# A223381: Number of n X 2 0..2 arrays with all horizontally or vertically connected equal values in a straight line, and new values 0..2 introduced in row major order.

The programs for A223381, the canonical program `A223381.P5901806503691136444` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223381 has offset 1).

The definition of A223381 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 124 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223381.P6723477095463542704

`ogf((2-7x+5x^2)/(1-8x+10x^2))`
-/

namespace A223381.P6723477095463542704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -7, 5] [1, -8, 10] n

end

end A223381.P6723477095463542704

namespace A223381

/-- `ogf((2-7x+5x^2)/(1-8x+10x^2))` -/
def P6723477095463542704.Spec : Prop :=
  ∀ n, P6723477095463542704.a n = A223381 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6723477095463542704.correct : P6723477095463542704.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223381, Nat.add_sub_cancel, A223381.P6723477095463542704.a, A223381.P5901806503691136444.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A223381

/-! ## A223381.P5901806503691136444

`8*a(n-1)-10*a(n-2)` with `a(0)=2, a(1)=9, a(2)=57`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223381

/-- `8*a(n-1)-10*a(n-2)` -/
def P5901806503691136444.Spec : Prop :=
  ∀ n, P5901806503691136444.a n = A223381 (n + 1)

theorem P5901806503691136444.correct : P5901806503691136444.Spec := by
  intro n
  simp only [A223381, Nat.add_sub_cancel]

end A223381

/-! ## A223381.P144076179216362366

`Δ[floor(A143648(n)/2)]`
-/

namespace A223381.P144076179216362366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A143648 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A223381.P144076179216362366

namespace A223381

/-- `Δ[floor(A143648(n)/2)]` -/
def P144076179216362366.Spec : Prop :=
  ∀ n, P144076179216362366.a n = A223381 (n + 1)

end A223381

/-! ## A223381.P11974935795552846194

`Δ[(A143648(n)+A057427(n))/2]`
-/

namespace A223381.P11974935795552846194
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143648 n + A057427 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A223381.P11974935795552846194

namespace A223381

/-- `Δ[(A143648(n)+A057427(n))/2]` -/
def P11974935795552846194.Spec : Prop :=
  ∀ n, P11974935795552846194.a n = (A223381 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11974935795552846194.correct : P11974935795552846194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223381] [A223381.P11974935795552846194.f1, A223381.P11974935795552846194.a, A223381.P5901806503691136444.a] [A057427, A057427.P17645173493419391152.a, A143648, A143648.P10048607322197163001.a]

end A223381

/-! ## A223381.P4246771154292197143

`A223387(∑[n+1]+2)`
-/

namespace A223381.P4246771154292197143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223387 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223381.P4246771154292197143

namespace A223381

/-- `A223387(∑[n+1]+2)` -/
def P4246771154292197143.Spec : Prop :=
  ∀ n, P4246771154292197143.a n = A223381 (n + 1)

end A223381

/-!
# A223382: Number of n X 3 0..2 arrays with all horizontally or vertically connected equal values in a straight line, and new values 0..2 introduced in row major order.

The programs for A223382, there is no canonical definition to state claims against.
-/

/-! ## A223382.P219397766440271821

`ogf((5-38x+54x^2+x^3-22x^4)/(1-19x+72x^2-34x^3-44x^4))`
-/

namespace A223382.P219397766440271821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -38, 54, 1, -22] [1, -19, 72, -34, -44] n

end

end A223382.P219397766440271821

/-! ## A223382.P897164839569822620

`A223387(∑[n+2]+4)`
-/

namespace A223382.P897164839569822620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223387 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223382.P897164839569822620

/-!
# A223383: Number of nX4 0..2 arrays with all horizontally or vertically connected equal values in a straight line, and new values 0..2 introduced in row major order.

The programs for A223383, there is no canonical definition to state claims against.
-/

/-! ## A223383.P15093875552399728678

`A223387(A374004(n+1))`
-/

namespace A223383.P15093875552399728678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223387 (A374004 (n + 1)).toNat

end

end A223383.P15093875552399728678

/-! ## A223383.P6527463282300403617

`A223387(A141214(n+1))`
-/

namespace A223383.P6527463282300403617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223387 (A141214 (n + 1)).toNat

end

end A223383.P6527463282300403617

/-!
# A223384: Number of nX5 0..2 arrays with all horizontally or vertically connected equal values in a straight line, and new values 0..2 introduced in row major order.

The programs for A223384, there is no canonical definition to state claims against.
-/

/-! ## A223384.P17977503494199636332

`A223387(A374005(n+1))`
-/

namespace A223384.P17977503494199636332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223387 (A374005 (n + 1)).toNat

end

end A223384.P17977503494199636332

/-!
# A223385: Number of nX6 0..2 arrays with all horizontally or vertically connected equal values in a straight line, and new values 0..2 introduced in row major order.

The programs for A223385, there is no canonical definition to state claims against.
-/

/-! ## A223385.P10066660515084583427

`A223387(A374007(n+1))`
-/

namespace A223385.P10066660515084583427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223387 (A374007 (n + 1)).toNat

end

end A223385.P10066660515084583427

/-!
# A223386: Number of nX7 0..2 arrays with all horizontally or vertically connected equal values in a straight line, and new values 0..2 introduced in row major order.

The programs for A223386, there is no canonical definition to state claims against.
-/

/-! ## A223386.P17080648148140577006

`A223387(A374008(n+1))`
-/

namespace A223386.P17080648148140577006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223387 (A374008 (n + 1)).toNat

end

end A223386.P17080648148140577006

/-!
# A223388: Number of (n+2)X1 0..2 arrays with all rows having a nonnegative second derivative, and all columns having a positive second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223388, there is no canonical definition to state claims against.
-/

/-! ## A223388.P990358526099012135

`3^(n+3)-A223188(n+3)`
-/

namespace A223388.P990358526099012135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 3) : ℤ) - A223188 (n + 3)

end

end A223388.P990358526099012135

/-! ## A223388.P14898525221905179345

`sqrt(A223389(n+1))`
-/

namespace A223388.P14898525221905179345
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A223389 (n + 1) : ℝ)

end

end A223388.P14898525221905179345

/-! ## A223388.P15095244462182188684

`root(A223389(Δ[n²]-n), 2)`
-/

namespace A223388.P15095244462182188684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A223389 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat : ℝ) ^ (1 / (2 : ℝ))

end

end A223388.P15095244462182188684

/-! ## A223388.P6221275022430216126

`A223391(∑[n+1])`
-/

namespace A223388.P6221275022430216126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223391 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A223388.P6221275022430216126

/-!
# A223389: Number of (n+2) X 2 0..2 arrays with all rows having a nonnegative second derivative, and all columns having a positive second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223389, there is no canonical definition to state claims against.
-/

/-! ## A223389.P1743967109408119563

`A223388(n+1)²`
-/

namespace A223389.P1743967109408119563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223388 (n + 1) ^ 2

end

end A223389.P1743967109408119563

/-! ## A223389.P6455490785897700756

`(3^(n+3)-A223188(n+3))²`
-/

namespace A223389.P6455490785897700756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 ^ (n + 3) : ℤ) - A223188 (n + 3)) ^ 2

end

end A223389.P6455490785897700756

/-! ## A223389.P14629958703467356437

`A223388(A000027(n+1))^2`
-/

namespace A223389.P14629958703467356437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223388 (A000027 (n + 1)).toNat ^ 2

end

end A223389.P14629958703467356437

/-! ## A223389.P13964556916057346976

`A223391(∑[n+1])²`
-/

namespace A223389.P13964556916057346976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223391 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A223389.P13964556916057346976

/-!
# A223390: Number of (n+2)X3 0..2 arrays with all rows having a nonnegative second derivative, and all columns having a positive second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223390, there is no canonical definition to state claims against.
-/

/-! ## A223390.P7470056520987783666

`A223391(∑[n+3]+1)`
-/

namespace A223390.P7470056520987783666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223391 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223390.P7470056520987783666

/-!
# A223392: Number of 3Xn 0..2 arrays with all rows having a nonnegative second derivative, and all columns having a positive second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223392, there is no canonical definition to state claims against.
-/

/-! ## A223392.P7521684240972866878

`A223391(∑[n]+1)`
-/

namespace A223392.P7521684240972866878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223391 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223392.P7521684240972866878

/-! ## A223392.P16758737642066277844

`record[A223391(∑[A057979(n)])]`
-/

namespace A223392.P16758737642066277844
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223391 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223392.P16758737642066277844

/-! ## A223392.P17789236483277378611

`record[A223391(∑[A145677(n)])]`
-/

namespace A223392.P17789236483277378611
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145677 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223391 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223392.P17789236483277378611

/-! ## A223392.P16191270175374324057

`record[A223391(record[A114220(n)])]`
-/

namespace A223392.P16191270175374324057
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114220 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223391 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223392.P16191270175374324057

/-!
# A223393: Number of 4 X n 0..2 arrays with all rows having a nonnegative second derivative, and all columns having a positive second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223393, there is no canonical definition to state claims against.
-/

/-! ## A223393.P17833535704559612589

`A223391(∑[n+1]+2)`
-/

namespace A223393.P17833535704559612589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223391 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223393.P17833535704559612589

/-!
# A223394: 4X4 square grid graph coloring a rectangular array: number of n X n 0..15 arrays where 0..15 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223394, there is no canonical definition to state claims against.
-/

/-! ## A223394.P9140326212603717970

`A223402((n+1)²+n²)`
-/

namespace A223394.P9140326212603717970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223402 ((n + 1) ^ 2 + n ^ 2)

end

end A223394.P9140326212603717970

/-!
# A223395: 4 X 4 square grid graph coloring a rectangular array: number of n X 1 0..15 arrays where 0..15 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223395, the canonical program `A223395.P2838998395562733388` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223395 has offset 1).

The definition of A223395 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 194 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223395.P12560719828131792862

`ogf((16-24x^2)/(1-3x-2x^2+4x^3))`
-/

namespace A223395.P12560719828131792862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 0, -24] [1, -3, -2, 4] n

end

end A223395.P12560719828131792862

namespace A223395

/-- `ogf((16-24x^2)/(1-3x-2x^2+4x^3))` -/
def P12560719828131792862.Spec : Prop :=
  ∀ n, P12560719828131792862.a n = A223395 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12560719828131792862.correct : P12560719828131792862.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223395, Nat.add_sub_cancel, A223395.P12560719828131792862.a, A223395.P2838998395562733388.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223395

/-! ## A223395.P2838998395562733388

`3*a(n-1)+2*a(n-2)-4*a(n-3)` with `a(0)=16, a(1)=48, a(2)=152`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223395

/-- `3*a(n-1)+2*a(n-2)-4*a(n-3)` -/
def P2838998395562733388.Spec : Prop :=
  ∀ n, P2838998395562733388.a n = A223395 (n + 1)

theorem P2838998395562733388.correct : P2838998395562733388.Spec := by
  intro n
  simp only [A223395, Nat.add_sub_cancel]

end A223395

/-! ## A223395.P12486320163126497547

`(8+(11-5*sqrt(5))*(1-sqrt(5))^(n+1)+(1+sqrt(5))^(n+1)*(11+5*sqrt(5)))/5`
-/

namespace A223395.P12486320163126497547
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (8 + (11 - 5 * Real.sqrt (5 : ℝ)) * (1 - Real.sqrt (5 : ℝ)) ^ (n + 1) + (1 + Real.sqrt (5 : ℝ)) ^ (n + 1) * (11 + 5 * Real.sqrt (5 : ℝ))) / 5

end

end A223395.P12486320163126497547

namespace A223395

/-- `(8+(11-5*sqrt(5))*(1-sqrt(5))^(n+1)+(1+sqrt(5))^(n+1)*(11+5*sqrt(5)))/5` -/
def P12486320163126497547.Spec : Prop :=
  ∀ n, P12486320163126497547.a n = (A223395 (n + 1) : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12486320163126497547.correct : P12486320163126497547.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A223395, Nat.add_sub_cancel, A223395.P12486320163126497547.a, A223395.P2838998395562733388.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A223395, Nat.add_sub_cancel, A223395.P12486320163126497547.a, A223395.P2838998395562733388.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A223395

/-! ## A223395.P8938805015595355438

`∑[A063782(2+n)]+6`
-/

namespace A223395.P8938805015595355438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063782 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6

end

end A223395.P8938805015595355438

namespace A223395

/-- `∑[A063782(2+n)]+6` -/
def P8938805015595355438.Spec : Prop :=
  ∀ n, P8938805015595355438.a n = A223395 (n + 1)

end A223395

/-! ## A223395.P4465399903120165937

`A103435(n+3)-4*A014334(n)`
-/

namespace A223395.P4465399903120165937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103435 (n + 3) - 4 * A014334 n

end

end A223395.P4465399903120165937

namespace A223395

/-- `A103435(n+3)-4*A014334(n)` -/
def P4465399903120165937.Spec : Prop :=
  ∀ n, P4465399903120165937.a n = A223395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4465399903120165937.correct : P4465399903120165937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223395] [A223395.P4465399903120165937.a, A223395.P2838998395562733388.a] [A014334, A014334.P13857905234463766476.a, A103435, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a]

end A223395

/-! ## A223395.P15484780929053607497

`A014335(n+3)+A014335(n+4)+2`
-/

namespace A223395.P15484780929053607497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014335 (n + 3) + (A014335 (n + 4) + 2)

end

end A223395.P15484780929053607497

namespace A223395

/-- `A014335(n+3)+A014335(n+4)+2` -/
def P15484780929053607497.Spec : Prop :=
  ∀ n, P15484780929053607497.a n = A223395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15484780929053607497.correct : P15484780929053607497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223395] [A223395.P15484780929053607497.a, A223395.P2838998395562733388.a] [A014335, A014335.P18281927150287947530.a]

end A223395

/-!
# A223396: 4 X 4 square grid graph coloring a rectangular array: number of n X 2 0..15 arrays where 0..15 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223396, the canonical program `A223396.P12148885339713088403` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223396 has offset 1).

The definition of A223396 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223396.P12148885339713088403

`ogf((48-152x-56x^2+16x^3)/(1-10x+18x^2+9x^3-2x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223396

/-- `ogf((48-152x-56x^2+16x^3)/(1-10x+18x^2+9x^3-2x^4))` -/
def P12148885339713088403.Spec : Prop :=
  ∀ n, P12148885339713088403.a n = A223396 (n + 1)

theorem P12148885339713088403.correct : P12148885339713088403.Spec := by
  intro n
  simp only [A223396, Nat.add_sub_cancel]

end A223396

/-! ## A223396.P14938342185907943726

`A223402(∑[n+1]+2)`
-/

namespace A223396.P14938342185907943726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223402 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223396.P14938342185907943726

namespace A223396

/-- `A223402(∑[n+1]+2)` -/
def P14938342185907943726.Spec : Prop :=
  ∀ n, P14938342185907943726.a n = A223396 (n + 1)

end A223396

/-! ## A223396.P12990530687368402136

`record[A010054(n)*A223402(n+2)]`
-/

namespace A223396.P12990530687368402136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A223402 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223396.P12990530687368402136

namespace A223396

/-- `record[A010054(n)*A223402(n+2)]` -/
def P12990530687368402136.Spec : Prop :=
  ∀ n, P12990530687368402136.a n = A223396 (n + 1)

end A223396

/-! ## A223396.P5670786165138161465

`record[gcd(A073200(n), A223402(n+3))]`
-/

namespace A223396.P5670786165138161465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A073200 n) (A223402 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223396.P5670786165138161465

namespace A223396

/-- `record[gcd(A073200(n), A223402(n+3))]` -/
def P5670786165138161465.Spec : Prop :=
  ∀ n, (P5670786165138161465.a n : ℤ) = A223396 (n + 1)

end A223396

/-! ## A223396.P16545930211329295668

`record[A223402(A000096(A133310(n)))]`
-/

namespace A223396.P16545930211329295668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223402 (A000096 (A133310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223396.P16545930211329295668

namespace A223396

/-- `record[A223402(A000096(A133310(n)))]` -/
def P16545930211329295668.Spec : Prop :=
  ∀ n, P16545930211329295668.a n = A223396 (n + 1)

end A223396

/-!
# A223397: 4X4 square grid graph coloring a rectangular array: number of nX3 0..15 arrays where 0..15 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223397, there is no canonical definition to state claims against.
-/

/-! ## A223397.P17861360896512530812

`A223402(∑[n+2]+4)`
-/

namespace A223397.P17861360896512530812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223402 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223397.P17861360896512530812

/-!
# A223398: 4X4 square grid graph coloring a rectangular array: number of nX4 0..15 arrays where 0..15 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223398, there is no canonical definition to state claims against.
-/

/-! ## A223398.P15417947663702237255

`A223402(A141214(n)+7)`
-/

namespace A223398.P15417947663702237255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223402 (A141214 n + 7).toNat

end

end A223398.P15417947663702237255

/-! ## A223398.P16351417684793507827

`A223402(A141214(n+1))`
-/

namespace A223398.P16351417684793507827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223402 (A141214 (n + 1)).toNat

end

end A223398.P16351417684793507827

/-!
# A223399: 4 X 4 square grid graph coloring a rectangular array: number of n X 5 0..15 arrays where 0..15 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223399, there is no canonical definition to state claims against.
-/

/-! ## A223399.P9057520835409561714

`A223402(A167499(n+3))`
-/

namespace A223399.P9057520835409561714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223402 (A167499 (n + 3)).toNat

end

end A223399.P9057520835409561714

/-! ## A223399.P9802411038662095641

`A223402(Δ[A264443(n)])`
-/

namespace A223399.P9802411038662095641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223402 (f1 (n + 1) - f1 n).toNat

end

end A223399.P9802411038662095641

