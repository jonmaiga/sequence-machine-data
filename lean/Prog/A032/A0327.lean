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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C011
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C001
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A032701: Exactly 5 digits from {1,2,3,4,5,6,7,8,9} can precede a(n) to form a lucky number.

The programs for A032701, there is no canonical definition to state claims against.
-/

/-! ## A032701.P10683159747970419819

`or(A036447(n), A245022(A081913(n)))`
-/

namespace A032701.P10683159747970419819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A036447 n) (A245022 (A081913 n).toNat)

end

end A032701.P10683159747970419819

/-!
# A032704: Numbers k such that k prefixed by '4' and followed by '1' is prime.

The programs for A032704, there is no canonical definition to state claims against.
-/

/-! ## A032704.P9660500863984413571

`lt[A257470(n), 33%A257470(3*n+2)]`
-/

namespace A032704.P9660500863984413571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257470 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 33 (A257470 (3 * n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032704.P9660500863984413571

/-!
# A032705: Numbers k such that k prefixed by '5' and followed by '1' is prime.

The programs for A032705, there is no canonical definition to state claims against.
-/

/-! ## A032705.P1397418351920368726

`∑[dr(A281006(A112088(3*n+2)))]`
-/

namespace A032705.P1397418351920368726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A281006 (A112088 (3 * n + 2)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032705.P1397418351920368726

/-!
# A032706: Numbers k such that k prefixed by '6' and followed by '1' is prime.

The programs for A032706, there is no canonical definition to state claims against.
-/

/-! ## A032706.P16256454372293505840

`eq[A000002(n+1), A289322(A328682(3*n+2))]`
-/

namespace A032706.P16256454372293505840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289322 (A328682 (3 * n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032706.P16256454372293505840

/-!
# A032709: Numbers k such that k prefixed by '9' and followed by '1' is prime.

The programs for A032709, there is no canonical definition to state claims against.
-/

/-! ## A032709.P2583360459690863414

`A085515(3*n+2)-A279952(A110223(n+1))`
-/

namespace A032709.P2583360459690863414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085515 (3 * n + 2) - A279952 (A110223 (n + 1)).toNat

end

end A032709.P2583360459690863414

/-!
# A032710: Numbers k such that k prefixed by '1' and followed by '3' is prime.

The programs for A032710, there is no canonical definition to state claims against.
-/

/-! ## A032710.P2924076233029003646

`eq[1, A032662(A017293(n))]`
-/

namespace A032710.P2924076233029003646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017293 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032710.P2924076233029003646

/-! ## A032710.P16531697940243519102

`eq[1, A032662(A017281(n)+1)]`
-/

namespace A032710.P16531697940243519102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017281 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032710.P16531697940243519102

/-! ## A032710.P4634089236802414669

`eq[1, A032662(A008592(n)+2)]`
-/

namespace A032710.P4634089236802414669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A008592 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032710.P4634089236802414669

/-! ## A032710.P4200535673534684963

`lt[A032662(A017293(n))-1, 2/A005408(n)]`
-/

namespace A032710.P4200535673534684963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017293 n).toNat - 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A005408 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A032710.P4200535673534684963

/-! ## A032710.P12972735249493413953

`lt[A032662(A017293(n))-1, 2/A233543(n)]`
-/

namespace A032710.P12972735249493413953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017293 n).toNat - 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A233543 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A032710.P12972735249493413953

/-!
# A032711: Numbers k such that k prefixed by '2' and followed by '3' is prime.

The programs for A032711, there is no canonical definition to state claims against.
-/

/-! ## A032711.P17470018448480209962

`eq[2, A032662(A017281(1+n))]+1`
-/

namespace A032711.P17470018448480209962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017281 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A032711.P17470018448480209962

/-! ## A032711.P11488501427951689522

`eq[2, A032662((10*n+1)*A057427(n))]`
-/

namespace A032711.P11488501427951689522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 ((10 * n + 1 : ℤ) * A057427 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032711.P11488501427951689522

/-! ## A032711.P15838576781412216937

`eq[A032662(A017281(n)), A040000(n)]`
-/

namespace A032711.P15838576781412216937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017281 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032711.P15838576781412216937

/-! ## A032711.P11649522466125749044

`eq[A032662(A017281(n)), A036453(n+1)]`
-/

namespace A032711.P11649522466125749044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017281 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032711.P11649522466125749044

/-! ## A032711.P8896685365816203013

`lt[A032662(A017281(n+1)), A040000(n)+1]+1`
-/

namespace A032711.P8896685365816203013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017281 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A032711.P8896685365816203013

/-!
# A032714: Numbers k such that k prefixed by '6' and followed by '3' is prime.

The programs for A032714, there is no canonical definition to state claims against.
-/

/-! ## A032714.P15282633079185261644

`eq[A319797(A301453(n)), A341808(n+9)]`
-/

namespace A032714.P15282633079185261644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319797 (A301453 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341808 (n + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032714.P15282633079185261644

/-! ## A032714.P8881520331681339081

`lt[A350514(n), A400439(n)²]`
-/

namespace A032714.P8881520331681339081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350514 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400439 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032714.P8881520331681339081

/-!
# A032717: Numbers k such that k prefixed by '9' and followed by '3' is prime.

The programs for A032717, there is no canonical definition to state claims against.
-/

/-! ## A032717.P4644503194145709232

`A032615(or(A191426(n+1), A227133(n+5)))`
-/

namespace A032717.P4644503194145709232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032615 (Int.lor (A191426 (n + 1)) (A227133 (n + 5))).toNat

end

end A032717.P4644503194145709232

/-! ## A032717.P1748179338623900178

`lt[A019565(A319005(n)), A259784(3*n+2)]`
-/

namespace A032717.P1748179338623900178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A319005 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259784 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032717.P1748179338623900178

/-! ## A032717.P9522074290217309051

`A353833(2*(n+2))+A034188(A349199(n+1))`
-/

namespace A032717.P9522074290217309051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353833 (2 * (n + 2)) + A034188 (A349199 (n + 1)).toNat

end

end A032717.P9522074290217309051

/-! ## A032717.P2848674628881153835

`A320340(lt[A119678(3*(n+1)), A335058(2*(n+2))])`
-/

namespace A032717.P2848674628881153835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119678 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335058 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320340 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A032717.P2848674628881153835

/-!
# A032718: Numbers k such that k prefixed by '1' and followed by '7' is prime.

The programs for A032718, there is no canonical definition to state claims against.
-/

/-! ## A032718.P980054829809602064

`eq[1, A032662(10*n+6)]`
-/

namespace A032718.P980054829809602064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (10 * n + 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032718.P980054829809602064

/-! ## A032718.P13830850770374904727

`eq[A032662(A017341(n)), 1]`
-/

namespace A032718.P13830850770374904727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017341 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A032718.P13830850770374904727

/-! ## A032718.P16364501206833680513

`lt[A032662(10*n+6), A323078(A185956(n+1))]`
-/

namespace A032718.P16364501206833680513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (10 * n + 6)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323078 (A185956 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032718.P16364501206833680513

/-! ## A032718.P14833866270610237644

`lt[A130242(A032662(10*n+6)+1), 1]`
-/

namespace A032718.P14833866270610237644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130242 (A032662 (10 * n + 6) + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032718.P14833866270610237644

/-! ## A032718.P16640153340504857710

`lt[A056126(A032662(10*n+6)+1), 28]`
-/

namespace A032718.P16640153340504857710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056126 (A032662 (10 * n + 6) + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  28

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032718.P16640153340504857710

/-!
# A032719: Numbers k such that k prefixed by '2' and followed by '7' is prime.

The programs for A032719, there is no canonical definition to state claims against.
-/

/-! ## A032719.P17791668800746648398

`eq[2, A032662(10*n+5)]`
-/

namespace A032719.P17791668800746648398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (10 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032719.P17791668800746648398

/-! ## A032719.P3045224883069400610

`lt[A032662(10*n+5), A054977(n)+2]`
-/

namespace A032719.P3045224883069400610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (10 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032719.P3045224883069400610

/-! ## A032719.P16485799938876390436

`lt[A000217(A032662(10*n+5)+1), 7]`
-/

namespace A032719.P16485799938876390436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A032662 (10 * n + 5) + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032719.P16485799938876390436

/-! ## A032719.P3703062104789573661

`lt[A155212(A032662(10*n+5)-1), 13]`
-/

namespace A032719.P3703062104789573661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155212 (A032662 (10 * n + 5) - 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032719.P3703062104789573661

/-! ## A032719.P3789468547244838323

`lt[8%(A014092(A032662(10*n+5)+2)-3), 1]`
-/

namespace A032719.P3789468547244838323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 8 (A014092 (A032662 (10 * n + 5) + 2).toNat - 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032719.P3789468547244838323

/-!
# A032720: Integers that when prefixed by '3' and followed by '7' yield a prime.

The programs for A032720, there is no canonical definition to state claims against.
-/

/-! ## A032720.P15408593419398043720

`∑[A196686(A028310(n))%A204809(n+1)]`
-/

namespace A032720.P15408593419398043720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196686 (A028310 n).toNat) (A204809 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032720.P15408593419398043720

/-! ## A032720.P14165728865148908912

`lt[A239496(n+4), A266152(A092196(n+3))]`
-/

namespace A032720.P14165728865148908912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239496 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266152 (A092196 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032720.P14165728865148908912

/-! ## A032720.P17498233735388149585

`∑[A125173(A319513(n))]`
-/

namespace A032720.P17498233735388149585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125173 (A319513 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032720.P17498233735388149585

/-! ## A032720.P538887912761825188

`∑[∑[A011588(A204516(n+1))]]`
-/

namespace A032720.P538887912761825188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011588 (A204516 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032720.P538887912761825188

/-! ## A032720.P15385840004735146178

`∑[A213088(n+1)%A077622(n+1)]`
-/

namespace A032720.P15385840004735146178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A213088 (n + 1)) (A077622 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032720.P15385840004735146178

/-!
# A032721: Numbers k such that k prefixed by '4' and followed by '7' is prime.

The programs for A032721, there is no canonical definition to state claims against.
-/

/-! ## A032721.P177727215569901296

`A055570(A121519(n+1))+4`
-/

namespace A032721.P177727215569901296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055570 (A121519 (n + 1)).toNat + 4

end

end A032721.P177727215569901296

/-!
# A032725: Numbers k such that k prefixed by '9' and followed by '7' is prime.

The programs for A032725, there is no canonical definition to state claims against.
-/

/-! ## A032725.P15315546699801837897

`eq[A065359(n), A089809(A000041(n))]`
-/

namespace A032725.P15315546699801837897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065359 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089809 (A000041 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032725.P15315546699801837897

/-! ## A032725.P12846524875286818851

`lt[A372554(A000045(n)), A027750(n+1)]`
-/

namespace A032725.P12846524875286818851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372554 (A000045 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032725.P12846524875286818851

/-! ## A032725.P6403003819103311641

`lt[A218993(n+2), A020639(A219041(n+3))]`
-/

namespace A032725.P6403003819103311641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218993 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A219041 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032725.P6403003819103311641

/-!
# A032726: Numbers k such that k prefixed by '1' and followed by '9' is a prime.

The programs for A032726, there is no canonical definition to state claims against.
-/

/-! ## A032726.P8324100388054004479

`eq[1, A032662(A017365(n))]`
-/

namespace A032726.P8324100388054004479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017365 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032726.P8324100388054004479

/-! ## A032726.P4796044508388405106

`eq[1, A032662(A017353(n)+1)]`
-/

namespace A032726.P4796044508388405106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017353 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032726.P4796044508388405106

/-! ## A032726.P2541882880301708359

`lt[A032662(A017341(n)+2), 3]`
-/

namespace A032726.P2541882880301708359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017341 n + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032726.P2541882880301708359

/-!
# A032727: Numbers k such that k prefixed by '2' and followed by '9' is prime.

The programs for A032727, there is no canonical definition to state claims against.
-/

/-! ## A032727.P13425262104319761551

`eq[2, A032662(A017353(n+1))]+1`
-/

namespace A032727.P13425262104319761551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017353 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A032727.P13425262104319761551

/-! ## A032727.P1366891924263192944

`lt[A032662(A017353(n+2)), 3]+2`
-/

namespace A032727.P1366891924263192944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017353 (n + 2)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A032727.P1366891924263192944

/-! ## A032727.P5655952216441395308

`lt[A032662(A017353(n))*n/3, n]`
-/

namespace A032727.P5655952216441395308
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032662 (A017353 n).toNat : ℚ) * ((n : ℚ) / 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A032727.P5655952216441395308

/-! ## A032727.P14963219242455544880

`eq[A032662(A017353(n)), A040000(n)]`
-/

namespace A032727.P14963219242455544880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017353 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032727.P14963219242455544880

/-! ## A032727.P6597073681985454439

`eq[A057427(n)+1, A032662(A017353(n))]`
-/

namespace A032727.P6597073681985454439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 (A017353 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032727.P6597073681985454439

/-!
# A032729: Numbers k such that k prefixed by '4' and followed by '9' is prime.

The programs for A032729, there is no canonical definition to state claims against.
-/

/-! ## A032729.P16059746482047247591

`eq[A007318(A023358(n)), A161789(n+1)]`
-/

namespace A032729.P16059746482047247591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A023358 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161789 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032729.P16059746482047247591

/-! ## A032729.P2554782715065497055

`A032766(eq[A051777(n+1), A326461(n)])`
-/

namespace A032729.P2554782715065497055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326461 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A032729.P2554782715065497055

/-! ## A032729.P456478638216249059

`A115392(n+1)-A355937(A001008(n+1))`
-/

namespace A032729.P456478638216249059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115392 (n + 1) - A355937 (A001008 (n + 1)).toNat

end

end A032729.P456478638216249059

/-! ## A032729.P14592636159550983264

`∑[A218828(2^A317492(n+1))]-A187783(n)`
-/

namespace A032729.P14592636159550983264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218828 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A317492 (n + 1) : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A187783 n

end

end A032729.P14592636159550983264

/-! ## A032729.P9058297530519229960

`∑[A218828(2^A331914(n+1))]-A187783(n)`
-/

namespace A032729.P9058297530519229960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218828 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A331914 (n + 1) : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A187783 n

end

end A032729.P9058297530519229960

/-!
# A032732: Numbers k such that k prefixed by '7' and followed by '9' is prime.

The programs for A032732, there is no canonical definition to state claims against.
-/

/-! ## A032732.P105993933225862975

`eq[A034093(n+1), A034093(A233543(n))]`
-/

namespace A032732.P105993933225862975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034093 (A233543 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032732.P105993933225862975

/-!
# A032737: Composite numbers k such that all the decimal concatenations ik and ikj (i, j = 1...9) are also composite.

The programs for A032737, there is no canonical definition to state claims against.
-/

/-! ## A032737.P141299410288751578

`A032734(lt[A032739(3*n+1), A032760(n+1)])`
-/

namespace A032737.P141299410288751578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032739 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032734 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A032737.P141299410288751578

/-! ## A032737.P16271892001270636219

`filter[A032734(n+1), A381735(#)]`
-/

namespace A032737.P16271892001270636219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032734 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A381735 (f1 j).toNat = 1) n)

end

end A032737.P16271892001270636219

/-!
# A032738: a(n) cannot be prefixed or followed by any digit to form a prime ('empty' prefixes and suffixes are allowed).

The programs for A032738, there is no canonical definition to state claims against.
-/

/-! ## A032738.P1915357851924598657

`∩[A032736(n+1), A032737(n+1)]`
-/

namespace A032738.P1915357851924598657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032736 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032737 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032738.P1915357851924598657

/-! ## A032738.P3084451434669493651

`A032736(comp[A173094(n+1)%A032684(n+1)])`
-/

namespace A032738.P3084451434669493651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A173094 (n + 1)) (A032684 (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032736 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A032738.P3084451434669493651

/-!
# A032739: a(n) = floor( (Pi/e)^n ).

The programs for A032739, there is no canonical definition to state claims against.
-/

/-! ## A032739.P7312826349569755254

`A121279(n)-n²%(n+1)`
-/

namespace A032739.P7312826349569755254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121279 n - ((n ^ 2 % (n + 1) : ℕ) : ℤ)

end

end A032739.P7312826349569755254

/-! ## A032739.P7218624786665806021

`A121279(n)+A057428(n)`
-/

namespace A032739.P7218624786665806021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121279 n + A057428 n

end

end A032739.P7218624786665806021

/-! ## A032739.P824265353284578352

`A121279(n)-A057427(n)`
-/

namespace A032739.P824265353284578352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121279 n - A057427 n

end

end A032739.P824265353284578352

/-! ## A032739.P3435786413436112162

`A121279(n)-char[A038722(n+1)]`
-/

namespace A032739.P3435786413436112162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121279 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A032739.P3435786413436112162

/-! ## A032739.P8105580095886348008

`A121279(n)-A001221(A001316(n))`
-/

namespace A032739.P8105580095886348008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121279 n - A001221 (A001316 n).toNat

end

end A032739.P8105580095886348008

/-! ## A032739.P13968513026761579815

`A121279(n)+A121283(n)-A121282(n)`
-/

namespace A032739.P13968513026761579815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121279 n + (A121283 n - A121282 n)

end

end A032739.P13968513026761579815

/-!
# A032740: Numbers k such that k is a substring of 2^k.

The programs for A032740, there is no canonical definition to state claims against.
-/

/-! ## A032740.P1559253086642578836

`eq[2, A061280(n+1)]+1`
-/

namespace A032740.P1559253086642578836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061280 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A032740.P1559253086642578836

/-! ## A032740.P17396465593088202182

`eq[2, A061280(A028310(n))]`
-/

namespace A032740.P17396465593088202182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061280 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032740.P17396465593088202182

/-! ## A032740.P5711758444578267939

`eq[2, A061280(A153151(n+1))]`
-/

namespace A032740.P5711758444578267939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061280 (A153151 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032740.P5711758444578267939

/-! ## A032740.P5078460075277275839

`A153152(eq[2, A061280(n+1)])`
-/

namespace A032740.P5078460075277275839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061280 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A032740.P5078460075277275839

/-! ## A032740.P12554288910953057444

`eq[2, A061280(A065033(2*n))]`
-/

namespace A032740.P12554288910953057444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061280 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032740.P12554288910953057444

/-! ## A032740.P16981150062117428941

`eq[2, A061280(A233583(n+1))]`
-/

namespace A032740.P16981150062117428941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061280 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032740.P16981150062117428941

/-!
# A032741: a(0) = 0; for n > 0, a(n) = number of proper divisors of n (divisors of n which are less than n).

The programs for A032741, the canonical program `A032741.P7902726259890016945` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032741 has offset 0).

The definition of A032741 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032741.P7902726259890016945

`∑{#}[floor(n/2)-1, A051731(C(n-(#+1), 2)+#+1)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A032741

/-- `∑{#}[floor(n/2)-1, A051731(C(n-(#+1), 2)+#+1)]` -/
def P7902726259890016945.Spec : Prop :=
  ∀ n, P7902726259890016945.a n = A032741 n

theorem P7902726259890016945.correct : P7902726259890016945.Spec := by
  intro n
  simp only [A032741]

end A032741

/-! ## A032741.P17577777098867150200

`∑{d}[n, floor(atan(#))]`
-/

namespace A032741.P17577777098867150200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌊Real.arctan (d : ℝ)⌋

end

end A032741.P17577777098867150200

namespace A032741

/-- `∑{d}[n, floor(atan(#))]` -/
def P17577777098867150200.Spec : Prop :=
  ∀ n, P17577777098867150200.a n = A032741 n

end A032741

/-! ## A032741.P10589223118001378203

`floor(∑{d}[n, tanh(sqrt(#))])`
-/

namespace A032741.P10589223118001378203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ d ∈ Nat.divisors (f1 n), Real.tanh (Real.sqrt (d : ℝ))⌋

end

end A032741.P10589223118001378203

namespace A032741

/-- `floor(∑{d}[n, tanh(sqrt(#))])` -/
def P10589223118001378203.Spec : Prop :=
  ∀ n, P10589223118001378203.a n = A032741 n

end A032741

/-! ## A032741.P1150663892915647765

`∑{d}[n, ceil(log(atan(#)))]`
-/

namespace A032741.P1150663892915647765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈Real.log (Real.arctan (d : ℝ))⌉

end

end A032741.P1150663892915647765

namespace A032741

/-- `∑{d}[n, ceil(log(atan(#)))]` -/
def P1150663892915647765.Spec : Prop :=
  ∀ n, P1150663892915647765.a n = A032741 n

end A032741

/-! ## A032741.P10567652278805432985

`∑{d}[n, round(atan(log(#)))]`
-/

namespace A032741.P10567652278805432985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.roundAway (Real.arctan (Real.log (d : ℝ)))

end

end A032741.P10567652278805432985

namespace A032741

/-- `∑{d}[n, round(atan(log(#)))]` -/
def P10567652278805432985.Spec : Prop :=
  ∀ n, P10567652278805432985.a n = A032741 n

end A032741

/-! ## A032741.P11308473069865575294

`∑{d}[n, ceil(log2(atan(#)))]`
-/

namespace A032741.P11308473069865575294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈Real.logb 2 (Real.arctan (d : ℝ))⌉

end

end A032741.P11308473069865575294

namespace A032741

/-- `∑{d}[n, ceil(log2(atan(#)))]` -/
def P11308473069865575294.Spec : Prop :=
  ∀ n, P11308473069865575294.a n = A032741 n

end A032741

/-! ## A032741.P4782279021447478375

`log2(∏{d}[n, ceil(atan(#))])`
-/

namespace A032741.P4782279021447478375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((∏ d ∈ Nat.divisors (f1 n), ⌈Real.arctan (d : ℝ)⌉ : ℤ) : ℝ)

end

end A032741.P4782279021447478375

namespace A032741

/-- `log2(∏{d}[n, ceil(atan(#))])` -/
def P4782279021447478375.Spec : Prop :=
  ∀ n, P4782279021447478375.a n = (A032741 n : ℝ)

end A032741

/-! ## A032741.P1827695122655073022

`∑{d}[n, ceil(tanh(log(#)))]`
-/

namespace A032741.P1827695122655073022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈Real.tanh (Real.log (d : ℝ))⌉

end

end A032741.P1827695122655073022

namespace A032741

/-- `∑{d}[n, ceil(tanh(log(#)))]` -/
def P1827695122655073022.Spec : Prop :=
  ∀ n, P1827695122655073022.a n = A032741 n

end A032741

/-! ## A032741.P5886431450298353381

`∑{d}[n, round(tanh(log(#)))]`
-/

namespace A032741.P5886431450298353381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.roundAway (Real.tanh (Real.log (d : ℝ)))

end

end A032741.P5886431450298353381

namespace A032741

/-- `∑{d}[n, round(tanh(log(#)))]` -/
def P5886431450298353381.Spec : Prop :=
  ∀ n, P5886431450298353381.a n = A032741 n

end A032741

/-! ## A032741.P8948950259313895291

`ceil(∑{d}[n, tanh(log2(#))])`
-/

namespace A032741.P8948950259313895291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ d ∈ Nat.divisors (f1 n), Real.tanh (Real.logb 2 (d : ℝ))⌉

end

end A032741.P8948950259313895291

namespace A032741

/-- `ceil(∑{d}[n, tanh(log2(#))])` -/
def P8948950259313895291.Spec : Prop :=
  ∀ n, P8948950259313895291.a n = A032741 n

end A032741

/-! ## A032741.P17563847220500694459

`round(∑{d}[n, tanh(log2(#))])`
-/

namespace A032741.P17563847220500694459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ d ∈ Nat.divisors (f1 n), Real.tanh (Real.logb 2 (d : ℝ)))

end

end A032741.P17563847220500694459

namespace A032741

/-- `round(∑{d}[n, tanh(log2(#))])` -/
def P17563847220500694459.Spec : Prop :=
  ∀ n, P17563847220500694459.a n = A032741 n

end A032741

/-! ## A032741.P17065457709138233979

`floor(∑{d}[n, cos(acot(#))])`
-/

namespace A032741.P17065457709138233979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ d ∈ Nat.divisors (f1 n), Real.cos (SequenceMachineLib.acot (d : ℝ))⌋

end

end A032741.P17065457709138233979

namespace A032741

/-- `floor(∑{d}[n, cos(acot(#))])` -/
def P17065457709138233979.Spec : Prop :=
  ∀ n, P17065457709138233979.a n = A032741 n

end A032741

/-! ## A032741.P3957354489522217712

`∑{d}[n, floor(acos(acot(#)))]`
-/

namespace A032741.P3957354489522217712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌊Real.arccos (SequenceMachineLib.acot (d : ℝ))⌋

end

end A032741.P3957354489522217712

namespace A032741

/-- `∑{d}[n, floor(acos(acot(#)))]` -/
def P3957354489522217712.Spec : Prop :=
  ∀ n, P3957354489522217712.a n = A032741 n

end A032741

/-! ## A032741.P13195441940189082225

`∑{d}[n, floor(acot(acot(#)))]`
-/

namespace A032741.P13195441940189082225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌊SequenceMachineLib.acot (SequenceMachineLib.acot (d : ℝ))⌋

end

end A032741.P13195441940189082225

namespace A032741

/-- `∑{d}[n, floor(acot(acot(#)))]` -/
def P13195441940189082225.Spec : Prop :=
  ∀ n, P13195441940189082225.a n = A032741 n

end A032741

/-! ## A032741.P3022166995030670566

`∏{e}[n, #+1]-1`
-/

namespace A032741.P3022166995030670566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) - 1

end

end A032741.P3022166995030670566

namespace A032741

/-- `∏{e}[n, #+1]-1` -/
def P3022166995030670566.Spec : Prop :=
  ∀ n, P3022166995030670566.a n = A032741 n

end A032741

/-! ## A032741.P13705683194756215163

`∑{d}[n, (n+1)%#]`
-/

namespace A032741.P13705683194756215163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n + 1) % d

end

end A032741.P13705683194756215163

namespace A032741

/-- `∑{d}[n, (n+1)%#]` -/
def P13705683194756215163.Spec : Prop :=
  ∀ n, (P13705683194756215163.a n : ℤ) = A032741 n

end A032741

/-! ## A032741.P10962728146357604194

`∑{d}[n, 1-C(#, n)]`
-/

namespace A032741.P10962728146357604194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 - (Nat.choose d n : ℤ))

end

end A032741.P10962728146357604194

namespace A032741

/-- `∑{d}[n, 1-C(#, n)]` -/
def P10962728146357604194.Spec : Prop :=
  ∀ n, P10962728146357604194.a n = A032741 n

end A032741

/-! ## A032741.P7028922532372754502

`∑{d}[n, (-1%#)²]`
-/

namespace A032741.P7028922532372754502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (-1) (d : ℤ) ^ 2

end

end A032741.P7028922532372754502

namespace A032741

/-- `∑{d}[n, (-1%#)²]` -/
def P7028922532372754502.Spec : Prop :=
  ∀ n, P7028922532372754502.a n = A032741 n

end A032741

/-! ## A032741.P15739593554188878081

`∑{d}[n, #%n/#]`
-/

namespace A032741.P15739593554188878081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d % n : ℕ) : ℚ) / (d : ℚ)

end

end A032741.P15739593554188878081

namespace A032741

/-- `∑{d}[n, #%n/#]` -/
def P15739593554188878081.Spec : Prop :=
  ∀ n, P15739593554188878081.a n = (A032741 n : ℚ)

end A032741

/-! ## A032741.P9562637953830294647

`∑{d}[n, 1-floor(1/#)]`
-/

namespace A032741.P9562637953830294647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 - ⌊1 / (d : ℚ)⌋)

end

end A032741.P9562637953830294647

namespace A032741

/-- `∑{d}[n, 1-floor(1/#)]` -/
def P9562637953830294647.Spec : Prop :=
  ∀ n, P9562637953830294647.a n = A032741 n

end A032741

/-!
# A032742: a(1) = 1; for n > 1, a(n) = largest proper divisor of n (that is, for n>1, maximum divisor d of n in range 1 <= d < n).

The programs for A032742, the canonical program `A032742.P14489579072839730134` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032742 has offset 1).

The definition of A032742 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032742.P751691556863743115

`n+1-A060681(n+1)`
-/

namespace A032742.P751691556863743115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A060681 (n + 1)

end

end A032742.P751691556863743115

namespace A032742

/-- `n+1-A060681(n+1)` -/
def P751691556863743115.Spec : Prop :=
  ∀ n, P751691556863743115.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P14489579072839730134

`(n+1)/A020639(n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A032742

/-- `(n+1)/A020639(n+1)` -/
def P14489579072839730134.Spec : Prop :=
  ∀ n, P14489579072839730134.a n = (A032742 (n + 1) : ℚ)

end A032742

/-! ## A032742.P14444360734970305146

`A130064(n+1)/A006530(n+1)`
-/

namespace A032742.P14444360734970305146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130064 (n + 1) : ℚ) / (A006530 (n + 1) : ℚ)

end

end A032742.P14444360734970305146

namespace A032742

/-- `A130064(n+1)/A006530(n+1)` -/
def P14444360734970305146.Spec : Prop :=
  ∀ n, P14444360734970305146.a n = (A032742 (n + 1) : ℚ)

end A032742

/-! ## A032742.P2483199935632583142

`A250246(A302042(A250245(n+1)))`
-/

namespace A032742.P2483199935632583142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250246 (A302042 (A250245 (n + 1)).toNat).toNat

end

end A032742.P2483199935632583142

namespace A032742

/-- `A250246(A302042(A250245(n+1)))` -/
def P2483199935632583142.Spec : Prop :=
  ∀ n, P2483199935632583142.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P6970114457773550993

`A302026(A302032(A302025(n+1)))`
-/

namespace A032742.P6970114457773550993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302026 (A302032 (A302025 (n + 1)).toNat).toNat

end

end A032742.P6970114457773550993

namespace A032742

/-- `A302026(A302032(A302025(n+1)))` -/
def P6970114457773550993.Spec : Prop :=
  ∀ n, P6970114457773550993.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P939960799742925012

`A117358(4*(n+1))`
-/

namespace A032742.P939960799742925012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117358 (4 * (n + 1))

end

end A032742.P939960799742925012

namespace A032742

/-- `A117358(4*(n+1))` -/
def P939960799742925012.Spec : Prop :=
  ∀ n, P939960799742925012.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P10448699465467546756

`∑{d}[n+1, A300236(#)]`
-/

namespace A032742.P10448699465467546756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A300236 d

end

end A032742.P10448699465467546756

namespace A032742

/-- `∑{d}[n+1, A300236(#)]` -/
def P10448699465467546756.Spec : Prop :=
  ∀ n, P10448699465467546756.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P15634053372645300551

`gcd(∑[n], A322982(n+1))`
-/

namespace A032742.P15634053372645300551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A322982 (n + 1))

end

end A032742.P15634053372645300551

namespace A032742

/-- `gcd(∑[n], A322982(n+1))` -/
def P15634053372645300551.Spec : Prop :=
  ∀ n, (P15634053372645300551.a n : ℤ) = A032742 (n + 1)

end A032742

/-! ## A032742.P4369684260162822148

`gcd(n+1, A126286(n+1))`
-/

namespace A032742.P4369684260162822148
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A126286 (n + 1))

end

end A032742.P4369684260162822148

namespace A032742

/-- `gcd(n+1, A126286(n+1))` -/
def P4369684260162822148.Spec : Prop :=
  ∀ n, (P4369684260162822148.a n : ℤ) = A032742 (n + 1)

end A032742

/-! ## A032742.P9425976645740255619

`xor(n+1, A106409(n+1))`
-/

namespace A032742.P9425976645740255619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A106409 (n + 1))

end

end A032742.P9425976645740255619

namespace A032742

/-- `xor(n+1, A106409(n+1))` -/
def P9425976645740255619.Spec : Prop :=
  ∀ n, P9425976645740255619.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P8876471548428320874

`(n+1)²/A285109(n+1)`
-/

namespace A032742.P8876471548428320874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A285109 (n + 1) : ℚ)

end

end A032742.P8876471548428320874

namespace A032742

/-- `(n+1)²/A285109(n+1)` -/
def P8876471548428320874.Spec : Prop :=
  ∀ n, P8876471548428320874.a n = (A032742 (n + 1) : ℚ)

end A032742

/-! ## A032742.P13082112810801511798

`(n+1)/sqrt(A088377(n+1))`
-/

namespace A032742.P13082112810801511798
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.sqrt (A088377 (n + 1) : ℝ)

end

end A032742.P13082112810801511798

namespace A032742

/-- `(n+1)/sqrt(A088377(n+1))` -/
def P13082112810801511798.Spec : Prop :=
  ∀ n, P13082112810801511798.a n = (A032742 (n + 1) : ℝ)

end A032742

/-! ## A032742.P7659441343192137836

`gcd(1-n², A220096(n+1))`
-/

namespace A032742.P7659441343192137836
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - (n ^ 2 : ℤ)) (A220096 (n + 1))

end

end A032742.P7659441343192137836

namespace A032742

/-- `gcd(1-n², A220096(n+1))` -/
def P7659441343192137836.Spec : Prop :=
  ∀ n, (P7659441343192137836.a n : ℤ) = A032742 (n + 1)

end A032742

/-! ## A032742.P1502591630863002640

`ceil((n+1)/A074828(n+1))`
-/

namespace A032742.P1502591630863002640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / (A074828 (n + 1) : ℚ)⌉

end

end A032742.P1502591630863002640

namespace A032742

/-- `ceil((n+1)/A074828(n+1))` -/
def P1502591630863002640.Spec : Prop :=
  ∀ n, P1502591630863002640.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P11723638899232586545

`(n+1)/(A061228(n+1)-(n+1))`
-/

namespace A032742.P11723638899232586545
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A061228 (n + 1) - (n + 1 : ℤ) : ℚ)

end

end A032742.P11723638899232586545

namespace A032742

/-- `(n+1)/(A061228(n+1)-(n+1))` -/
def P11723638899232586545.Spec : Prop :=
  ∀ n, P11723638899232586545.a n = (A032742 (n + 1) : ℚ)

end A032742

/-! ## A032742.P15330773373883704393

`A089196(A028310(n))+1`
-/

namespace A032742.P15330773373883704393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089196 (A028310 n).toNat + 1

end

end A032742.P15330773373883704393

namespace A032742

/-- `A089196(A028310(n))+1` -/
def P15330773373883704393.Spec : Prop :=
  ∀ n, P15330773373883704393.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P16397430712327390633

`A117818(A005451(n+1))`
-/

namespace A032742.P16397430712327390633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117818 (A005451 (n + 1)).toNat

end

end A032742.P16397430712327390633

namespace A032742

/-- `A117818(A005451(n+1))` -/
def P16397430712327390633.Spec : Prop :=
  ∀ n, P16397430712327390633.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P10506144504257872715

`A004525(A286472(n+1))`
-/

namespace A032742.P10506144504257872715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A286472 (n + 1)).toNat

end

end A032742.P10506144504257872715

namespace A032742

/-- `A004525(A286472(n+1))` -/
def P10506144504257872715.Spec : Prop :=
  ∀ n, P10506144504257872715.a n = A032742 (n + 1)

end A032742

/-! ## A032742.P11053793309415093568

`gcd(A005920(n), A126287(n+1))`
-/

namespace A032742.P11053793309415093568
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005920 n) (A126287 (n + 1))

end

end A032742.P11053793309415093568

namespace A032742

/-- `gcd(A005920(n), A126287(n+1))` -/
def P11053793309415093568.Spec : Prop :=
  ∀ n, (P11053793309415093568.a n : ℤ) = A032742 (n + 1)

end A032742

/-!
# A032743: Super-2 Numbers (2 * n^2 contains substring '22' in its decimal expansion).

The programs for A032743, there is no canonical definition to state claims against.
-/

/-! ## A032743.P2019806037062540166

`lt[A001356(2*(n+1)), A000005(A001368(n))]`
-/

namespace A032743.P2019806037062540166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001356 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A001368 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032743.P2019806037062540166

/-!
# A032750: Palindromic Super-2 Numbers.

The programs for A032750, there is no canonical definition to state claims against.
-/

/-! ## A032750.P12914902599203950868

`∩[A002113(n+1), A032743(n+1)]`
-/

namespace A032750.P12914902599203950868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032743 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032750.P12914902599203950868

/-! ## A032750.P13937604195908921978

`∩[A032743(n+1), A083158(n+1)]`
-/

namespace A032750.P13937604195908921978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032750.P13937604195908921978

/-! ## A032750.P7846480092669254381

`filter[A032743(n+1), A136522(#)]`
-/

namespace A032750.P7846480092669254381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032743 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A032750.P7846480092669254381

/-!
# A032758: Undulating primes (digits alternate).

The programs for A032758, there is no canonical definition to state claims against.
-/

/-! ## A032758.P3557064816189600426

`∩[A030291(n+1), A033619(A183217(n+1))]`
-/

namespace A032758.P3557064816189600426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030291 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033619 (A183217 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032758.P3557064816189600426

/-! ## A032758.P11611883089369822497

`∩[A030291(n+1), A033619(A318536(n+1))]`
-/

namespace A032758.P11611883089369822497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030291 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033619 (A318536 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032758.P11611883089369822497

/-! ## A032758.P3412373763917270775

`p?[A242541(n+1)+char[4]]`
-/

namespace A032758.P3412373763917270775
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242541 (n + 1) + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A032758.P3412373763917270775

/-! ## A032758.P16553908369166170730

`∩[A030291(n+1), A050757(n+1)]`
-/

namespace A032758.P16553908369166170730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030291 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032758.P16553908369166170730

/-! ## A032758.P2289612471152296074

`∩[A033619(n+1), A050757(n+1)]`
-/

namespace A032758.P2289612471152296074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032758.P2289612471152296074

/-!
# A032762: Take list of integers n >= 0, move left digit of each term to end of previous term.

The programs for A032762, there is no canonical definition to state claims against.
-/

/-! ## A032762.P12264678553831688130

`A004086(n)-Δ[A347470(A055649(n))]`
-/

namespace A032762.P12264678553831688130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347470 (A055649 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 n - (f1 (n + 1) - f1 n)

end

end A032762.P12264678553831688130

/-! ## A032762.P2777523381124920361

`A004086(n)-A347470(∑[A023923(n)])`
-/

namespace A032762.P2777523381124920361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023923 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 n - A347470 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A032762.P2777523381124920361

/-! ## A032762.P9175292614654772532

`A077028(A025707(n))%A061954(n+1)`
-/

namespace A032762.P9175292614654772532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077028 (A025707 n).toNat) (A061954 (n + 1))

end

end A032762.P9175292614654772532

/-!
# A032763: Take list of even numbers, move left digit of each term to end of previous term.

The programs for A032763, there is no canonical definition to state claims against.
-/

/-! ## A032763.P11125813546640764177

`A032762(A214671(n)%A005006(n+1))`
-/

namespace A032763.P11125813546640764177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032762 (Int.tmod (A214671 n) (A005006 (n + 1))).toNat

end

end A032763.P11125813546640764177

/-!
# A032764: Take list of odd numbers, move left digit of each term to end of previous term.

The programs for A032764, there is no canonical definition to state claims against.
-/

/-! ## A032764.P12651893349437612909

`A032762(2*n)+char[5-A052307(n)]`
-/

namespace A032764.P12651893349437612909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - A052307 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032762 (2 * n) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A032764.P12651893349437612909

/-! ## A032764.P4693840431948680305

`A036987(A138902(2*n))+A032762(2*n)`
-/

namespace A032764.P4693840431948680305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A138902 (2 * n)).toNat + A032762 (2 * n)

end

end A032764.P4693840431948680305

/-! ## A032764.P5032001865223911182

`A036987(A226087(n+3)%A354434(n+1))+A032762(2*n)`
-/

namespace A032764.P5032001865223911182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (Int.tmod (A226087 (n + 3)) (A354434 (n + 1))).toNat + A032762 (2 * n)

end

end A032764.P5032001865223911182

/-! ## A032764.P1463767248410687578

`or(A000035(A032762(2*n+1)), A032762(2*n))`
-/

namespace A032764.P1463767248410687578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000035 (A032762 (2 * n + 1)).toNat) (A032762 (2 * n))

end

end A032764.P1463767248410687578

/-! ## A032764.P5366646954048886569

`A036987(A226087(n+2)%A258324(n+1))+A032762(2*n)`
-/

namespace A032764.P5366646954048886569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (Int.tmod (A226087 (n + 2)) (A258324 (n + 1))).toNat + A032762 (2 * n)

end

end A032764.P5366646954048886569

/-! ## A032764.P3795911027164862087

`A036987(ceil((n-2)*n/3))+A032762(2*n)`
-/

namespace A032764.P3795911027164862087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 ⌈(((n : ℤ) - 2) * (n : ℤ) : ℚ) / 3⌉.toNat + A032762 (2 * n)

end

end A032764.P3795911027164862087

/-! ## A032764.P3316391834212202310

`or(A000007(A325695(n)), A032762(2*n))`
-/

namespace A032764.P3316391834212202310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 (A325695 n).toNat) (A032762 (2 * n))

end

end A032764.P3316391834212202310

/-!
# A032765: a(n) = floor(n*(n+1)*(n+2) / (n + n+1 + n+2)) = floor(n*(n+2)/3).

The programs for A032765, the canonical program `A032765.P11160371011652700691` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032765 has offset 0).

The definition of A032765 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n+2)/3)` (program `A032765.P11160371011652700691`, by `A032765.P11160371011652700691.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A032765.P11160371011652700691

`floor(n*(n+2)/3)`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032765

/-- `floor(n*(n+2)/3)` -/
def P11160371011652700691.Spec : Prop :=
  ∀ n, P11160371011652700691.a n = A032765 n

theorem P11160371011652700691.correct : P11160371011652700691.Spec := by
  intro n
  simp only [A032765]

end A032765

/-! ## A032765.P269867154679510697

`ogf((x+2x^3-x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A032765.P269867154679510697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 2, -1] [1, -2, 1, -1, 2, -1] n

end

end A032765.P269867154679510697

namespace A032765

/-- `ogf((x+2x^3-x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P269867154679510697.Spec : Prop :=
  ∀ n, P269867154679510697.a n = A032765 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P269867154679510697.correct : P269867154679510697.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032765, Nat.add_sub_cancel, A032765.P269867154679510697.a, A032765.P11160371011652700691.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A032765

/-! ## A032765.P17282844330467886967

`floor(n*(n+1)*(n+2)/(n+n+1+n+2))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A032765.P17282844330467886967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (n + 1) * (n + 2) : ℚ) / (n + n + 1 + n + 2 : ℚ)⌋

end

end A032765.P17282844330467886967

namespace A032765

/-- `floor(n*(n+1)*(n+2)/(n+n+1+n+2))` -/
def P17282844330467886967.Spec : Prop :=
  ∀ n, P17282844330467886967.a n = A032765 n

end A032765

/-! ## A032765.P7536682220020521204

`record[floor((n-2)/3*n)]`
-/

namespace A032765.P7536682220020521204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 2 : ℚ) / 3 * (n : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032765.P7536682220020521204

namespace A032765

/-- `record[floor((n-2)/3*n)]` -/
def P7536682220020521204.Spec : Prop :=
  ∀ n, P7536682220020521204.a n = A032765 n

end A032765

/-! ## A032765.P13442076396296445745

`∑[n]-ceil(C(n, 2)/3)`
-/

namespace A032765.P13442076396296445745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ⌈(Nat.choose n 2 : ℚ) / 3⌉

end

end A032765.P13442076396296445745

namespace A032765

/-- `∑[n]-ceil(C(n, 2)/3)` -/
def P13442076396296445745.Spec : Prop :=
  ∀ n, P13442076396296445745.a n = A032765 n

end A032765

/-! ## A032765.P8009770626293118035

`round(n/sinh(3/(n+2)))`
-/

namespace A032765.P8009770626293118035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) / Real.sinh (3 / (n + 2 : ℚ) : ℝ))

end

end A032765.P8009770626293118035

namespace A032765

/-- `round(n/sinh(3/(n+2)))` -/
def P8009770626293118035.Spec : Prop :=
  ∀ n, P8009770626293118035.a n = A032765 n

end A032765

/-! ## A032765.P16295462138201955781

`ceil(record[(1-n)²/3-1])`
-/

namespace A032765.P16295462138201955781
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2 : ℚ) / 3 - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉

end

end A032765.P16295462138201955781

namespace A032765

/-- `ceil(record[(1-n)²/3-1])` -/
def P16295462138201955781.Spec : Prop :=
  ∀ n, P16295462138201955781.a n = A032765 n

end A032765

/-! ## A032765.P9035662184054351620

`round(record[((1-n)²-2)/3])`
-/

namespace A032765.P9035662184054351620
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2 - 2 : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A032765.P9035662184054351620

namespace A032765

/-- `round(record[((1-n)²-2)/3])` -/
def P9035662184054351620.Spec : Prop :=
  ∀ n, P9035662184054351620.a n = A032765 n

end A032765

/-! ## A032765.P5267612510774836889

`round((n+1)²/3-cos(1))`
-/

namespace A032765.P5267612510774836889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n + 1) ^ 2 : ℚ) / 3 : ℝ) - Real.cos (1 : ℝ))

end

end A032765.P5267612510774836889

namespace A032765

/-- `round((n+1)²/3-cos(1))` -/
def P5267612510774836889.Spec : Prop :=
  ∀ n, P5267612510774836889.a n = A032765 n

end A032765

/-! ## A032765.P6341568634821826268

`round((tan(2)+(n+1)²)/3)`
-/

namespace A032765.P6341568634821826268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.tan (2 : ℝ) + ((n + 1) ^ 2 : ℝ)) / 3)

end

end A032765.P6341568634821826268

namespace A032765

/-- `round((tan(2)+(n+1)²)/3)` -/
def P6341568634821826268.Spec : Prop :=
  ∀ n, P6341568634821826268.a n = A032765 n

end A032765

/-! ## A032765.P1634066670774517664

`round(((n+1)²-asin(1))/3)`
-/

namespace A032765.P1634066670774517664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n + 1) ^ 2 : ℝ) - Real.arcsin (1 : ℝ)) / 3)

end

end A032765.P1634066670774517664

namespace A032765

/-- `round(((n+1)²-asin(1))/3)` -/
def P1634066670774517664.Spec : Prop :=
  ∀ n, P1634066670774517664.a n = A032765 n

end A032765

/-! ## A032765.P6708147407351038794

`round((n+1)²/3-atan(1))`
-/

namespace A032765.P6708147407351038794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n + 1) ^ 2 : ℚ) / 3 : ℝ) - Real.arctan (1 : ℝ))

end

end A032765.P6708147407351038794

namespace A032765

/-- `round((n+1)²/3-atan(1))` -/
def P6708147407351038794.Spec : Prop :=
  ∀ n, P6708147407351038794.a n = A032765 n

end A032765

/-! ## A032765.P13352678278013116936

`ceil((n+1)²/3-atan(2))`
-/

namespace A032765.P13352678278013116936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n + 1) ^ 2 : ℚ) / 3 : ℝ) - Real.arctan (2 : ℝ)⌉

end

end A032765.P13352678278013116936

namespace A032765

/-- `ceil((n+1)²/3-atan(2))` -/
def P13352678278013116936.Spec : Prop :=
  ∀ n, P13352678278013116936.a n = A032765 n

end A032765

/-! ## A032765.P14777911675586012222

`round(((n+1)²-cosh(1))/3)`
-/

namespace A032765.P14777911675586012222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n + 1) ^ 2 : ℝ) - Real.cosh (1 : ℝ)) / 3)

end

end A032765.P14777911675586012222

namespace A032765

/-- `round(((n+1)²-cosh(1))/3)` -/
def P14777911675586012222.Spec : Prop :=
  ∀ n, P14777911675586012222.a n = A032765 n

end A032765

/-! ## A032765.P11553376976731789538

`ceil(((n+1)²-cosh(2))/3)`
-/

namespace A032765.P11553376976731789538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n + 1) ^ 2 : ℝ) - Real.cosh (2 : ℝ)) / 3⌉

end

end A032765.P11553376976731789538

namespace A032765

/-- `ceil(((n+1)²-cosh(2))/3)` -/
def P11553376976731789538.Spec : Prop :=
  ∀ n, P11553376976731789538.a n = A032765 n

end A032765

/-! ## A032765.P16515675973924613957

`ceil((n+1)²/3-sinh(1))`
-/

namespace A032765.P16515675973924613957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n + 1) ^ 2 : ℚ) / 3 : ℝ) - Real.sinh (1 : ℝ)⌉

end

end A032765.P16515675973924613957

namespace A032765

/-- `ceil((n+1)²/3-sinh(1))` -/
def P16515675973924613957.Spec : Prop :=
  ∀ n, P16515675973924613957.a n = A032765 n

end A032765

/-! ## A032765.P4041636342431181361

`round((n+1)²/3-tanh(1))`
-/

namespace A032765.P4041636342431181361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n + 1) ^ 2 : ℚ) / 3 : ℝ) - Real.tanh (1 : ℝ))

end

end A032765.P4041636342431181361

namespace A032765

/-- `round((n+1)²/3-tanh(1))` -/
def P4041636342431181361.Spec : Prop :=
  ∀ n, P4041636342431181361.a n = A032765 n

end A032765

/-! ## A032765.P6819393533180453140

`round((n+1)²/3-cot(1))`
-/

namespace A032765.P6819393533180453140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n + 1) ^ 2 : ℚ) / 3 : ℝ) - Real.cot (1 : ℝ))

end

end A032765.P6819393533180453140

namespace A032765

/-- `round((n+1)²/3-cot(1))` -/
def P6819393533180453140.Spec : Prop :=
  ∀ n, P6819393533180453140.a n = A032765 n

end A032765

/-! ## A032765.P784024647564075687

`round((n+1)²/3-acot(1))`
-/

namespace A032765.P784024647564075687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n + 1) ^ 2 : ℚ) / 3 : ℝ) - SequenceMachineLib.acot (1 : ℝ))

end

end A032765.P784024647564075687

namespace A032765

/-- `round((n+1)²/3-acot(1))` -/
def P784024647564075687.Spec : Prop :=
  ∀ n, P784024647564075687.a n = A032765 n

end A032765

/-! ## A032765.P11023273285431691094

`floor(lcm(n, n-1)/3)+n`
-/

namespace A032765.P11023273285431691094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.lcm (n : ℤ) ((n : ℤ) - 1) : ℚ) / 3⌋ + (n : ℤ)

end

end A032765.P11023273285431691094

namespace A032765

/-- `floor(lcm(n, n-1)/3)+n` -/
def P11023273285431691094.Spec : Prop :=
  ∀ n, P11023273285431691094.a n = A032765 n

end A032765

/-!
# A032766: Numbers that are congruent to 0 or 1 (mod 3).

The programs for A032766, the canonical program `A032766.P1975864606945388751` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032766 has offset 0).

The definition of A032766 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A032766.anchor (n : ℕ) : A032766 n = (Nat.nth (fun k => k % 3 ∈ ({0, 1} : Finset ℕ)) (n) : ℤ)` in `Proof.A032.A032766`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A032766.P1975864606945388751

`floor(3*n/2)`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032766

/-- `floor(3*n/2)` -/
def P1975864606945388751.Spec : Prop :=
  ∀ n, P1975864606945388751.a n = A032766 n

theorem P1975864606945388751.correct : P1975864606945388751.Spec := by
  intro n
  simp only [A032766]

end A032766

/-! ## A032766.P15797558065599092450

`a(n-2)+3` with `a(0)=0, a(1)=1`
-/

namespace A032766.P15797558065599092450
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + 3

end

end A032766.P15797558065599092450

namespace A032766

/-- `a(n-2)+3` -/
def P15797558065599092450.Spec : Prop :=
  ∀ n, (P15797558065599092450.a n : ℤ) = A032766 n

end A032766

/-! ## A032766.P3867596541036812927

`ogf((x+2x^2)/(1-x-x^2+x^3))`
-/

namespace A032766.P3867596541036812927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2] [1, -1, -1, 1] n

end

end A032766.P3867596541036812927

namespace A032766

/-- `ogf((x+2x^2)/(1-x-x^2+x^3))` -/
def P3867596541036812927.Spec : Prop :=
  ∀ n, P3867596541036812927.a n = A032766 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P3867596541036812927.correct : P3867596541036812927.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032766, Nat.add_sub_cancel, A032766.P3867596541036812927.a, A032766.P1975864606945388751.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A032766

/-! ## A032766.P11387139788581484966

`3*n-a(n-1)-2` with `a(0)=0`
-/

namespace A032766.P11387139788581484966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (3 * n : ℤ) - a (n - 1) - 2

end

end A032766.P11387139788581484966

namespace A032766

/-- `3*n-a(n-1)-2` -/
def P11387139788581484966.Spec : Prop :=
  ∀ n, P11387139788581484966.a n = A032766 n

end A032766

/-! ## A032766.P8232774047772047450

`∑[gcd(2, n)]-2`
-/

namespace A032766.P8232774047772047450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A032766.P8232774047772047450

namespace A032766

/-- `∑[gcd(2, n)]-2` -/
def P8232774047772047450.Spec : Prop :=
  ∀ n, P8232774047772047450.a n = A032766 n

end A032766

/-! ## A032766.P11306395090391635597

`comp[2+lcm(3, n)]`
-/

namespace A032766.P11306395090391635597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + Nat.lcm 3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A032766.P11306395090391635597

namespace A032766

/-- `comp[2+lcm(3, n)]` -/
def P11306395090391635597.Spec : Prop :=
  ∀ n, (P11306395090391635597.a n : ℤ) = A032766 n

end A032766

/-! ## A032766.P16993026667734765874

`comp[∑[3-T(n,k-1)]]` with `a(0)=2`
-/

namespace A032766.P16993026667734765874
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  3 - SequenceMachineLib.triLeft f2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A032766.P16993026667734765874

namespace A032766

/-- `comp[∑[3-T(n,k-1)]]` -/
def P16993026667734765874.Spec : Prop :=
  ∀ n, (P16993026667734765874.a n : ℤ) = A032766 n

end A032766

/-! ## A032766.P10904045766047648893

`record[n/(n%3)!]`
-/

namespace A032766.P10904045766047648893
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.factorial (n % 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032766.P10904045766047648893

namespace A032766

/-- `record[n/(n%3)!]` -/
def P10904045766047648893.Spec : Prop :=
  ∀ n, P10904045766047648893.a n = (A032766 n : ℚ)

end A032766

/-! ## A032766.P7545554397444254161

`record[n-dr(n^6)]`
-/

namespace A032766.P7545554397444254161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.digitalRoot (n ^ 6 : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032766.P7545554397444254161

namespace A032766

/-- `record[n-dr(n^6)]` -/
def P7545554397444254161.Spec : Prop :=
  ∀ n, P7545554397444254161.a n = A032766 n

end A032766

/-! ## A032766.P14130345634323808688

`∑[∑{d}[n, round(1/#)]]`
-/

namespace A032766.P14130345634323808688
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), SequenceMachineLib.roundAway (1 / (d : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032766.P14130345634323808688

namespace A032766

/-- `∑[∑{d}[n, round(1/#)]]` -/
def P14130345634323808688.Spec : Prop :=
  ∀ n, P14130345634323808688.a n = A032766 n

end A032766

/-! ## A032766.P12552423208251858397

`and(3*n, -2)/2`
-/

namespace A032766.P12552423208251858397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (3 * n : ℤ) (-2) : ℚ) / 2

end

end A032766.P12552423208251858397

namespace A032766

/-- `and(3*n, -2)/2` -/
def P12552423208251858397.Spec : Prop :=
  ∀ n, P12552423208251858397.a n = (A032766 n : ℚ)

end A032766

/-! ## A032766.P16718073386931925856

`∑[(n-1)%2+1]`
-/

namespace A032766.P16718073386931925856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032766.P16718073386931925856

namespace A032766

/-- `∑[(n-1)%2+1]` -/
def P16718073386931925856.Spec : Prop :=
  ∀ n, P16718073386931925856.a n = A032766 n

end A032766

/-! ## A032766.P15479334409036112218

`∑[1-(1-n)%2]`
-/

namespace A032766.P15479334409036112218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (1 - (n : ℤ)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032766.P15479334409036112218

namespace A032766

/-- `∑[1-(1-n)%2]` -/
def P15479334409036112218.Spec : Prop :=
  ∀ n, P15479334409036112218.a n = A032766 n

end A032766

/-! ## A032766.P1595576600999521093

`∑[2-and(1, n)]-2`
-/

namespace A032766.P1595576600999521093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A032766.P1595576600999521093

namespace A032766

/-- `∑[2-and(1, n)]-2` -/
def P1595576600999521093.Spec : Prop :=
  ∀ n, P1595576600999521093.a n = A032766 n

end A032766

/-! ## A032766.P17963928595073386395

`comp[3*xor(1, n)-1]`
-/

namespace A032766.P17963928595073386395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * Nat.xor 1 n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A032766.P17963928595073386395

namespace A032766

/-- `comp[3*xor(1, n)-1]` -/
def P17963928595073386395.Spec : Prop :=
  ∀ n, (P17963928595073386395.a n : ℤ) = A032766 n

end A032766

/-! ## A032766.P13068477959812610996

`∑[C(2, a(n-1))]` with `a(0)=0`
-/

namespace A032766.P13068477959812610996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.choose 2 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032766.P13068477959812610996

namespace A032766

/-- `∑[C(2, a(n-1))]` -/
def P13068477959812610996.Spec : Prop :=
  ∀ n, (P13068477959812610996.a n : ℤ) = A032766 n

end A032766

/-! ## A032766.P18209951790505562010

`and(n, -2)/2+n`
-/

namespace A032766.P18209951790505562010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-2) : ℚ) / 2 + (n : ℚ)

end

end A032766.P18209951790505562010

namespace A032766

/-- `and(n, -2)/2+n` -/
def P18209951790505562010.Spec : Prop :=
  ∀ n, P18209951790505562010.a n = (A032766 n : ℚ)

end A032766

/-! ## A032766.P10992228715763241914

`floor(or(1, n)/2)+n`
-/

namespace A032766.P10992228715763241914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 1 n : ℚ) / 2⌋ + (n : ℤ)

end

end A032766.P10992228715763241914

namespace A032766

/-- `floor(or(1, n)/2)+n` -/
def P10992228715763241914.Spec : Prop :=
  ∀ n, P10992228715763241914.a n = A032766 n

end A032766

/-! ## A032766.P17315460539957684870

`floor(xor(1, n)/2)+n`
-/

namespace A032766.P17315460539957684870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 n : ℚ) / 2⌋ + (n : ℤ)

end

end A032766.P17315460539957684870

namespace A032766

/-- `floor(xor(1, n)/2)+n` -/
def P17315460539957684870.Spec : Prop :=
  ∀ n, P17315460539957684870.a n = A032766 n

end A032766

/-! ## A032766.P11682798220902689834

`record[n-(2*n)%3]`
-/

namespace A032766.P11682798220902689834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((2 * n % 3 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032766.P11682798220902689834

namespace A032766

/-- `record[n-(2*n)%3]` -/
def P11682798220902689834.Spec : Prop :=
  ∀ n, P11682798220902689834.a n = A032766 n

end A032766

/-!
# A032767: a(n) = floor ( n(n+1)(n+2)(n+3) / (n+(n+1)+(n+2)+(n+3)) ).

The programs for A032767, the canonical program `A032767.P7214956284991244774` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032767 has offset 0).

The definition of A032767 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(n+1)*(n+2)*(n+3)/(n+n+1+n+2+n+3))` (program `A032767.P7214956284991244774`, by `A032767.P7214956284991244774.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A032767.P7214956284991244774

`floor(n*(n+1)*(n+2)*(n+3)/(n+n+1+n+2+n+3))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032767

/-- `floor(n*(n+1)*(n+2)*(n+3)/(n+n+1+n+2+n+3))` -/
def P7214956284991244774.Spec : Prop :=
  ∀ n, P7214956284991244774.a n = A032767 n

theorem P7214956284991244774.correct : P7214956284991244774.Spec := by
  intro n
  simp only [A032767]

end A032767

/-! ## A032767.P6110112438867046855

`floor(12*C(n+3, 4)/(2*(n+1)+1))`
-/

namespace A032767.P6110112438867046855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(12 * Nat.choose (n + 3) 4 : ℚ) / (2 * (n + 1) + 1 : ℚ)⌋

end

end A032767.P6110112438867046855

namespace A032767

/-- `floor(12*C(n+3, 4)/(2*(n+1)+1))` -/
def P6110112438867046855.Spec : Prop :=
  ∀ n, P6110112438867046855.a n = A032767 n

end A032767

/-! ## A032767.P10327964536485211695

`record[floor(A046092(n)/A088558(n+1))]`
-/

namespace A032767.P10327964536485211695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A046092 n : ℚ) / (A088558 (n + 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032767.P10327964536485211695

namespace A032767

/-- `record[floor(A046092(n)/A088558(n+1))]` -/
def P10327964536485211695.Spec : Prop :=
  ∀ n, P10327964536485211695.a n = A032767 n

end A032767

/-! ## A032767.P4164380082379180031

`∑[∑[∑[2*A093879((n+1)²²)]]]`
-/

namespace A032767.P4164380082379180031
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A093879 (((n + 1) ^ 2) ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032767.P4164380082379180031

namespace A032767

/-- `∑[∑[∑[2*A093879((n+1)²²)]]]` -/
def P4164380082379180031.Spec : Prop :=
  ∀ n, P4164380082379180031.a n = A032767 n

end A032767

/-! ## A032767.P7416284980203191729

`Δ[A118729(A044913(n+1)²)]`
-/

namespace A032767.P7416284980203191729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118729 (A044913 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A032767.P7416284980203191729

namespace A032767

/-- `Δ[A118729(A044913(n+1)²)]` -/
def P7416284980203191729.Spec : Prop :=
  ∀ n, P7416284980203191729.a n = A032767 n

end A032767

/-!
# A032768: a(n) = floor( n(n+1)(n+2)(n+3)(n+4) / (n+(n+1)+(n+2)+(n+3)+(n+4)) ).

The programs for A032768, the canonical program `A032768.P6556667677028231450` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032768 has offset 0).

The definition of A032768 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032768.P6556667677028231450

`floor(n*(n+1)*(n+3)*(n+4)/5)`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032768

/-- `floor(n*(n+1)*(n+3)*(n+4)/5)` -/
def P6556667677028231450.Spec : Prop :=
  ∀ n, P6556667677028231450.a n = A032768 n

theorem P6556667677028231450.correct : P6556667677028231450.Spec := by
  intro n
  simp only [A032768]

end A032768

/-! ## A032768.P8389427017039408085

`ogf((8x+4x^2+4x^3+8x^4)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))`
-/

namespace A032768.P8389427017039408085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 4, 4, 8] [1, -4, 6, -4, 1, -1, 4, -6, 4, -1] n

end

end A032768.P8389427017039408085

namespace A032768

/-- `ogf((8x+4x^2+4x^3+8x^4)/(1-4x+6x^2-4x^3+x^4-x^5+4x^6-6x^7+4x^8-x^9))` -/
def P8389427017039408085.Spec : Prop :=
  ∀ n, P8389427017039408085.a n = A032768 n

end A032768

/-! ## A032768.P12525621347913215133

`∑[4*(∑[A184535(n+1)]-1)]`
-/

namespace A032768.P12525621347913215133
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184535 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f2 j - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032768.P12525621347913215133

namespace A032768

/-- `∑[4*(∑[A184535(n+1)]-1)]` -/
def P12525621347913215133.Spec : Prop :=
  ∀ n, P12525621347913215133.a n = A032768 n

end A032768

/-! ## A032768.P13175167367664885342

`∑[∑[∑[4*A239492(n+1)]]]`
-/

namespace A032768.P13175167367664885342
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A239492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032768.P13175167367664885342

namespace A032768

/-- `∑[∑[∑[4*A239492(n+1)]]]` -/
def P13175167367664885342.Spec : Prop :=
  ∀ n, P13175167367664885342.a n = A032768 n

end A032768

/-! ## A032768.P7525353870733167451

`A011915(n+1)+2*(n+1)*(n²+n)`
-/

namespace A032768.P7525353870733167451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011915 (n + 1) + (2 * ((n + 1) * (n ^ 2 + n)) : ℤ)

end

end A032768.P7525353870733167451

namespace A032768

/-- `A011915(n+1)+2*(n+1)*(n²+n)` -/
def P7525353870733167451.Spec : Prop :=
  ∀ n, P7525353870733167451.a n = A032768 n

end A032768

/-! ## A032768.P17715131178383106355

`∑[4*A029143(A016921(n))]`
-/

namespace A032768.P17715131178383106355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A029143 (A016921 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032768.P17715131178383106355

namespace A032768

/-- `∑[4*A029143(A016921(n))]` -/
def P17715131178383106355.Spec : Prop :=
  ∀ n, P17715131178383106355.a n = A032768 n

end A032768

/-! ## A032768.P4524194038028086816

`2*A130520((n+2)²-1)`
-/

namespace A032768.P4524194038028086816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A130520 ((n + 2) ^ 2 - 1)

end

end A032768.P4524194038028086816

namespace A032768

/-- `2*A130520((n+2)²-1)` -/
def P4524194038028086816.Spec : Prop :=
  ∀ n, P4524194038028086816.a n = A032768 n

end A032768

/-! ## A032768.P6354211053804508643

`A036404((n+2)²)-(n+2)²`
-/

namespace A032768.P6354211053804508643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036404 ((n + 2) ^ 2) - ((n + 2) ^ 2 : ℤ)

end

end A032768.P6354211053804508643

namespace A032768

/-- `A036404((n+2)²)-(n+2)²` -/
def P6354211053804508643.Spec : Prop :=
  ∀ n, P6354211053804508643.a n = A032768 n

end A032768

/-! ## A032768.P11874565403020042327

`A085577((n+2)²)-(n+2)²`
-/

namespace A032768.P11874565403020042327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085577 ((n + 2) ^ 2) - ((n + 2) ^ 2 : ℤ)

end

end A032768.P11874565403020042327

namespace A032768

/-- `A085577((n+2)²)-(n+2)²` -/
def P11874565403020042327.Spec : Prop :=
  ∀ n, P11874565403020042327.a n = A032768 n

end A032768

/-! ## A032768.P11122026045857027229

`A008807(A161532(n))`
-/

namespace A032768.P11122026045857027229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008807 (A161532 n).toNat

end

end A032768.P11122026045857027229

namespace A032768

/-- `A008807(A161532(n))` -/
def P11122026045857027229.Spec : Prop :=
  ∀ n, P11122026045857027229.a n = A032768 n

end A032768

/-!
# A032769: Numbers that are congruent to {0, 1, 2, 4} mod 5.

The programs for A032769, the canonical program `A032769.P17564608565559347843` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032769 has offset 1).

The definition of A032769 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A032769.anchor (n : ℕ) (hn : 1 ≤ n) : A032769 n = (Nat.nth (fun k => k % 5 ∈ ({0, 1, 2, 4} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A032.A032769`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A032769.P18101495560309782651

`floor((5*(n+1)-4)/4)`
-/

namespace A032769.P18101495560309782651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((5 * (n + 1) : ℤ) - 4 : ℚ) / 4⌋

end

end A032769.P18101495560309782651

namespace A032769

/-- `floor((5*(n+1)-4)/4)` -/
def P18101495560309782651.Spec : Prop :=
  ∀ n, P18101495560309782651.a n = A032769 (n + 1)

end A032769

/-! ## A032769.P1148610988532827572

`ogf((x+x^2+2x^3+x^4)/(1-x-x^4+x^5))`
-/

namespace A032769.P1148610988532827572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 2, 1] [1, -1, 0, 0, -1, 1] n

end

end A032769.P1148610988532827572

namespace A032769

/-- `ogf((x+x^2+2x^3+x^4)/(1-x-x^4+x^5))` -/
def P1148610988532827572.Spec : Prop :=
  ∀ n, P1148610988532827572.a n = A032769 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1148610988532827572.correct : P1148610988532827572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032769, Nat.add_sub_cancel, A032769.P1148610988532827572.a, A032769.P17564608565559347843.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032769

/-! ## A032769.P17564608565559347843

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4, a(4)=5`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032769

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P17564608565559347843.Spec : Prop :=
  ∀ n, P17564608565559347843.a n = A032769 (n + 1)

theorem P17564608565559347843.correct : P17564608565559347843.Spec := by
  intro n
  simp only [A032769, Nat.add_sub_cancel]

end A032769

/-! ## A032769.P9989639660221723552

`comp[3+lcm(5, n)]`
-/

namespace A032769.P9989639660221723552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + Nat.lcm 5 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A032769.P9989639660221723552

namespace A032769

/-- `comp[3+lcm(5, n)]` -/
def P9989639660221723552.Spec : Prop :=
  ∀ n, (P9989639660221723552.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P16102220300189843521

`comp[∑[5-T(n-1,k+1)]]` with `a(0)=3`
-/

namespace A032769.P16102220300189843521
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  5 - SequenceMachineLib.triUpRight f2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A032769.P16102220300189843521

namespace A032769

/-- `comp[∑[5-T(n-1,k+1)]]` -/
def P16102220300189843521.Spec : Prop :=
  ∀ n, (P16102220300189843521.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P14502626167427108191

`∑[char[or(3, n)]]+n`
-/

namespace A032769.P14502626167427108191
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A032769.P14502626167427108191

namespace A032769

/-- `∑[char[or(3, n)]]+n` -/
def P14502626167427108191.Spec : Prop :=
  ∀ n, (P14502626167427108191.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P16972904036688337863

`comp[a(n-1)+5]` with `a(0)=3`
-/

namespace A032769.P16972904036688337863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A032769.P16972904036688337863

namespace A032769

/-- `comp[a(n-1)+5]` -/
def P16972904036688337863.Spec : Prop :=
  ∀ n, (P16972904036688337863.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P7182427621912915436

`fp[or(3, 4*n)/5]`
-/

namespace A032769.P7182427621912915436
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 (4 * n) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A032769.P7182427621912915436

namespace A032769

/-- `fp[or(3, 4*n)/5]` -/
def P7182427621912915436.Spec : Prop :=
  ∀ n, (P7182427621912915436.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P6737692931820856466

`fp[xor(3, 4*n)/5]`
-/

namespace A032769.P6737692931820856466
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 (4 * n) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A032769.P6737692931820856466

namespace A032769

/-- `fp[xor(3, 4*n)/5]` -/
def P6737692931820856466.Spec : Prop :=
  ∀ n, (P6737692931820856466.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P4832734438399083830

`fp[or(3, n)/5]/4`
-/

namespace A032769.P4832734438399083830
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 : ℚ) / 4

end

end A032769.P4832734438399083830

namespace A032769

/-- `fp[or(3, n)/5]/4` -/
def P4832734438399083830.Spec : Prop :=
  ∀ n, P4832734438399083830.a n = (A032769 (n + 1) : ℚ)

end A032769

/-! ## A032769.P4910584620096489597

`fp[xor(3, n)/5]/4`
-/

namespace A032769.P4910584620096489597
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 : ℚ) / 4

end

end A032769.P4910584620096489597

namespace A032769

/-- `fp[xor(3, n)/5]/4` -/
def P4910584620096489597.Spec : Prop :=
  ∀ n, P4910584620096489597.a n = (A032769 (n + 1) : ℚ)

end A032769

/-! ## A032769.P17261792867943003227

`record[n/gcd(5, n+2)]`
-/

namespace A032769.P17261792867943003227
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.gcd 5 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032769.P17261792867943003227

namespace A032769

/-- `record[n/gcd(5, n+2)]` -/
def P17261792867943003227.Spec : Prop :=
  ∀ n, P17261792867943003227.a n = (A032769 (n + 1) : ℚ)

end A032769

/-! ## A032769.P9040807656030709887

`comp[n-(n+2)%5]`
-/

namespace A032769.P9040807656030709887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (((n + 2) % 5 : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A032769.P9040807656030709887

namespace A032769

/-- `comp[n-(n+2)%5]` -/
def P9040807656030709887.Spec : Prop :=
  ∀ n, (P9040807656030709887.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P7386331030953647481

`record[n-val(n+2, 5)]`
-/

namespace A032769.P7386331030953647481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.valuation (n + 2) 5 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032769.P7386331030953647481

namespace A032769

/-- `record[n-val(n+2, 5)]` -/
def P7386331030953647481.Spec : Prop :=
  ∀ n, P7386331030953647481.a n = A032769 (n + 1)

end A032769

/-! ## A032769.P1183442953388545894

`∑[C(n, 3)%2]+n`
-/

namespace A032769.P1183442953388545894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3 % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A032769.P1183442953388545894

namespace A032769

/-- `∑[C(n, 3)%2]+n` -/
def P1183442953388545894.Spec : Prop :=
  ∀ n, (P1183442953388545894.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P659201585332744919

`∑[and(1, C(n, 3))]+n`
-/

namespace A032769.P659201585332744919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Nat.choose n 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A032769.P659201585332744919

namespace A032769

/-- `∑[and(1, C(n, 3))]+n` -/
def P659201585332744919.Spec : Prop :=
  ∀ n, (P659201585332744919.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P13092276426338692112

`record[gcd(n, val(n+2, 5))]`
-/

namespace A032769.P13092276426338692112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (SequenceMachineLib.valuation (n + 2) 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032769.P13092276426338692112

namespace A032769

/-- `record[gcd(n, val(n+2, 5))]` -/
def P13092276426338692112.Spec : Prop :=
  ∀ n, (P13092276426338692112.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P14171147881282489086

`fp[(3-n)/5+n]`
-/

namespace A032769.P14171147881282489086
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 - (n : ℤ) : ℚ) / 5 + (n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A032769.P14171147881282489086

namespace A032769

/-- `fp[(3-n)/5+n]` -/
def P14171147881282489086.Spec : Prop :=
  ∀ n, (P14171147881282489086.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P9086046767183694348

`∑[C(n, or(3, n))]+n`
-/

namespace A032769.P9086046767183694348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.lor 3 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A032769.P9086046767183694348

namespace A032769

/-- `∑[C(n, or(3, n))]+n` -/
def P9086046767183694348.Spec : Prop :=
  ∀ n, (P9086046767183694348.a n : ℤ) = A032769 (n + 1)

end A032769

/-! ## A032769.P11469237610064744494

`∑[char[record[xor(3, n)]]]+n`
-/

namespace A032769.P11469237610064744494
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A032769.P11469237610064744494

namespace A032769

/-- `∑[char[record[xor(3, n)]]]+n` -/
def P11469237610064744494.Spec : Prop :=
  ∀ n, (P11469237610064744494.a n : ℤ) = A032769 (n + 1)

end A032769

/-!
# A032770: Integer quotients of n(n + 1)(n + 2)(n + 3)(n + 4) / (n+(n+1)+(n+2)+(n+3)+(n+4)).

The programs for A032770, the canonical program `A032770.P4188714620119748451` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032770 has offset 0).

The definition of A032770 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A032770.P4188714620119748451

`A032768(lt[n, lcm(5, 3-n)])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A032770

/-- `A032768(lt[n, lcm(5, 3-n)])` -/
def P4188714620119748451.Spec : Prop :=
  ∀ n, P4188714620119748451.a n = A032770 n

theorem P4188714620119748451.correct : P4188714620119748451.Spec := by
  intro n
  simp only [A032770]

end A032770

/-! ## A032770.P14757786773877582319

`record[gcd(A032768(n), A158874(n))]`
-/

namespace A032770.P14757786773877582319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A032768 n) (A158874 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032770.P14757786773877582319

namespace A032770

/-- `record[gcd(A032768(n), A158874(n))]` -/
def P14757786773877582319.Spec : Prop :=
  ∀ n, (P14757786773877582319.a n : ℤ) = A032770 n

end A032770

/-! ## A032770.P11686329832354286602

`filter[A032768(n), A127245(#)]`
-/

namespace A032770.P11686329832354286602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A127245 (f1 j).toNat = 1) n)

end

end A032770.P11686329832354286602

namespace A032770

/-- `filter[A032768(n), A127245(#)]` -/
def P11686329832354286602.Spec : Prop :=
  ∀ n, P11686329832354286602.a n = A032770 n

end A032770

/-!
# A032775: Numbers that are congruent to {0, 1, 2, 3, 5, 6} mod 7.

The programs for A032775, the canonical program `A032775.P12893841435385809527` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032775 has offset 1).

The definition of A032775 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A032775.anchor (n : ℕ) (hn : 1 ≤ n) : A032775 n = (Nat.nth (fun k => k % 7 ∈ ({0, 1, 2, 3, 5, 6} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A032.A032775`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A032775.P3156927292272532630

`ogf((x+x^2+x^3+2x^4+x^5+x^6)/(1-x-x^6+x^7))`
-/

namespace A032775.P3156927292272532630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, 0, -1, 1] n

end

end A032775.P3156927292272532630

namespace A032775

/-- `ogf((x+x^2+x^3+2x^4+x^5+x^6)/(1-x-x^6+x^7))` -/
def P3156927292272532630.Spec : Prop :=
  ∀ n, P3156927292272532630.a n = A032775 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3156927292272532630.correct : P3156927292272532630.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032775, Nat.add_sub_cancel, A032775.P3156927292272532630.a, A032775.P12893841435385809527.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032775

/-! ## A032775.P12893841435385809527

`a(n-1)+a(n-6)-a(n-7)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=6, a(6)=7`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032775

/-- `a(n-1)+a(n-6)-a(n-7)` -/
def P12893841435385809527.Spec : Prop :=
  ∀ n, P12893841435385809527.a n = A032775 (n + 1)

theorem P12893841435385809527.correct : P12893841435385809527.Spec := by
  intro n
  simp only [A032775, Nat.add_sub_cancel]

end A032775

/-! ## A032775.P14674340735888937246

`comp[4+7*n]`
-/

namespace A032775.P14674340735888937246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + 7 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A032775.P14674340735888937246

namespace A032775

/-- `comp[4+7*n]` -/
def P14674340735888937246.Spec : Prop :=
  ∀ n, (P14674340735888937246.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P13776506304763006043

`lt[n, lcm(7, 4-n)]`
-/

namespace A032775.P13776506304763006043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 7 (4 - (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032775.P13776506304763006043

namespace A032775

/-- `lt[n, lcm(7, 4-n)]` -/
def P13776506304763006043.Spec : Prop :=
  ∀ n, (P13776506304763006043.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P15569647689648704259

`comp[a(n-1)+7]` with `a(0)=4`
-/

namespace A032775.P15569647689648704259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f1 =>
  f1 (n - 1) + 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A032775.P15569647689648704259

namespace A032775

/-- `comp[a(n-1)+7]` -/
def P15569647689648704259.Spec : Prop :=
  ∀ n, (P15569647689648704259.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P7333724760347111587

`record[n/gcd(7, n+3)]`
-/

namespace A032775.P7333724760347111587
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.gcd 7 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032775.P7333724760347111587

namespace A032775

/-- `record[n/gcd(7, n+3)]` -/
def P7333724760347111587.Spec : Prop :=
  ∀ n, P7333724760347111587.a n = (A032775 (n + 1) : ℚ)

end A032775

/-! ## A032775.P7490027533910594704

`record[n-val(n+3, 7)]`
-/

namespace A032775.P7490027533910594704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.valuation (n + 3) 7 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032775.P7490027533910594704

namespace A032775

/-- `record[n-val(n+3, 7)]` -/
def P7490027533910594704.Spec : Prop :=
  ∀ n, P7490027533910594704.a n = A032775 (n + 1)

end A032775

/-! ## A032775.P15080837508014779576

`record[gcd(n, val(n+3, 7))]`
-/

namespace A032775.P15080837508014779576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (SequenceMachineLib.valuation (n + 3) 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032775.P15080837508014779576

namespace A032775

/-- `record[gcd(n, val(n+3, 7))]` -/
def P15080837508014779576.Spec : Prop :=
  ∀ n, (P15080837508014779576.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P1036133429803045240

`eq[0, n*val(n+3, 7)]`
-/

namespace A032775.P1036133429803045240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * SequenceMachineLib.valuation (n + 3) 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032775.P1036133429803045240

namespace A032775

/-- `eq[0, n*val(n+3, 7)]` -/
def P1036133429803045240.Spec : Prop :=
  ∀ n, (P1036133429803045240.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P1691748908816285967

`lt[n*val(n+3, 7), 1]`
-/

namespace A032775.P1691748908816285967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * SequenceMachineLib.valuation (n + 3) 7

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032775.P1691748908816285967

namespace A032775

/-- `lt[n*val(n+3, 7), 1]` -/
def P1691748908816285967.Spec : Prop :=
  ∀ n, (P1691748908816285967.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P2503172299967726228

`eq[n, val(n+3, 7)+n]`
-/

namespace A032775.P2503172299967726228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 3) 7 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032775.P2503172299967726228

namespace A032775

/-- `eq[n, val(n+3, 7)+n]` -/
def P2503172299967726228.Spec : Prop :=
  ∀ n, (P2503172299967726228.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P13340036169330553855

`fp[round(n+1-n/7)]`
-/

namespace A032775.P13340036169330553855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) - (n : ℚ) / 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A032775.P13340036169330553855

namespace A032775

/-- `fp[round(n+1-n/7)]` -/
def P13340036169330553855.Spec : Prop :=
  ∀ n, (P13340036169330553855.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P9225627676009879331

`∑[C((n+1)%6, 5)]+n`
-/

namespace A032775.P9225627676009879331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 1) % 6) 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A032775.P9225627676009879331

namespace A032775

/-- `∑[C((n+1)%6, 5)]+n` -/
def P9225627676009879331.Spec : Prop :=
  ∀ n, (P9225627676009879331.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P7509546675766629570

`(comp[or(6, n)-2]+n)/2`
-/

namespace A032775.P7509546675766629570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 6 n : ℤ) - 2

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + n : ℚ) / 2

end

end A032775.P7509546675766629570

namespace A032775

/-- `(comp[or(6, n)-2]+n)/2` -/
def P7509546675766629570.Spec : Prop :=
  ∀ n, P7509546675766629570.a n = (A032775 (n + 1) : ℚ)

end A032775

/-! ## A032775.P15266691479775876627

`lt[acot(n-1), (n+3)%7]`
-/

namespace A032775.P15266691479775876627
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot ((n : ℤ) - 1 : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) % 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A032775.P15266691479775876627

namespace A032775

/-- `lt[acot(n-1), (n+3)%7]` -/
def P15266691479775876627.Spec : Prop :=
  ∀ n, (P15266691479775876627.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P14116878345622657494

`lt[C(n+3, 7)%(n+3), 1]`
-/

namespace A032775.P14116878345622657494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 7 % (n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032775.P14116878345622657494

namespace A032775

/-- `lt[C(n+3, 7)%(n+3), 1]` -/
def P14116878345622657494.Spec : Prop :=
  ∀ n, (P14116878345622657494.a n : ℤ) = A032775 (n + 1)

end A032775

/-! ## A032775.P11053299094203934717

`floor(∑[7-a(n-1)]/3)` with `a(0)=1, a(1)=3`
-/

namespace A032775.P11053299094203934717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  7 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌋

end

end A032775.P11053299094203934717

namespace A032775

/-- `floor(∑[7-a(n-1)]/3)` -/
def P11053299094203934717.Spec : Prop :=
  ∀ n, P11053299094203934717.a n = A032775 (n + 1)

end A032775

/-! ## A032775.P7996170045499048995

`floor((a(n-1)+4)/7+n)` with `a(0)=0`
-/

namespace A032775.P7996170045499048995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) + 4 : ℚ) / 7 + (n : ℚ)⌋

end

end A032775.P7996170045499048995

namespace A032775

/-- `floor((a(n-1)+4)/7+n)` -/
def P7996170045499048995.Spec : Prop :=
  ∀ n, P7996170045499048995.a n = A032775 (n + 1)

end A032775

/-! ## A032775.P6299319691303543194

`n-floor((2-a(n-1))/7)` with `a(0)=0`
-/

namespace A032775.P6299319691303543194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - ⌊(2 - a (n - 1) : ℚ) / 7⌋

end

end A032775.P6299319691303543194

namespace A032775

/-- `n-floor((2-a(n-1))/7)` -/
def P6299319691303543194.Spec : Prop :=
  ∀ n, P6299319691303543194.a n = A032775 (n + 1)

end A032775

/-! ## A032775.P12365983412470327074

`eq[n, gcd(n*(n+3), C(2*n, 2))]`
-/

namespace A032775.P12365983412470327074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n * (n + 3)) (Nat.choose (2 * n) 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032775.P12365983412470327074

namespace A032775

/-- `eq[n, gcd(n*(n+3), C(2*n, 2))]` -/
def P12365983412470327074.Spec : Prop :=
  ∀ n, (P12365983412470327074.a n : ℤ) = A032775 (n + 1)

end A032775

/-!
# A032776: Integer quotients n(n+1)(n+2)...(n+6) / (n+(n+1)+(n+2)+...+(n+6)).

The programs for A032776, there is no canonical definition to state claims against.
-/

/-! ## A032776.P1833567020783331260

`A032774(A032775(1+n))`
-/

namespace A032776.P1833567020783331260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032774 (A032775 (1 + n)).toNat

end

end A032776.P1833567020783331260

/-! ## A032776.P15901980567364293705

`filter[A032774(n), A152822(#)]`
-/

namespace A032776.P15901980567364293705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032774 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A032776.P15901980567364293705

/-!
# A032777: Floor( n(n+1)(n+2)...(n+7) / (n+(n+1)+(n+2)+...+(n+7)) ).

The programs for A032777, the canonical program `A032777.P13407459365297068253` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032777 has offset 0).

The definition of A032777 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A032777.P13407459365297068253

`floor(A239035(n)/A017113(n+3))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A032777

/-- `floor(A239035(n)/A017113(n+3))` -/
def P13407459365297068253.Spec : Prop :=
  ∀ n, P13407459365297068253.a n = A032777 n

theorem P13407459365297068253.correct : P13407459365297068253.Spec := by
  intro n
  simp only [A032777]

end A032777

/-!
# A032778: Numbers k such that k*(k+1)*(k+2)*...*(k+7) / (k+(k+1)+(k+2)+...+(k+7)) is an integer.

The programs for A032778, there is no canonical definition to state claims against.
-/

/-! ## A032778.P6506171690040024949

`eq[0, A028896(n)²%(2*(n+1)+5)]`
-/

namespace A032778.P6506171690040024949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028896 n ^ 2) (2 * (n + 1) + 5 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032778.P6506171690040024949

/-! ## A032778.P7571739276222294864

`A123108(A135553(n+4))-3`
-/

namespace A032778.P7571739276222294864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A135553 (n + 4)).toNat - 3

end

end A032778.P7571739276222294864

/-! ## A032778.P5204644412000321530

`lt[A126770(n+3), Δ[A126789(2*n+5)]]`
-/

namespace A032778.P5204644412000321530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126770 (n + 3)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126789 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032778.P5204644412000321530

/-! ## A032778.P15002304355805107612

`lt[3+C(n, 2), Δ[A319987(2*n+5)]]`
-/

namespace A032778.P15002304355805107612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + Nat.choose n 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319987 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A032778.P15002304355805107612

/-! ## A032778.P5868096254212225359

`lt[A000041(n), Δ[A126789(2*n+5)]]`
-/

namespace A032778.P5868096254212225359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126789 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032778.P5868096254212225359

/-!
# A032779: Integer quotients n(n+1)(n+2)...(n+7) / (n+(n+1)+(n+2)+...+(n+7)).

The programs for A032779, there is no canonical definition to state claims against.
-/

/-! ## A032779.P16918805415466108159

`A032777(A032778(n+1))`
-/

namespace A032779.P16918805415466108159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032777 (A032778 (n + 1)).toNat

end

end A032779.P16918805415466108159

/-! ## A032779.P6022974414892913611

`record[gcd(A032777(n), A239035(n))]`
-/

namespace A032779.P6022974414892913611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A032777 n) (A239035 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032779.P6022974414892913611

/-!
# A032780: a(n) = n(n+1)(n+2)...(n+8) / (n+(n+1)+(n+2)+...+(n+8)).

The programs for A032780, the canonical program `A032780.P17499519224611612847` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032780 has offset 0).

The definition of A032780 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032780.P17499519224611612847

`64*C(n+3, 4)*C(n+8, 4)`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032780

/-- `64*C(n+3, 4)*C(n+8, 4)` -/
def P17499519224611612847.Spec : Prop :=
  ∀ n, (P17499519224611612847.a n : ℤ) = A032780 n

theorem P17499519224611612847.correct : P17499519224611612847.Spec := by
  intro n
  simp only [A032780]

end A032780

/-! ## A032780.P10188217499584626840

`∑[A239035(n)]/A020705(n)`
-/

namespace A032780.P10188217499584626840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239035 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A020705 n : ℚ)

end

end A032780.P10188217499584626840

namespace A032780

/-- `∑[A239035(n)]/A020705(n)` -/
def P10188217499584626840.Spec : Prop :=
  ∀ n, P10188217499584626840.a n = (A032780 n : ℚ)

end A032780

/-! ## A032780.P15341751101842558333

`4*A028557(n)*A104677(n)`
-/

namespace A032780.P15341751101842558333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A028557 n * A104677 n)

end

end A032780.P15341751101842558333

namespace A032780

/-- `4*A028557(n)*A104677(n)` -/
def P15341751101842558333.Spec : Prop :=
  ∀ n, P15341751101842558333.a n = A032780 n

/-- Found by the tactic `unfold_references`. -/
theorem P15341751101842558333.correct : P15341751101842558333.Spec := by
  intro n
  simp only [A032780, Nat.add_sub_cancel, A032780.P15341751101842558333.a, A032780.P17499519224611612847.a, A028557, A028557.P14629390258788046737.a, A104677, A104677.P121708351852665836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A032780

/-! ## A032780.P8313730044402913330

`∑[A239035(n)]/A009005(n+1)`
-/

namespace A032780.P8313730044402913330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239035 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A009005 (n + 1) : ℚ)

end

end A032780.P8313730044402913330

namespace A032780

/-- `∑[A239035(n)]/A009005(n+1)` -/
def P8313730044402913330.Spec : Prop :=
  ∀ n, P8313730044402913330.a n = (A032780 n : ℚ)

end A032780

/-! ## A032780.P2142370360037731299

`A162668(n+5)*A162668(n)`
-/

namespace A032780.P2142370360037731299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162668 (n + 5) * A162668 n

end

end A032780.P2142370360037731299

namespace A032780

/-- `A162668(n+5)*A162668(n)` -/
def P2142370360037731299.Spec : Prop :=
  ∀ n, P2142370360037731299.a n = A032780 n

/-- Found by the tactic `unfold_references`. -/
theorem P2142370360037731299.correct : P2142370360037731299.Spec := by
  intro n
  simp only [A032780, Nat.add_sub_cancel, A032780.P2142370360037731299.a, A032780.P17499519224611612847.a, A162668, A162668.P8323676352970519687.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A032780

/-! ## A032780.P7907528964503116210

`n*A102860(n+3)*A000332(n+8)`
-/

namespace A032780.P7907528964503116210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A102860 (n + 3) * A000332 (n + 8)

end

end A032780.P7907528964503116210

namespace A032780

/-- `n*A102860(n+3)*A000332(n+8)` -/
def P7907528964503116210.Spec : Prop :=
  ∀ n, P7907528964503116210.a n = A032780 n

end A032780

/-!
# A032782: Numbers k such that k(k+1)(k+2)...(k+9) / (k+(k+1)+(k+2)+...+(k+9)) is an integer.

The programs for A032782, there is no canonical definition to state claims against.
-/

/-! ## A032782.P6184047074152078637

`A210607(n+1)+A114114(A017981(n+4))`
-/

namespace A032782.P6184047074152078637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210607 (n + 1) + A114114 (A017981 (n + 4)).toNat

end

end A032782.P6184047074152078637

/-!
# A032783: Integer quotients n(n+1)(n+2)...(n+9) / (n+(n+1)+(n+2)+...+(n+9)).

The programs for A032783, there is no canonical definition to state claims against.
-/

/-! ## A032783.P12196906199911874293

`A032781(A032782(n+1))`
-/

namespace A032783.P12196906199911874293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032781 (A032782 (n + 1)).toNat

end

end A032783.P12196906199911874293

/-!
# A032784: Numbers k such that k(k+1)(k+2)...(k+11) / (k+(k+1)+(k+2)+...+(k+11)) is an integer.

The programs for A032784, there is no canonical definition to state claims against.
-/

/-! ## A032784.P5795075220341578831

`lt[A006530(A073731(2*n+1)), 8]`
-/

namespace A032784.P5795075220341578831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A073731 (2 * n + 1 + 10)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032784.P5795075220341578831

/-!
# A032785: Numbers k such that k*(k+1)*(k+2) ... (k+13) / (k+(k+1)+(k+2)+ ... +(k+13)) is an integer.

The programs for A032785, there is no canonical definition to state claims against.
-/

/-! ## A032785.P11757392071276211670

`record[A103589(n+3)+A070039(n+1)]`
-/

namespace A032785.P11757392071276211670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103589 (n + 3) + A070039 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032785.P11757392071276211670

/-! ## A032785.P13232941971630929412

`eq[A030308(A318849(n+1)), A124010(2*n+5)]`
-/

namespace A032785.P13232941971630929412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (A318849 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (2 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032785.P13232941971630929412

/-! ## A032785.P11180624991915157612

`eq[A282750(A000005(n+1)), A342753(3*n+4)]`
-/

namespace A032785.P11180624991915157612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282750 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342753 (3 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032785.P11180624991915157612

/-!
# A032786: Numbers k such that k(k+1)(k+2)...(k+15) / (k+(k+1)+(k+2)+...+(k+15)) is an integer.

The programs for A032786, there is no canonical definition to state claims against.
-/

/-! ## A032786.P6689694003264434209

`lt[A299703(A061395(2*n+15)), 7]`
-/

namespace A032786.P6689694003264434209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299703 (A061395 (2 * n + 15)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032786.P6689694003264434209

/-! ## A032786.P1545042326306161408

`lt[A178927(A036288(2*n+15)), A178950(n+10)]`
-/

namespace A032786.P1545042326306161408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178927 (A036288 (2 * n + 15)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178950 (n + 10)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032786.P1545042326306161408

/-! ## A032786.P11747523601802608077

`lt[A094523(n+1), A155988(A094522(2*n+15))]`
-/

namespace A032786.P11747523601802608077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155988 (A094522 (2 * n + 15)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032786.P11747523601802608077

/-!
# A032787: Numbers k such that k(k+1)(k+2)...(k+17) / (k+(k+1)+(k+2)+ ... +(k+17)) is an integer.

The programs for A032787, there is no canonical definition to state claims against.
-/

/-! ## A032787.P5696464005905832539

`lt[A006530(A124867(n+5)+n), 19]`
-/

namespace A032787.P5696464005905832539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A124867 (n + 5) + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032787.P5696464005905832539

/-! ## A032787.P6747239316320815822

`lt[A061395(A224535(n+1)), 8]`
-/

namespace A032787.P6747239316320815822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A224535 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032787.P6747239316320815822

/-! ## A032787.P15445500931460324101

`lt[A261585(n), A052126(A224535(n+1))]`
-/

namespace A032787.P15445500931460324101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A224535 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032787.P15445500931460324101

/-! ## A032787.P8782958039482435581

`eq[A124778(n), A286852(A061395(n+1))]`
-/

namespace A032787.P8782958039482435581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286852 (A061395 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032787.P8782958039482435581

/-! ## A032787.P2332789901534108063

`eq[A124778(n), A219964(A224535(n+1))]`
-/

namespace A032787.P2332789901534108063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219964 (A224535 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032787.P2332789901534108063

/-!
# A032788: Numbers k such that k(k+1)(k+2)...(k+19) / (k+(k+1)+(k+2)+...+(k+19)) is an integer.

The programs for A032788, there is no canonical definition to state claims against.
-/

/-! ## A032788.P13563071657852091764

`lt[A006530(A224535(n+2)), 21]`
-/

namespace A032788.P13563071657852091764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A224535 (n + 2)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  21

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A032788.P13563071657852091764

/-! ## A032788.P9118585002209296473

`lt[A375127(A003415(n)), A075462(2*n+3)]`
-/

namespace A032788.P9118585002209296473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375127 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075462 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032788.P9118585002209296473

/-! ## A032788.P9900871268950167434

`lt[A363723(A106444(n)), A075462(2*n+3)]`
-/

namespace A032788.P9900871268950167434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363723 (A106444 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075462 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032788.P9900871268950167434

/-! ## A032788.P14462002246380825079

`lt[A279048(2*n+1), A000096(A075463(n+1))]`
-/

namespace A032788.P14462002246380825079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279048 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (A075463 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032788.P14462002246380825079

/-! ## A032788.P191486074167443146

`lt[A336840(A336863(2*n+5)), A336894(n+3)]`
-/

namespace A032788.P191486074167443146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336840 (A336863 (2 * n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336894 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032788.P191486074167443146

/-!
# A032789: Numbers k such that (k*(k+1)*(k+2)) / (k+(k+1)+(k+2)) is a palindrome.

The programs for A032789, there is no canonical definition to state claims against.
-/

/-! ## A032789.P1203254256374441853

`floor(sqrt(3*A032790(n+1)))`
-/

namespace A032789.P1203254256374441853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (3 * A032790 (n + 1))

end

end A032789.P1203254256374441853

/-! ## A032789.P7620929810445757559

`ceil(A057428(n)+sqrt(3*A032790(n+1)))`
-/

namespace A032789.P7620929810445757559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A057428 n : ℝ) + Real.sqrt (3 * A032790 (n + 1) : ℝ)⌉

end

end A032789.P7620929810445757559

/-! ## A032789.P17195529816016286893

`round(sqrt(3*A032790(n+1))-A057427(n))`
-/

namespace A032789.P17195529816016286893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (3 * A032790 (n + 1) : ℝ) - (A057427 n : ℝ))

end

end A032789.P17195529816016286893

/-! ## A032789.P6221311459665139803

`A202304(A032790(n+1))`
-/

namespace A032789.P6221311459665139803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202304 (A032790 (n + 1)).toNat

end

end A032789.P6221311459665139803

/-! ## A032789.P10326281792237317968

`A278814(A032790(n+1))-A261675(n)`
-/

namespace A032789.P10326281792237317968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278814 (A032790 (n + 1)).toNat - A261675 n

end

end A032789.P10326281792237317968

/-!
# A032790: Palindromic quotients (k*(k+1)*(k+2)) / (k+(k+1)+(k+2)).

The programs for A032790, there is no canonical definition to state claims against.
-/

/-! ## A032790.P16940091893669587193

`floor((A032789(n+1)+1)²/3)`
-/

namespace A032790.P16940091893669587193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A032789 (n + 1) + 1) ^ 2 : ℚ) / 3⌋

end

end A032790.P16940091893669587193

/-! ## A032790.P9211819311648880032

`A032765(A032789(n+1))`
-/

namespace A032790.P9211819311648880032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032765 (A032789 (n + 1)).toNat

end

end A032790.P9211819311648880032

/-! ## A032790.P10286350620197956268

`∩[A001082(n+1), A002113(n+1)]`
-/

namespace A032790.P10286350620197956268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001082 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032790.P10286350620197956268

/-! ## A032790.P14609090165024860953

`A000212(A032789(n+1)+1)`
-/

namespace A032790.P14609090165024860953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 (A032789 (n + 1) + 1).toNat

end

end A032790.P14609090165024860953

/-! ## A032790.P7287778336672488667

`eq[A089801(n), A261675(n)]`
-/

namespace A032790.P7287778336672488667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089801 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261675 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032790.P7287778336672488667

/-!
# A032791: Numbers k such that k*(k+1)*(k+2) / (k+(k+1)+(k+2)) is a lucky number.

The programs for A032791, there is no canonical definition to state claims against.
-/

/-! ## A032791.P352476966535252240

`A078173(A032792(n+1))`
-/

namespace A032791.P352476966535252240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078173 (A032792 (n + 1)).toNat

end

end A032791.P352476966535252240

/-! ## A032791.P6362249252513746130

`A202304(∩[A137168(n+1), A032765(n)])`
-/

namespace A032791.P6362249252513746130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137168 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032765 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202304 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A032791.P6362249252513746130

/-!
# A032792: Quotients k*(k+1)*(k+2) / (k+(k+1)+(k+2)) that are lucky numbers.

The programs for A032792, there is no canonical definition to state claims against.
-/

/-! ## A032792.P11885609096491490566

`A032765(A032791(1+n))`
-/

namespace A032792.P11885609096491490566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032765 (A032791 (1 + n)).toNat

end

end A032792.P11885609096491490566

/-! ## A032792.P15001024481783470988

`A000212(A032791(1+n)+1)`
-/

namespace A032792.P15001024481783470988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 (A032791 (1 + n) + 1).toNat

end

end A032792.P15001024481783470988

/-! ## A032792.P17536191021172793644

`A229154(A032791(1+n)+1)`
-/

namespace A032792.P17536191021172793644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229154 (A032791 (1 + n) + 1).toNat

end

end A032792.P17536191021172793644

/-! ## A032792.P10267094866392219552

`∩[A000959(n+1), A032765(n)]`
-/

namespace A032792.P10267094866392219552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032765 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032792.P10267094866392219552

/-! ## A032792.P16429542027961835713

`∩[A000959(n+1), A256320(n)]`
-/

namespace A032792.P16429542027961835713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032792.P16429542027961835713

/-! ## A032792.P1750564010226866342

`∩[A000959(n+1), A001082(n+1)]`
-/

namespace A032792.P1750564010226866342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032792.P1750564010226866342

/-! ## A032792.P14778892854514410190

`∩[A000959(n+1), A260090(n+1)]`
-/

namespace A032792.P14778892854514410190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032792.P14778892854514410190

/-! ## A032792.P1884400004009420308

`∩[A137168(n+1), A032765(n)]`
-/

namespace A032792.P1884400004009420308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137168 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032765 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032792.P1884400004009420308

/-! ## A032792.P2038727941184062229

`∩[A137168(n+1), A256320(n)]`
-/

namespace A032792.P2038727941184062229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137168 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032792.P2038727941184062229

/-! ## A032792.P9243863629634492346

`∩[A137168(n+1), A371154(n)]`
-/

namespace A032792.P9243863629634492346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137168 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371154 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032792.P9243863629634492346

/-!
# A032793: Numbers that are congruent to {1, 2, 4} mod 5.

The programs for A032793, the canonical program `A032793.P4527093573716052088` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032793 has offset 1).

The definition of A032793 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A032793.anchor (n : ℕ) (hn : 1 ≤ n) : A032793 n = (Nat.nth (fun k => k % 5 ∈ ({1, 2, 4} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A032.A032793`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A032793.P4527093573716052088

`a(n-3)+5` with `a(0)=1, a(1)=2, a(2)=4`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032793

/-- `a(n-3)+5` -/
def P4527093573716052088.Spec : Prop :=
  ∀ n, (P4527093573716052088.a n : ℤ) = A032793 (n + 1)

theorem P4527093573716052088.correct : P4527093573716052088.Spec := by
  intro n
  simp only [A032793, Nat.add_sub_cancel]

end A032793

/-! ## A032793.P5954020992845122588

`floor((5*(n+1)-2)/3)`
-/

namespace A032793.P5954020992845122588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((5 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋

end

end A032793.P5954020992845122588

namespace A032793

/-- `floor((5*(n+1)-2)/3)` -/
def P5954020992845122588.Spec : Prop :=
  ∀ n, P5954020992845122588.a n = A032793 (n + 1)

end A032793

/-! ## A032793.P2821332890657224190

`ogf((1+x+2x^2+x^3)/(1-x-x^3+x^4))`
-/

namespace A032793.P2821332890657224190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 1] [1, -1, 0, -1, 1] n

end

end A032793.P2821332890657224190

namespace A032793

/-- `ogf((1+x+2x^2+x^3)/(1-x-x^3+x^4))` -/
def P2821332890657224190.Spec : Prop :=
  ∀ n, P2821332890657224190.a n = A032793 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2821332890657224190.correct : P2821332890657224190.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032793, Nat.add_sub_cancel, A032793.P2821332890657224190.a, A032793.P4527093573716052088.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032793

/-! ## A032793.P11997641578436311290

`(15*(n+1)-9+2*sqrt(3)*sin(2*(n+1)*π/3))/9`
-/

namespace A032793.P11997641578436311290
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((15 * (n + 1) : ℤ) - 9 : ℝ) + 2 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 9

end

end A032793.P11997641578436311290

namespace A032793

/-- `(15*(n+1)-9+2*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
def P11997641578436311290.Spec : Prop :=
  ∀ n, P11997641578436311290.a n = (A032793 (n + 1) : ℝ)

end A032793

/-! ## A032793.P9854458227682546320

`ceil(or(1, 10*n)/6)`
-/

namespace A032793.P9854458227682546320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 1 (10 * n) : ℚ) / 6⌉

end

end A032793.P9854458227682546320

namespace A032793

/-- `ceil(or(1, 10*n)/6)` -/
def P9854458227682546320.Spec : Prop :=
  ∀ n, P9854458227682546320.a n = A032793 (n + 1)

end A032793

/-! ## A032793.P12385147963426706781

`ceil(xor(1, 10*n)/6)`
-/

namespace A032793.P12385147963426706781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (10 * n) : ℚ) / 6⌉

end

end A032793.P12385147963426706781

namespace A032793

/-- `ceil(xor(1, 10*n)/6)` -/
def P12385147963426706781.Spec : Prop :=
  ∀ n, P12385147963426706781.a n = A032793 (n + 1)

end A032793

/-! ## A032793.P11473009563396217184

`∑[gcd(2, n%3)]-1`
-/

namespace A032793.P11473009563396217184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n % 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A032793.P11473009563396217184

namespace A032793

/-- `∑[gcd(2, n%3)]-1` -/
def P11473009563396217184.Spec : Prop :=
  ∀ n, P11473009563396217184.a n = A032793 (n + 1)

end A032793

/-! ## A032793.P17875875322388744030

`fp[lcm(3, 3*n)/5]`
-/

namespace A032793.P17875875322388744030
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 (3 * n) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A032793.P17875875322388744030

namespace A032793

/-- `fp[lcm(3, 3*n)/5]` -/
def P17875875322388744030.Spec : Prop :=
  ∀ n, (P17875875322388744030.a n : ℤ) = A032793 (n + 1)

end A032793

/-! ## A032793.P8978761465481903463

`fp[(2*n+n)/5]`
-/

namespace A032793.P8978761465481903463
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + n : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A032793.P8978761465481903463

namespace A032793

/-- `fp[(2*n+n)/5]` -/
def P8978761465481903463.Spec : Prop :=
  ∀ n, (P8978761465481903463.a n : ℤ) = A032793 (n + 1)

end A032793

/-! ## A032793.P11453070409849536856

`∑[and(1, dr(6*n))+1]`
-/

namespace A032793.P11453070409849536856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.digitalRoot (6 * n : ℤ)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032793.P11453070409849536856

namespace A032793

/-- `∑[and(1, dr(6*n))+1]` -/
def P11453070409849536856.Spec : Prop :=
  ∀ n, (P11453070409849536856.a n : ℤ) = A032793 (n + 1)

end A032793

/-! ## A032793.P16741224474898006622

`ceil(5/(6*acot(2*n)))`
-/

namespace A032793.P16741224474898006622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈5 / (6 * SequenceMachineLib.acot (2 * n : ℝ))⌉

end

end A032793.P16741224474898006622

namespace A032793

/-- `ceil(5/(6*acot(2*n)))` -/
def P16741224474898006622.Spec : Prop :=
  ∀ n, P16741224474898006622.a n = A032793 (n + 1)

end A032793

/-! ## A032793.P1670342785383694773

`∑[(1-n)²%3]+n`
-/

namespace A032793.P1670342785383694773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((1 - (n : ℤ)) ^ 2) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A032793.P1670342785383694773

namespace A032793

/-- `∑[(1-n)²%3]+n` -/
def P1670342785383694773.Spec : Prop :=
  ∀ n, P1670342785383694773.a n = A032793 (n + 1)

end A032793

/-! ## A032793.P11143276490793937236

`lt[n, n*(2*n)%5]`
-/

namespace A032793.P11143276490793937236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n % 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032793.P11143276490793937236

namespace A032793

/-- `lt[n, n*(2*n)%5]` -/
def P11143276490793937236.Spec : Prop :=
  ∀ n, (P11143276490793937236.a n : ℤ) = A032793 (n + 1)

end A032793

/-! ## A032793.P11871449685252095878

`∑[abs(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A032793.P11871449685252095878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032793.P11871449685252095878

namespace A032793

/-- `∑[abs(a(n-3))]` -/
def P11871449685252095878.Spec : Prop :=
  ∀ n, (P11871449685252095878.a n : ℤ) = A032793 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11871449685252095878.correct : P11871449685252095878.Spec := by
  sequence_tactic Tactics.keepers_merged [A032793] [A032793.P11871449685252095878.f1, A032793.P11871449685252095878.a, A032793.P4527093573716052088.a] []

end A032793

/-! ## A032793.P12801825993917869359

`∑[a(n-3)!]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A032793.P12801825993917869359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  Nat.factorial (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032793.P12801825993917869359

namespace A032793

/-- `∑[a(n-3)!]` -/
def P12801825993917869359.Spec : Prop :=
  ∀ n, (P12801825993917869359.a n : ℤ) = A032793 (n + 1)

end A032793

/-! ## A032793.P13777175401321213790

`∑[dr(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A032793.P13777175401321213790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032793.P13777175401321213790

namespace A032793

/-- `∑[dr(a(n-3))]` -/
def P13777175401321213790.Spec : Prop :=
  ∀ n, (P13777175401321213790.a n : ℤ) = A032793 (n + 1)

end A032793

/-! ## A032793.P707873530013045924

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A032793.P707873530013045924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032793.P707873530013045924

namespace A032793

/-- `∑[floor(a(n-3))]` -/
def P707873530013045924.Spec : Prop :=
  ∀ n, (P707873530013045924.a n : ℤ) = A032793 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P707873530013045924.correct : P707873530013045924.Spec := by
  sequence_tactic Tactics.keepers_merged [A032793] [A032793.P707873530013045924.f1, A032793.P707873530013045924.a, A032793.P4527093573716052088.a] []

end A032793

/-! ## A032793.P11288353424406568646

`∑[ceil(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A032793.P11288353424406568646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032793.P11288353424406568646

namespace A032793

/-- `∑[ceil(a(n-3))]` -/
def P11288353424406568646.Spec : Prop :=
  ∀ n, (P11288353424406568646.a n : ℤ) = A032793 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11288353424406568646.correct : P11288353424406568646.Spec := by
  sequence_tactic Tactics.keepers_merged [A032793] [A032793.P11288353424406568646.f1, A032793.P11288353424406568646.a, A032793.P4527093573716052088.a] []

end A032793

/-! ## A032793.P13138238073990262656

`∑[round(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`

`round` is left out, it is the identity on integers.
-/

namespace A032793.P13138238073990262656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032793.P13138238073990262656

namespace A032793

/-- `∑[round(a(n-3))]` -/
def P13138238073990262656.Spec : Prop :=
  ∀ n, (P13138238073990262656.a n : ℤ) = A032793 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13138238073990262656.correct : P13138238073990262656.Spec := by
  sequence_tactic Tactics.keepers_merged [A032793] [A032793.P13138238073990262656.f1, A032793.P13138238073990262656.a, A032793.P4527093573716052088.a] []

end A032793

/-! ## A032793.P16068415252850661113

`∑[((n+2)²%3)²]+n`
-/

namespace A032793.P16068415252850661113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 % 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A032793.P16068415252850661113

namespace A032793

/-- `∑[((n+2)²%3)²]+n` -/
def P16068415252850661113.Spec : Prop :=
  ∀ n, (P16068415252850661113.a n : ℤ) = A032793 (n + 1)

end A032793

/-!
# A032794: Positive integers of the form n(n+1)(n+2)(n+3)(n+4)/(n+(n+1)+(n+2)+(n+3)+(n+4)) that are a multiple of n.

The programs for A032794, the canonical program `A032794.P14243474388669591490` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032794 has offset 1).

The definition of A032794 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032794.P14243474388669591490

`ogf((8+28x+188x^2+500x^3+364x^4+824x^5+656x^6+208x^7+188x^8+36x^9)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032794

/-- `ogf((8+28x+188x^2+500x^3+364x^4+824x^5+656x^6+208x^7+188x^8+36x^9)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))` -/
def P14243474388669591490.Spec : Prop :=
  ∀ n, P14243474388669591490.a n = A032794 (n + 1)

theorem P14243474388669591490.correct : P14243474388669591490.Spec := by
  intro n
  simp only [A032794, Nat.add_sub_cancel]

end A032794

/-! ## A032794.P9474049706153190333

`A032793(n+1)*A032795(n+1)`
-/

namespace A032794.P9474049706153190333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032793 (n + 1) * A032795 (n + 1)

end

end A032794.P9474049706153190333

namespace A032794

/-- `A032793(n+1)*A032795(n+1)` -/
def P9474049706153190333.Spec : Prop :=
  ∀ n, P9474049706153190333.a n = A032794 (n + 1)

end A032794

/-! ## A032794.P3546049341645114275

`(A398205(n+1)-A398205(n))*A032795(n+1)`
-/

namespace A032794.P3546049341645114275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A398205 (n + 1) - A398205 n) * A032795 (n + 1)

end

end A032794.P3546049341645114275

namespace A032794

/-- `(A398205(n+1)-A398205(n))*A032795(n+1)` -/
def P3546049341645114275.Spec : Prop :=
  ∀ n, P3546049341645114275.a n = A032794 (n + 1)

end A032794

/-! ## A032794.P15494052535104857542

`A032770(A042968(n+1))`
-/

namespace A032794.P15494052535104857542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032770 (A042968 (n + 1)).toNat

end

end A032794.P15494052535104857542

namespace A032794

/-- `A032770(A042968(n+1))` -/
def P15494052535104857542.Spec : Prop :=
  ∀ n, P15494052535104857542.a n = A032794 (n + 1)

end A032794

/-! ## A032794.P2168462331993943310

`A032768(A032793(n+1))`
-/

namespace A032794.P2168462331993943310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032768 (A032793 (n + 1)).toNat

end

end A032794.P2168462331993943310

namespace A032794

/-- `A032768(A032793(n+1))` -/
def P2168462331993943310.Spec : Prop :=
  ∀ n, P2168462331993943310.a n = A032794 (n + 1)

end A032794

/-!
# A032795: Positive numbers k such that (k+1)*(k+2)*(k+3)*(k+4)/(k+(k+1)+(k+2)+(k+3)+(k+4)) is an integer.

The programs for A032795, the canonical program `A032795.P3387722789288988087` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032795 has offset 1).

The definition of A032795 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032795.P1844512548392742011

`ogf((8+10x+38x^2+46x^3+20x^4+22x^5+6x^6)/(1-x-3x^3+3x^4+3x^6-3x^7-x^9+x^10))`
-/

namespace A032795.P1844512548392742011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 10, 38, 46, 20, 22, 6] [1, -1, 0, -3, 3, 0, 3, -3, 0, -1, 1] n

end

end A032795.P1844512548392742011

namespace A032795

/-- `ogf((8+10x+38x^2+46x^3+20x^4+22x^5+6x^6)/(1-x-3x^3+3x^4+3x^6-3x^7-x^9+x^10))` -/
def P1844512548392742011.Spec : Prop :=
  ∀ n, P1844512548392742011.a n = A032795 (n + 1)

end A032795

/-! ## A032795.P3387722789288988087

`A032794(n+1)/A032793(n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A032795

/-- `A032794(n+1)/A032793(n+1)` -/
def P3387722789288988087.Spec : Prop :=
  ∀ n, P3387722789288988087.a n = (A032795 (n + 1) : ℚ)

end A032795

/-! ## A032795.P197403954491856603

`A032794(n+1)/(A103221(n)+A007494(n))`
-/

namespace A032795.P197403954491856603
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032794 (n + 1) : ℚ) / (A103221 n + A007494 n : ℚ)

end

end A032795.P197403954491856603

namespace A032795

/-- `A032794(n+1)/(A103221(n)+A007494(n))` -/
def P197403954491856603.Spec : Prop :=
  ∀ n, P197403954491856603.a n = (A032795 (n + 1) : ℚ)

end A032795

/-! ## A032795.P5608373223061174608

`A032794(n+1)/(A398205(n+1)-A398205(n))`
-/

namespace A032795.P5608373223061174608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032794 (n + 1) : ℚ) / (A398205 (n + 1) - A398205 n : ℚ)

end

end A032795.P5608373223061174608

namespace A032795

/-- `A032794(n+1)/(A398205(n+1)-A398205(n))` -/
def P5608373223061174608.Spec : Prop :=
  ∀ n, P5608373223061174608.a n = (A032795 (n + 1) : ℚ)

end A032795

/-! ## A032795.P4151898175124736946

`A032770(A042968(n+1))/A032793(n+1)`
-/

namespace A032795.P4151898175124736946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032770 (A042968 (n + 1)).toNat : ℚ) / (A032793 (n + 1) : ℚ)

end

end A032795.P4151898175124736946

namespace A032795

/-- `A032770(A042968(n+1))/A032793(n+1)` -/
def P4151898175124736946.Spec : Prop :=
  ∀ n, P4151898175124736946.a n = (A032795 (n + 1) : ℚ)

end A032795

/-! ## A032795.P18132230246135543655

`A032794(n+1)/(A002264(2*n)+n+1)`
-/

namespace A032795.P18132230246135543655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032794 (n + 1) : ℚ) / (A002264 (2 * n) + (n + 1 : ℤ) : ℚ)

end

end A032795.P18132230246135543655

namespace A032795

/-- `A032794(n+1)/(A002264(2*n)+n+1)` -/
def P18132230246135543655.Spec : Prop :=
  ∀ n, P18132230246135543655.a n = (A032795 (n + 1) : ℚ)

end A032795

/-! ## A032795.P18323331479926752330

`A032794(n+1)/A103221(10*n)`
-/

namespace A032795.P18323331479926752330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032794 (n + 1) : ℚ) / (A103221 (10 * n) : ℚ)

end

end A032795.P18323331479926752330

namespace A032795

/-- `A032794(n+1)/A103221(10*n)` -/
def P18323331479926752330.Spec : Prop :=
  ∀ n, P18323331479926752330.a n = (A032795 (n + 1) : ℚ)

end A032795

/-!
# A032796: Numbers that are congruent to {1, 2, 3, 5, 6} mod 7.

The programs for A032796, the canonical program `A032796.P7061421824438314271` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032796 has offset 1).

The definition of A032796 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A032796.anchor (n : ℕ) (hn : 1 ≤ n) : A032796 n = (Nat.nth (fun k => k % 7 ∈ ({1, 2, 3, 5, 6} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A032.A032796`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A032796.P7061421824438314271

`ogf((1+x+x^2+2x^3+x^4+x^5)/(1-x-x^5+x^6))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032796

/-- `ogf((1+x+x^2+2x^3+x^4+x^5)/(1-x-x^5+x^6))` -/
def P7061421824438314271.Spec : Prop :=
  ∀ n, P7061421824438314271.a n = A032796 (n + 1)

theorem P7061421824438314271.correct : P7061421824438314271.Spec := by
  intro n
  simp only [A032796, Nat.add_sub_cancel]

end A032796

/-! ## A032796.P9524556079590182374

`comp[ceil(7/2*n)]`
-/

namespace A032796.P9524556079590182374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(7 : ℚ) / 2 * (n : ℚ)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A032796.P9524556079590182374

namespace A032796

/-- `comp[ceil(7/2*n)]` -/
def P9524556079590182374.Spec : Prop :=
  ∀ n, (P9524556079590182374.a n : ℤ) = A032796 (n + 1)

end A032796

/-! ## A032796.P1157438275952118810

`fp[n-2*n/7]`
-/

namespace A032796.P1157438275952118810
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (2 * n : ℚ) / 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A032796.P1157438275952118810

namespace A032796

/-- `fp[n-2*n/7]` -/
def P1157438275952118810.Spec : Prop :=
  ∀ n, (P1157438275952118810.a n : ℤ) = A032796 (n + 1)

end A032796

/-! ## A032796.P13825746851093430584

`∑[runs[ceil(5*n/7)]]`
-/

namespace A032796.P13825746851093430584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈5 * ((n : ℚ) / 7)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032796.P13825746851093430584

namespace A032796

/-- `∑[runs[ceil(5*n/7)]]` -/
def P13825746851093430584.Spec : Prop :=
  ∀ n, (P13825746851093430584.a n : ℤ) = A032796 (n + 1)

end A032796

/-! ## A032796.P5997543811895406276

`comp[a(n-2)+7]` with `a(0)=0, a(1)=4`
-/

namespace A032796.P5997543811895406276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  f1 (n - 2) + 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A032796.P5997543811895406276

namespace A032796

/-- `comp[a(n-2)+7]` -/
def P5997543811895406276.Spec : Prop :=
  ∀ n, (P5997543811895406276.a n : ℤ) = A032796 (n + 1)

end A032796

/-! ## A032796.P2474730344283567468

`ceil(7/(10*acot(2*n)))`
-/

namespace A032796.P2474730344283567468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈7 / (10 * SequenceMachineLib.acot (2 * n : ℝ))⌉

end

end A032796.P2474730344283567468

namespace A032796

/-- `ceil(7/(10*acot(2*n)))` -/
def P2474730344283567468.Spec : Prop :=
  ∀ n, P2474730344283567468.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P11730158852228480656

`lt[n, n*(2*n)%7]`
-/

namespace A032796.P11730158852228480656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n % 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A032796.P11730158852228480656

namespace A032796

/-- `lt[n, n*(2*n)%7]` -/
def P11730158852228480656.Spec : Prop :=
  ∀ n, (P11730158852228480656.a n : ℤ) = A032796 (n + 1)

end A032796

/-! ## A032796.P8342284941518647231

`abs(xor(floor(7*n/5), -1))`
-/

namespace A032796.P8342284941518647231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor ⌊7 * ((n : ℚ) / 5)⌋ (-1)|

end

end A032796.P8342284941518647231

namespace A032796

/-- `abs(xor(floor(7*n/5), -1))` -/
def P8342284941518647231.Spec : Prop :=
  ∀ n, P8342284941518647231.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P16084345271947720806

`ceil(or(1, 2*n)/5+n)`
-/

namespace A032796.P16084345271947720806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 1 (2 * n) : ℚ) / 5 + (n : ℚ)⌉

end

end A032796.P16084345271947720806

namespace A032796

/-- `ceil(or(1, 2*n)/5+n)` -/
def P16084345271947720806.Spec : Prop :=
  ∀ n, P16084345271947720806.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P14218570048767169891

`ceil(xor(1, 2*n)/5+n)`
-/

namespace A032796.P14218570048767169891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (2 * n) : ℚ) / 5 + (n : ℚ)⌉

end

end A032796.P14218570048767169891

namespace A032796

/-- `ceil(xor(1, 2*n)/5+n)` -/
def P14218570048767169891.Spec : Prop :=
  ∀ n, P14218570048767169891.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P17903408617233692912

`a(n-5)+7` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5, a(4)=6`
-/

namespace A032796.P17903408617233692912
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 5, 6] fun n a =>
  a (n - 5) + 7

end

end A032796.P17903408617233692912

namespace A032796

/-- `a(n-5)+7` -/
def P17903408617233692912.Spec : Prop :=
  ∀ n, (P17903408617233692912.a n : ℤ) = A032796 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17903408617233692912.correct : P17903408617233692912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032796, Nat.add_sub_cancel, A032796.P17903408617233692912.a, A032796.P7061421824438314271.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032796

/-! ## A032796.P7563734457781767798

`∑[floor(a(n-5))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=1, a(5)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A032796.P7563734457781767798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 2, 1, 2] fun n f1 =>
  f1 (n - 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032796.P7563734457781767798

namespace A032796

/-- `∑[floor(a(n-5))]` -/
def P7563734457781767798.Spec : Prop :=
  ∀ n, (P7563734457781767798.a n : ℤ) = A032796 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7563734457781767798.correct : P7563734457781767798.Spec := by
  sequence_tactic Tactics.keepers_merged [A032796] [A032796.P7563734457781767798.f1, A032796.P7563734457781767798.a, A032796.P7061421824438314271.a] []

end A032796

/-! ## A032796.P5183682154994192952

`floor(lcm(2, 2*n)/5+n+1)`
-/

namespace A032796.P5183682154994192952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lcm 2 (2 * n) : ℚ) / 5 + (n + 1 : ℚ)⌋

end

end A032796.P5183682154994192952

namespace A032796

/-- `floor(lcm(2, 2*n)/5+n+1)` -/
def P5183682154994192952.Spec : Prop :=
  ∀ n, P5183682154994192952.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P17234653599620755278

`floor(2*n/5)+C(n+1, n)`
-/

namespace A032796.P17234653599620755278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 5⌋ + (Nat.choose (n + 1) n : ℤ)

end

end A032796.P17234653599620755278

namespace A032796

/-- `floor(2*n/5)+C(n+1, n)` -/
def P17234653599620755278.Spec : Prop :=
  ∀ n, P17234653599620755278.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P6282834899725142238

`comp[3-(∑[and(1, n)]-4*n)]+1`
-/

namespace A032796.P6282834899725142238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (4 * n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A032796.P6282834899725142238

namespace A032796

/-- `comp[3-(∑[and(1, n)]-4*n)]+1` -/
def P6282834899725142238.Spec : Prop :=
  ∀ n, (P6282834899725142238.a n : ℤ) = A032796 (n + 1)

end A032796

/-! ## A032796.P12669414387152712632

`floor(xor(1, 2*n+1)/5+n+1)`
-/

namespace A032796.P12669414387152712632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (2 * n + 1) : ℚ) / 5 + (n + 1 : ℚ)⌋

end

end A032796.P12669414387152712632

namespace A032796

/-- `floor(xor(1, 2*n+1)/5+n+1)` -/
def P12669414387152712632.Spec : Prop :=
  ∀ n, P12669414387152712632.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P1482552233343942992

`round((lcm(4, 2*n+1)-(n+1))/5)`
-/

namespace A032796.P1482552233343942992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((Nat.lcm 4 (2 * n + 1) : ℤ) - (n + 1 : ℤ) : ℚ) / 5)

end

end A032796.P1482552233343942992

namespace A032796

/-- `round((lcm(4, 2*n+1)-(n+1))/5)` -/
def P1482552233343942992.Spec : Prop :=
  ∀ n, P1482552233343942992.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P12104936484233929906

`ceil((2*n+1)/5)+gcd(n, 2*n)`
-/

namespace A032796.P12104936484233929906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * n + 1 : ℚ) / 5⌉ + (Nat.gcd n (2 * n) : ℤ)

end

end A032796.P12104936484233929906

namespace A032796

/-- `ceil((2*n+1)/5)+gcd(n, 2*n)` -/
def P12104936484233929906.Spec : Prop :=
  ∀ n, P12104936484233929906.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P16796610551506676629

`ceil(C(2*n+1, 2*n)/5+n)`
-/

namespace A032796.P16796610551506676629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (2 * n + 1) (2 * n) : ℚ) / 5 + (n : ℚ)⌉

end

end A032796.P16796610551506676629

namespace A032796

/-- `ceil(C(2*n+1, 2*n)/5+n)` -/
def P16796610551506676629.Spec : Prop :=
  ∀ n, P16796610551506676629.a n = A032796 (n + 1)

end A032796

/-! ## A032796.P17877646575026046734

`n-floor((a(n-1)-3*n)/4)` with `a(0)=1`
-/

namespace A032796.P17877646575026046734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) - ⌊(a (n - 1) - (3 * n : ℤ) : ℚ) / 4⌋

end

end A032796.P17877646575026046734

namespace A032796

/-- `n-floor((a(n-1)-3*n)/4)` -/
def P17877646575026046734.Spec : Prop :=
  ∀ n, P17877646575026046734.a n = A032796 (n + 1)

end A032796

/-!
# A032797: Numbers n such that n(n+1)(n+2)...(n+10) /(n+(n+1)+(n+2)+...+(n+10)) is a multiple of n.

The programs for A032797, the canonical program `A032797.P7915281827361216337` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032797 has offset 1).

The definition of A032797 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032797.P3525673595752685737

`ogf((1+x+x^2+x^3+x^4+2x^5+x^6+x^7+x^8+x^9)/(1-x-x^9+x^10))`
-/

namespace A032797.P3525673595752685737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1, 1, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A032797.P3525673595752685737

namespace A032797

/-- `ogf((1+x+x^2+x^3+x^4+2x^5+x^6+x^7+x^8+x^9)/(1-x-x^9+x^10))` -/
def P3525673595752685737.Spec : Prop :=
  ∀ n, P3525673595752685737.a n = A032797 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3525673595752685737.correct : P3525673595752685737.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032797, Nat.add_sub_cancel, A032797.P3525673595752685737.a, A032797.P7915281827361216337.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032797

/-! ## A032797.P7915281827361216337

`a(n-1)+a(n-9)-a(n-10)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=7, a(6)=8, a(7)=9, a(8)=10, a(9)=12`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032797

/-- `a(n-1)+a(n-9)-a(n-10)` -/
def P7915281827361216337.Spec : Prop :=
  ∀ n, P7915281827361216337.a n = A032797 (n + 1)

theorem P7915281827361216337.correct : P7915281827361216337.Spec := by
  intro n
  simp only [A032797, Nat.add_sub_cancel]

end A032797

/-! ## A032797.P16992174660994139177

`comp[ceil(11/2*n)]`
-/

namespace A032797.P16992174660994139177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(11 : ℚ) / 2 * (n : ℚ)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A032797.P16992174660994139177

namespace A032797

/-- `comp[ceil(11/2*n)]` -/
def P16992174660994139177.Spec : Prop :=
  ∀ n, (P16992174660994139177.a n : ℤ) = A032797 (n + 1)

end A032797

/-! ## A032797.P8336218947040817632

`ceil(11/(9*acot(n)))`
-/

namespace A032797.P8336218947040817632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈11 / (9 * SequenceMachineLib.acot (n : ℝ))⌉

end

end A032797.P8336218947040817632

namespace A032797

/-- `ceil(11/(9*acot(n)))` -/
def P8336218947040817632.Spec : Prop :=
  ∀ n, P8336218947040817632.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P11360840623354368984

`ceil(or(1, 44*n)/36)`
-/

namespace A032797.P11360840623354368984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 1 (44 * n) : ℚ) / 36⌉

end

end A032797.P11360840623354368984

namespace A032797

/-- `ceil(or(1, 44*n)/36)` -/
def P11360840623354368984.Spec : Prop :=
  ∀ n, P11360840623354368984.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P17688565514381561430

`∑[char[∑[gcd(2, n)+3]]+1]`
-/

namespace A032797.P17688565514381561430
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032797.P17688565514381561430

namespace A032797

/-- `∑[char[∑[gcd(2, n)+3]]+1]` -/
def P17688565514381561430.Spec : Prop :=
  ∀ n, (P17688565514381561430.a n : ℤ) = A032797 (n + 1)

end A032797

/-! ## A032797.P13986369307624228241

`∑[char[∑[5-n%2]]+1]`
-/

namespace A032797.P13986369307624228241
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ((n % 2 : ℕ) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032797.P13986369307624228241

namespace A032797

/-- `∑[char[∑[5-n%2]]+1]` -/
def P13986369307624228241.Spec : Prop :=
  ∀ n, (P13986369307624228241.a n : ℤ) = A032797 (n + 1)

end A032797

/-! ## A032797.P5823646431467064007

`floor(∑[floor(a(n-3))]/3)` with `a(0)=3, a(1)=3, a(2)=4, a(3)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A032797.P5823646431467064007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3, 4, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌋

end

end A032797.P5823646431467064007

namespace A032797

/-- `floor(∑[floor(a(n-3))]/3)` -/
def P5823646431467064007.Spec : Prop :=
  ∀ n, P5823646431467064007.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P9209443846557424827

`A002264(A004523(n))+n+1`
-/

namespace A032797.P9209443846557424827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A004523 n).toNat + (n + 1 : ℤ)

end

end A032797.P9209443846557424827

namespace A032797

/-- `A002264(A004523(n))+n+1` -/
def P9209443846557424827.Spec : Prop :=
  ∀ n, P9209443846557424827.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P11729335493077882029

`A289133(n+3)+n`
-/

namespace A032797.P11729335493077882029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289133 (n + 3) + (n : ℤ)

end

end A032797.P11729335493077882029

namespace A032797

/-- `A289133(n+3)+n` -/
def P11729335493077882029.Spec : Prop :=
  ∀ n, P11729335493077882029.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P18339978175495550221

`A152467(A042965(n+1))+n+1`
-/

namespace A032797.P18339978175495550221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (A042965 (n + 1)).toNat + (n + 1 : ℤ)

end

end A032797.P18339978175495550221

namespace A032797

/-- `A152467(A042965(n+1))+n+1` -/
def P18339978175495550221.Spec : Prop :=
  ∀ n, P18339978175495550221.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P9285575758555296428

`A008620(A002264(2*n))+n`
-/

namespace A032797.P9285575758555296428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A002264 (2 * n)).toNat + (n : ℤ)

end

end A032797.P9285575758555296428

namespace A032797

/-- `A008620(A002264(2*n))+n` -/
def P9285575758555296428.Spec : Prop :=
  ∀ n, P9285575758555296428.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P13733091517945544821

`A008620(A093390(2*n))+n`
-/

namespace A032797.P13733091517945544821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A093390 (2 * n)).toNat + (n : ℤ)

end

end A032797.P13733091517945544821

namespace A032797

/-- `A008620(A093390(2*n))+n` -/
def P13733091517945544821.Spec : Prop :=
  ∀ n, P13733091517945544821.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P11238695057345887422

`record[A328399(n)+A002264(A002264(n))]`
-/

namespace A032797.P11238695057345887422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 n + A002264 (A002264 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032797.P11238695057345887422

namespace A032797

/-- `record[A328399(n)+A002264(A002264(n))]` -/
def P11238695057345887422.Spec : Prop :=
  ∀ n, P11238695057345887422.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P671040629245276591

`A002264(A002264(A005843(n)))+n+1`
-/

namespace A032797.P671040629245276591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A002264 (A005843 n).toNat).toNat + (n + 1 : ℤ)

end

end A032797.P671040629245276591

namespace A032797

/-- `A002264(A002264(A005843(n)))+n+1` -/
def P671040629245276591.Spec : Prop :=
  ∀ n, P671040629245276591.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P10806126979483556166

`A002264(A002264(A061891(n)))+n+1`
-/

namespace A032797.P10806126979483556166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A002264 (A061891 n).toNat).toNat + (n + 1 : ℤ)

end

end A032797.P10806126979483556166

namespace A032797

/-- `A002264(A002264(A061891(n)))+n+1` -/
def P10806126979483556166.Spec : Prop :=
  ∀ n, P10806126979483556166.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P6978849872683553534

`A067251(Δ[n²])-n`
-/

namespace A032797.P6978849872683553534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067251 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n : ℤ)

end

end A032797.P6978849872683553534

namespace A032797

/-- `A067251(Δ[n²])-n` -/
def P6978849872683553534.Spec : Prop :=
  ∀ n, P6978849872683553534.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P13105928491880158844

`A343609(2*n)+n+1`
-/

namespace A032797.P13105928491880158844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343609 (2 * n) + (n + 1 : ℤ)

end

end A032797.P13105928491880158844

namespace A032797

/-- `A343609(2*n)+n+1` -/
def P13105928491880158844.Spec : Prop :=
  ∀ n, P13105928491880158844.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P12021806802579179094

`A342851(2*(n+1))-n`
-/

namespace A032797.P12021806802579179094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342851 (2 * (n + 1)) - (n : ℤ)

end

end A032797.P12021806802579179094

namespace A032797

/-- `A342851(2*(n+1))-n` -/
def P12021806802579179094.Spec : Prop :=
  ∀ n, P12021806802579179094.a n = A032797 (n + 1)

end A032797

/-! ## A032797.P11267906726963017266

`record[comp[A008592(n)]-A064680(n)]`
-/

namespace A032797.P11267906726963017266
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - A064680 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032797.P11267906726963017266

namespace A032797

/-- `record[comp[A008592(n)]-A064680(n)]` -/
def P11267906726963017266.Spec : Prop :=
  ∀ n, P11267906726963017266.a n = A032797 (n + 1)

end A032797

/-!
# A032798: Numbers such that n(n+1)(n+2)...(n+12) / (n+(n+1)+(n+2)+...+(n+12)) is a multiple of n.

The programs for A032798, the canonical program `A032798.P6378694110119232419` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032798 has offset 1).

The definition of A032798 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032798.P6378694110119232419

`ogf((1+x+x^2+x^3+x^4+x^5+2x^6+x^7+x^8+x^9+x^10+x^11)/(1-x-x^11+x^12))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032798

/-- `ogf((1+x+x^2+x^3+x^4+x^5+2x^6+x^7+x^8+x^9+x^10+x^11)/(1-x-x^11+x^12))` -/
def P6378694110119232419.Spec : Prop :=
  ∀ n, P6378694110119232419.a n = A032798 (n + 1)

theorem P6378694110119232419.correct : P6378694110119232419.Spec := by
  intro n
  simp only [A032798, Nat.add_sub_cancel]

end A032798

/-! ## A032798.P3993971245201050570

`comp[ceil(13/2*n)]`
-/

namespace A032798.P3993971245201050570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(13 : ℚ) / 2 * (n : ℚ)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A032798.P3993971245201050570

namespace A032798

/-- `comp[ceil(13/2*n)]` -/
def P3993971245201050570.Spec : Prop :=
  ∀ n, (P3993971245201050570.a n : ℤ) = A032798 (n + 1)

end A032798

/-! ## A032798.P2230745521160667074

`∑[char[∑[6-n%2]]+1]`
-/

namespace A032798.P2230745521160667074
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - ((n % 2 : ℕ) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032798.P2230745521160667074

namespace A032798

/-- `∑[char[∑[6-n%2]]+1]` -/
def P2230745521160667074.Spec : Prop :=
  ∀ n, (P2230745521160667074.a n : ℤ) = A032798 (n + 1)

end A032798

/-! ## A032798.P14933464085177532586

`∑[char[∑[(n+1)%2+5]]+1]`
-/

namespace A032798.P14933464085177532586
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2 + 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032798.P14933464085177532586

namespace A032798

/-- `∑[char[∑[(n+1)%2+5]]+1]` -/
def P14933464085177532586.Spec : Prop :=
  ∀ n, (P14933464085177532586.a n : ℤ) = A032798 (n + 1)

end A032798

/-! ## A032798.P12012739121946662827

`comp[n+∑[and(1, n+1)+5]]+1`
-/

namespace A032798.P12012739121946662827
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1) + 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A032798.P12012739121946662827

namespace A032798

/-- `comp[n+∑[and(1, n+1)+5]]+1` -/
def P12012739121946662827.Spec : Prop :=
  ∀ n, (P12012739121946662827.a n : ℤ) = A032798 (n + 1)

end A032798

/-! ## A032798.P10801877729463054294

`round(A186113(n)/11)`
-/

namespace A032798.P10801877729463054294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A186113 n : ℚ) / 11)

end

end A032798.P10801877729463054294

namespace A032798

/-- `round(A186113(n)/11)` -/
def P10801877729463054294.Spec : Prop :=
  ∀ n, P10801877729463054294.a n = A032798 (n + 1)

end A032798

/-! ## A032798.P1251572223189858996

`comp[A047219(3*(n+1))-n]+1`
-/

namespace A032798.P1251572223189858996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047219 (3 * (n + 1)) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A032798.P1251572223189858996

namespace A032798

/-- `comp[A047219(3*(n+1))-n]+1` -/
def P1251572223189858996.Spec : Prop :=
  ∀ n, (P1251572223189858996.a n : ℤ) = A032798 (n + 1)

end A032798

/-! ## A032798.P18092884931295054756

`A168186(Δ[n²])-n`
-/

namespace A032798.P18092884931295054756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168186 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n : ℤ)

end

end A032798.P18092884931295054756

namespace A032798

/-- `A168186(Δ[n²])-n` -/
def P18092884931295054756.Spec : Prop :=
  ∀ n, P18092884931295054756.a n = A032798 (n + 1)

end A032798

/-! ## A032798.P6087993677151304312

`A344420(2*n)+1+n`
-/

namespace A032798.P6087993677151304312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344420 (2 * n) + 1 + (n : ℤ)

end

end A032798.P6087993677151304312

namespace A032798

/-- `A344420(2*n)+1+n` -/
def P6087993677151304312.Spec : Prop :=
  ∀ n, P6087993677151304312.a n = A032798 (n + 1)

end A032798

/-! ## A032798.P1686478468433153874

`∑[A014020(2*n)²]+n`
-/

namespace A032798.P1686478468433153874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014020 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A032798.P1686478468433153874

namespace A032798

/-- `∑[A014020(2*n)²]+n` -/
def P1686478468433153874.Spec : Prop :=
  ∀ n, P1686478468433153874.a n = A032798 (n + 1)

end A032798

/-! ## A032798.P3247681173127060369

`lt[n, n*A167628(2*n)]`
-/

namespace A032798.P3247681173127060369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A167628 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A032798.P3247681173127060369

namespace A032798

/-- `lt[n, n*A167628(2*n)]` -/
def P3247681173127060369.Spec : Prop :=
  ∀ n, (P3247681173127060369.a n : ℤ) = A032798 (n + 1)

end A032798

/-! ## A032798.P6333556890191697694

`eq[n*A014022(2*n), A014022(2*n)]`
-/

namespace A032798.P6333556890191697694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A014022 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014022 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032798.P6333556890191697694

namespace A032798

/-- `eq[n*A014022(2*n), A014022(2*n)]` -/
def P6333556890191697694.Spec : Prop :=
  ∀ n, (P6333556890191697694.a n : ℤ) = A032798 (n + 1)

end A032798

/-! ## A032798.P4531788134471653194

`eq[n*A014035(2*n), A014035(2*n)]`
-/

namespace A032798.P4531788134471653194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A014035 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014035 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A032798.P4531788134471653194

namespace A032798

/-- `eq[n*A014035(2*n), A014035(2*n)]` -/
def P4531788134471653194.Spec : Prop :=
  ∀ n, (P4531788134471653194.a n : ℤ) = A032798 (n + 1)

end A032798

/-! ## A032798.P14481111355645040647

`A004525(A314680(n)+1)-n`
-/

namespace A032798.P14481111355645040647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A314680 n + 1).toNat - (n : ℤ)

end

end A032798.P14481111355645040647

namespace A032798

/-- `A004525(A314680(n)+1)-n` -/
def P14481111355645040647.Spec : Prop :=
  ∀ n, P14481111355645040647.a n = A032798 (n + 1)

end A032798

/-! ## A032798.P10321283784755751508

`A008621(A313514(n))`
-/

namespace A032798.P10321283784755751508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A313514 n).toNat

end

end A032798.P10321283784755751508

namespace A032798

/-- `A008621(A313514(n))` -/
def P10321283784755751508.Spec : Prop :=
  ∀ n, P10321283784755751508.a n = A032798 (n + 1)

end A032798

/-! ## A032798.P13794173112977051864

`A059169(A315186(n+1))`
-/

namespace A032798.P13794173112977051864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059169 (A315186 (n + 1)).toNat

end

end A032798.P13794173112977051864

namespace A032798

/-- `A059169(A315186(n+1))` -/
def P13794173112977051864.Spec : Prop :=
  ∀ n, P13794173112977051864.a n = A032798 (n + 1)

end A032798

/-! ## A032798.P5788385434995312163

`A344420(A269100(n))`
-/

namespace A032798.P5788385434995312163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344420 (A269100 n).toNat

end

end A032798.P5788385434995312163

namespace A032798

/-- `A344420(A269100(n))` -/
def P5788385434995312163.Spec : Prop :=
  ∀ n, P5788385434995312163.a n = A032798 (n + 1)

end A032798

/-!
# A032799: Numbers k such that k equals the sum of its digits raised to the consecutive powers (1,2,3,...).

The programs for A032799, there is no canonical definition to state claims against.
-/

/-! ## A032799.P5301859324492789088

`eq[n, A389091(n)]`
-/

namespace A032799.P5301859324492789088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389091 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A032799.P5301859324492789088

/-! ## A032799.P13635246615988546875

`A208130(a(n-2)+2)` with `a(0)=0, a(1)=1`
-/

namespace A032799.P13635246615988546875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A208130 (a (n - 2) + 2).toNat

end

end A032799.P13635246615988546875

/-! ## A032799.P15392730938729921260

`∩[A061862(n+1), A134933(n+1)-1]`
-/

namespace A032799.P15392730938729921260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061862 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134933 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032799.P15392730938729921260

/-! ## A032799.P7049665970893421799

`∩[A134703(n+1), A134933(n+1)-1]`
-/

namespace A032799.P7049665970893421799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134703 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134933 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A032799.P7049665970893421799

/-! ## A032799.P2217742376884541471

`A087051(n)%A026351(A095038(n+1))`
-/

namespace A032799.P2217742376884541471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087051 n) (A026351 (A095038 (n + 1)).toNat)

end

end A032799.P2217742376884541471

