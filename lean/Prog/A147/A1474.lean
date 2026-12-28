import SequenceMachineLib.Basic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C030
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B004.C003
import Seq.B006.C000
import Seq.B006.C001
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

/-!
# A147400: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1000-1110-0111-0001 pattern in any orientation.

The programs for A147400, there is no canonical definition to state claims against.
-/

/-! ## A147400.P17671390641310872972

`A147402(2*n+3)`
-/

namespace A147400.P17671390641310872972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147402 (2 * n + 3)

end

end A147400.P17671390641310872972

/-!
# A147401: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1000-1110-0111-0001 pattern in any orientation.

The programs for A147401, there is no canonical definition to state claims against.
-/

/-! ## A147401.P7994122360185049456

`A224698(A369765(n))`
-/

namespace A147401.P7994122360185049456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224698 (A369765 n).toNat

end

end A147401.P7994122360185049456

/-! ## A147401.P10735751139758065646

`A342515(A127193(n+1))`
-/

namespace A147401.P10735751139758065646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342515 (A127193 (n + 1)).toNat

end

end A147401.P10735751139758065646

/-! ## A147401.P11689812959553998709

`A352241(A147357(n+1))`
-/

namespace A147401.P11689812959553998709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352241 (A147357 (n + 1)).toNat

end

end A147401.P11689812959553998709

/-! ## A147401.P3558769293640281927

`A196879(n)+A111660(A127193(n+1))`
-/

namespace A147401.P3558769293640281927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196879 n + A111660 (A127193 (n + 1)).toNat

end

end A147401.P3558769293640281927

/-!
# A147402: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1000-1110-0111-0001 pattern in any orientation.

The programs for A147402, there is no canonical definition to state claims against.
-/

/-! ## A147402.P301211066196485304

`A147400(∑[char[2*(char[1]+n)]])`
-/

namespace A147402.P301211066196485304
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((if ∃ j, f3 j = n then 1 else 0) + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147400 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A147402.P301211066196485304

/-!
# A147403: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1110-0111-0001 pattern in any orientation.

The programs for A147403, there is no canonical definition to state claims against.
-/

/-! ## A147403.P12948961642273484040

`A120841(A146875(n+1))`
-/

namespace A147403.P12948961642273484040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120841 (A146875 (n + 1)).toNat

end

end A147403.P12948961642273484040

/-!
# A147405: Number of n X n binary arrays with all ones connected only in a 1001-1001-1111 pattern in any orientation.

The programs for A147405, there is no canonical definition to state claims against.
-/

/-! ## A147405.P11010089606736008069

`A147407(2*n+3)`
-/

namespace A147405.P11010089606736008069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147407 (2 * n + 3)

end

end A147405.P11010089606736008069

/-! ## A147405.P1577141772419379519

`A300784(A337492(n))`
-/

namespace A147405.P1577141772419379519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300784 (A337492 n).toNat

end

end A147405.P1577141772419379519

/-!
# A147408: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1001-1001-1111 pattern in any orientation.

The programs for A147408, there is no canonical definition to state claims against.
-/

/-! ## A147408.P17713387966706690093

`A147410(2*n+3)`
-/

namespace A147408.P17713387966706690093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147410 (2 * n + 3)

end

end A147408.P17713387966706690093

/-! ## A147408.P5727595429319605955

`A084616(A068042(n+1))`
-/

namespace A147408.P5727595429319605955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084616 (A068042 (n + 1)).toNat

end

end A147408.P5727595429319605955

/-! ## A147408.P7139633041508662805

`A093413(A146928(n+1))`
-/

namespace A147408.P7139633041508662805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093413 (A146928 (n + 1)).toNat

end

end A147408.P7139633041508662805

/-! ## A147408.P9999654661955807871

`A138609(A146175(n+2))`
-/

namespace A147408.P9999654661955807871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138609 (A146175 (n + 2)).toNat

end

end A147408.P9999654661955807871

/-! ## A147408.P6946772438009336610

`A196546(A146598(n+2))`
-/

namespace A147408.P6946772438009336610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196546 (A146598 (n + 2)).toNat

end

end A147408.P6946772438009336610

/-!
# A147409: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1001-1001-1111 pattern in any orientation.

The programs for A147409, there is no canonical definition to state claims against.
-/

/-! ## A147409.P17032810601640924215

`A213257(A147456(n+1))`
-/

namespace A147409.P17032810601640924215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213257 (A147456 (n + 1)).toNat

end

end A147409.P17032810601640924215

/-!
# A147411: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1001-1001-1111 pattern in any orientation.

The programs for A147411, there is no canonical definition to state claims against.
-/

/-! ## A147411.P6164554177087932510

`A105356(A146931(n+1))`
-/

namespace A147411.P6164554177087932510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105356 (A146931 (n + 1)).toNat

end

end A147411.P6164554177087932510

/-! ## A147411.P12319687590944053390

`or(A146590(n+1), A290456(A146590(n+1)))`
-/

namespace A147411.P12319687590944053390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146590 (n + 1)) (A290456 (A146590 (n + 1)).toNat)

end

end A147411.P12319687590944053390

/-! ## A147411.P1064392403080041283

`2*or(A162343(A146927(n+1)), A275934(n))-1`
-/

namespace A147411.P1064392403080041283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.lor (A162343 (A146927 (n + 1)).toNat) (A275934 n) - 1

end

end A147411.P1064392403080041283

/-! ## A147411.P3509695918689050038

`2*or(A162343(A146927(n+1)), A226621(n+1))-1`
-/

namespace A147411.P3509695918689050038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.lor (A162343 (A146927 (n + 1)).toNat) (A226621 (n + 1)) - 1

end

end A147411.P3509695918689050038

/-! ## A147411.P8637219466268399665

`2*or(A162343(A146927(n+1)), A352361(n+4))-1`
-/

namespace A147411.P8637219466268399665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.lor (A162343 (A146927 (n + 1)).toNat) (A352361 (n + 4)) - 1

end

end A147411.P8637219466268399665

/-!
# A147413: Number of n X n binary arrays with all ones connected only in a 1001-1111-0110 pattern in any orientation.

The programs for A147413, there is no canonical definition to state claims against.
-/

/-! ## A147413.P16259363215878271101

`A147415(2*n+3)`
-/

namespace A147413.P16259363215878271101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147415 (2 * n + 3)

end

end A147413.P16259363215878271101

/-!
# A147415: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1001-1111-0110 pattern in any orientation.

The programs for A147415, there is no canonical definition to state claims against.
-/

/-! ## A147415.P6503559765149352222

`A191607(A361701(n))`
-/

namespace A147415.P6503559765149352222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191607 (A361701 n).toNat

end

end A147415.P6503559765149352222

/-! ## A147415.P13787577560887384510

`A067032(A069905(n)!)`
-/

namespace A147415.P13787577560887384510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067032 (Nat.factorial (A069905 n).toNat)

end

end A147415.P13787577560887384510

/-! ## A147415.P130739049653662759

`A052494(A042765(n+1))`
-/

namespace A147415.P130739049653662759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052494 (A042765 (n + 1)).toNat

end

end A147415.P130739049653662759

/-! ## A147415.P4944975184642227136

`A364665(A147458(n+1))`
-/

namespace A147415.P4944975184642227136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364665 (A147458 (n + 1)).toNat

end

end A147415.P4944975184642227136

/-! ## A147415.P4918531030319061484

`A134564(A000927(n+2))`
-/

namespace A147415.P4918531030319061484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134564 (A000927 (n + 2)).toNat

end

end A147415.P4918531030319061484

/-!
# A147416: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1001-1111-0110 pattern in any orientation.

The programs for A147416, there is no canonical definition to state claims against.
-/

/-! ## A147416.P14924366231818229419

`A147418(2*n+3)`
-/

namespace A147416.P14924366231818229419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147418 (2 * n + 3)

end

end A147416.P14924366231818229419

/-! ## A147416.P1500817700345921188

`A163123(A147395(n+1))+A147356(n+1)`
-/

namespace A147416.P1500817700345921188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163123 (A147395 (n + 1)).toNat + A147356 (n + 1)

end

end A147416.P1500817700345921188

/-!
# A147417: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1001-1111-0110 pattern in any orientation.

The programs for A147417, there is no canonical definition to state claims against.
-/

/-! ## A147417.P9207984612004962645

`A158366(A147357(n+1))`
-/

namespace A147417.P9207984612004962645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158366 (A147357 (n + 1)).toNat

end

end A147417.P9207984612004962645

/-! ## A147417.P11656165431513806557

`A294748(A146417(n+1))+A147357(n+1)-A146718(n+1)`
-/

namespace A147417.P11656165431513806557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294748 (A146417 (n + 1)).toNat + A147357 (n + 1) - A146718 (n + 1)

end

end A147417.P11656165431513806557

/-!
# A147419: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1001-1111-0110 pattern in any orientation.

The programs for A147419, there is no canonical definition to state claims against.
-/

/-! ## A147419.P16325737730900840476

`A343886(A007661(n))`
-/

namespace A147419.P16325737730900840476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343886 (A007661 n).toNat

end

end A147419.P16325737730900840476

/-! ## A147419.P2359220670194169658

`A157477(A229885(n))`
-/

namespace A147419.P2359220670194169658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157477 (A229885 n).toNat

end

end A147419.P2359220670194169658

/-! ## A147419.P5261826141104532235

`A295084(A099962(n))`
-/

namespace A147419.P5261826141104532235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295084 (A099962 n).toNat

end

end A147419.P5261826141104532235

/-! ## A147419.P3295516672532148039

`A403276(A100136(n))`
-/

namespace A147419.P3295516672532148039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403276 (A100136 n).toNat

end

end A147419.P3295516672532148039

/-! ## A147419.P15621146059508343247

`A346130(A351754(n))`
-/

namespace A147419.P15621146059508343247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346130 (A351754 n).toNat

end

end A147419.P15621146059508343247

/-!
# A147421: Number of n X n binary arrays with all ones connected only in a 10101-11111 pattern in any orientation.

The programs for A147421, there is no canonical definition to state claims against.
-/

/-! ## A147421.P3778286759348828611

`A147423(2*(n+2))`
-/

namespace A147421.P3778286759348828611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147423 (2 * (n + 2))

end

end A147421.P3778286759348828611

/-!
# A147423: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 10101-11111 pattern in any orientation.

The programs for A147423, there is no canonical definition to state claims against.
-/

/-! ## A147423.P3919928993451035918

`A340085(A001654(n)+7)`
-/

namespace A147423.P3919928993451035918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340085 (A001654 n + 7).toNat

end

end A147423.P3919928993451035918

/-!
# A147424: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 10101-11111 pattern in any orientation.

The programs for A147424, there is no canonical definition to state claims against.
-/

/-! ## A147424.P15321928473964668630

`or(A147492(n+1), A147495(A081408(n)))`
-/

namespace A147424.P15321928473964668630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147492 (n + 1)) (A147495 (A081408 n).toNat)

end

end A147424.P15321928473964668630

/-! ## A147424.P12473436106107694644

`or(A147433(A147393(n+1)), A147492(n+1))`
-/

namespace A147424.P12473436106107694644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147433 (A147393 (n + 1)).toNat) (A147492 (n + 1))

end

end A147424.P12473436106107694644

/-!
# A147425: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 10101-11111 pattern in any orientation.

The programs for A147425, there is no canonical definition to state claims against.
-/

/-! ## A147425.P5348353139763094029

`A210524(A147087(n+1))`
-/

namespace A147425.P5348353139763094029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210524 (A147087 (n + 1)).toNat

end

end A147425.P5348353139763094029

/-! ## A147425.P13837739562094217903

`(A273190(A174613(n)+7)+A147087(n+1))/2`
-/

namespace A147425.P13837739562094217903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A273190 (A174613 n + 7).toNat + A147087 (n + 1) : ℚ) / 2

end

end A147425.P13837739562094217903

/-! ## A147425.P7955686647641638557

`(A239931(A363124(n)^A054896(n))+A147087(n+1))/2`
-/

namespace A147425.P7955686647641638557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239931 (SequenceMachineLib.roundAway ((A363124 n : ℚ) ^ (A054896 n : ℤ))).toNat + A147087 (n + 1) : ℚ) / 2

end

end A147425.P7955686647641638557

/-!
# A147426: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 10101-11111 pattern in any orientation.

The programs for A147426, there is no canonical definition to state claims against.
-/

/-! ## A147426.P18200939583743940763

`A105033(A147511(n+1))`
-/

namespace A147426.P18200939583743940763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105033 (A147511 (n + 1)).toNat

end

end A147426.P18200939583743940763

/-! ## A147426.P3861538069693003834

`A227763(A147191(n+1))`
-/

namespace A147426.P3861538069693003834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227763 (A147191 (n + 1)).toNat

end

end A147426.P3861538069693003834

/-! ## A147426.P10218506188132815414

`or(A147448(A147448(n+2)), A147495(n+1))`
-/

namespace A147426.P10218506188132815414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147448 (A147448 (n + 2)).toNat) (A147495 (n + 1))

end

end A147426.P10218506188132815414

/-!
# A147427: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 10101-11111 pattern in any orientation.

The programs for A147427, there is no canonical definition to state claims against.
-/

/-! ## A147427.P3642360520559372006

`A382951(A226310(n+1))`
-/

namespace A147427.P3642360520559372006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382951 (A226310 (n + 1)).toNat

end

end A147427.P3642360520559372006

/-! ## A147427.P17933368938889058052

`A020986(A202274(n+1)*A335548(n))`
-/

namespace A147427.P17933368938889058052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020986 (A202274 (n + 1) * A335548 n).toNat

end

end A147427.P17933368938889058052

/-!
# A147428: Number of n X n binary arrays with all ones connected only in a 1010-1111-0101 pattern in any orientation.

The programs for A147428, there is no canonical definition to state claims against.
-/

/-! ## A147428.P9419743305527023141

`A147430(2*n+3)`
-/

namespace A147428.P9419743305527023141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147430 (2 * n + 3)

end

end A147428.P9419743305527023141

/-!
# A147429: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1010-1111-0101 pattern in any orientation.

The programs for A147429, there is no canonical definition to state claims against.
-/

/-! ## A147429.P1680041127648366581

`A143453(∑[floor(val(2^n, 8)^n/2)])`
-/

namespace A147429.P1680041127648366581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.valuation (2 ^ n) 8 ^ n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143453 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A147429.P1680041127648366581

/-! ## A147429.P11378216204414022321

`or(1, A081753(A186247(n)))`
-/

namespace A147429.P11378216204414022321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A081753 (A186247 n).toNat)

end

end A147429.P11378216204414022321

/-! ## A147429.P5517599305920745715

`or(1, Δ[A025460(A165545(n))])`
-/

namespace A147429.P5517599305920745715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 (A165545 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (n + 1) - f1 n)

end

end A147429.P5517599305920745715

/-! ## A147429.P10497124205052265708

`A091564(6*A124482(n+1))`
-/

namespace A147429.P10497124205052265708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091564 (6 * A124482 (n + 1)).toNat

end

end A147429.P10497124205052265708

/-! ## A147429.P13683667147891342174

`A215818(C(n, A024791(n+1)))`
-/

namespace A147429.P13683667147891342174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215818 (Nat.choose n (A024791 (n + 1)).toNat)

end

end A147429.P13683667147891342174

/-!
# A147430: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1010-1111-0101 pattern in any orientation.

The programs for A147430, there is no canonical definition to state claims against.
-/

/-! ## A147430.P9436714495946577401

`A327130(A147510(n+1))+A147499(n+1)`
-/

namespace A147430.P9436714495946577401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327130 (A147510 (n + 1)).toNat + A147499 (n + 1)

end

end A147430.P9436714495946577401

/-!
# A147431: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1010-1111-0101 pattern in any orientation.

The programs for A147431, there is no canonical definition to state claims against.
-/

/-! ## A147431.P10542390196597479346

`A147433(2*n+3)`
-/

namespace A147431.P10542390196597479346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147433 (2 * n + 3)

end

end A147431.P10542390196597479346

/-! ## A147431.P3708754245820328970

`A156724(A238426(n))`
-/

namespace A147431.P3708754245820328970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156724 (A238426 n).toNat

end

end A147431.P3708754245820328970

/-! ## A147431.P12828613075116681236

`A169787(A393247(n))`
-/

namespace A147431.P12828613075116681236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169787 (A393247 n).toNat

end

end A147431.P12828613075116681236

/-! ## A147431.P130463610211994721

`A370632(A350249(n))`
-/

namespace A147431.P130463610211994721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370632 (A350249 n).toNat

end

end A147431.P130463610211994721

/-! ## A147431.P3384193048045226958

`A084827(A369525(n+1))`
-/

namespace A147431.P3384193048045226958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084827 (A369525 (n + 1)).toNat

end

end A147431.P3384193048045226958

/-!
# A147432: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1010-1111-0101 pattern in any orientation.

The programs for A147432, there is no canonical definition to state claims against.
-/

/-! ## A147432.P5683731572167371894

`A383644(A146843(n+1))`
-/

namespace A147432.P5683731572167371894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383644 (A146843 (n + 1)).toNat

end

end A147432.P5683731572167371894

/-! ## A147432.P56585308145525422

`A146369(n^A025152(n+2))`
-/

namespace A147432.P56585308145525422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146369 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A025152 (n + 2) : ℤ))).toNat

end

end A147432.P56585308145525422

/-! ## A147432.P109482619591392340

`A147372(n+1)-A269243(A147445(n+1))`
-/

namespace A147432.P109482619591392340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147372 (n + 1) - A269243 (A147445 (n + 1)).toNat

end

end A147432.P109482619591392340

/-!
# A147433: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1010-1111-0101 pattern in any orientation.

The programs for A147433, there is no canonical definition to state claims against.
-/

/-! ## A147433.P1621549930648499087

`A147431(A130779(n)+A004526(n))`
-/

namespace A147433.P1621549930648499087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147431 (A130779 n + A004526 n).toNat

end

end A147433.P1621549930648499087

/-! ## A147433.P6934023642432086583

`A147431(∏{e}[A038754(n), #])`
-/

namespace A147433.P6934023642432086583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147431 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A147433.P6934023642432086583

/-! ## A147433.P18079347538306273713

`A003004(A147120(n+1))`
-/

namespace A147433.P18079347538306273713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003004 (A147120 (n + 1)).toNat

end

end A147433.P18079347538306273713

/-! ## A147433.P5070064254044930813

`A083544(A147159(n+1))`
-/

namespace A147433.P5070064254044930813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083544 (A147159 (n + 1)).toNat

end

end A147433.P5070064254044930813

/-! ## A147433.P4500080262824156603

`A117924(A147502(n+1))`
-/

namespace A147433.P4500080262824156603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117924 (A147502 (n + 1)).toNat

end

end A147433.P4500080262824156603

/-!
# A147434: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1010-1111-0101 pattern in any orientation.

The programs for A147434, there is no canonical definition to state claims against.
-/

/-! ## A147434.P1287523032746798476

`A175857(A146590(n+1))`
-/

namespace A147434.P1287523032746798476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175857 (A146590 (n + 1)).toNat

end

end A147434.P1287523032746798476

/-! ## A147434.P17678917069088686860

`A274773(A360814(n)+A274819(n+2))`
-/

namespace A147434.P17678917069088686860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274773 (A360814 n + A274819 (n + 2)).toNat

end

end A147434.P17678917069088686860

/-! ## A147434.P8642850668364481581

`A057561(A147129(n+1))`
-/

namespace A147434.P8642850668364481581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057561 (A147129 (n + 1)).toNat

end

end A147434.P8642850668364481581

/-! ## A147434.P3548351846156590527

`A102849(A147259(n+1))`
-/

namespace A147434.P3548351846156590527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102849 (A147259 (n + 1)).toNat

end

end A147434.P3548351846156590527

/-! ## A147434.P4492492655512558323

`A135858(A146218(n+1))`
-/

namespace A147434.P4492492655512558323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135858 (A146218 (n + 1)).toNat

end

end A147434.P4492492655512558323

/-!
# A147436: Number of n X n binary arrays with all ones connected only in a 1010-1111-1010 pattern in any orientation.

The programs for A147436, there is no canonical definition to state claims against.
-/

/-! ## A147436.P4917293934691995771

`A147438(2*(n+2))`
-/

namespace A147436.P4917293934691995771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147438 (2 * (n + 2))

end

end A147436.P4917293934691995771

/-!
# A147438: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1010-1111-1010 pattern in any orientation.

The programs for A147438, there is no canonical definition to state claims against.
-/

/-! ## A147438.P12947879830347609705

`A000011(A059053(n)^A007318(n))`
-/

namespace A147438.P12947879830347609705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000011 (SequenceMachineLib.roundAway ((A059053 n : ℚ) ^ (A007318 n : ℤ))).toNat

end

end A147438.P12947879830347609705

/-!
# A147439: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1010-1111-1010 pattern in any orientation.

The programs for A147439, there is no canonical definition to state claims against.
-/

/-! ## A147439.P194655758974481339

`A147441(2*(n+2))`
-/

namespace A147439.P194655758974481339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147441 (2 * (n + 2))

end

end A147439.P194655758974481339

/-! ## A147439.P9735180502920778411

`A081399(A146834(n+1)+2)`
-/

namespace A147439.P9735180502920778411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 (A146834 (n + 1) + 2).toNat

end

end A147439.P9735180502920778411

/-! ## A147439.P973885019924700098

`A176253(A068038(n+1))`
-/

namespace A147439.P973885019924700098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176253 (A068038 (n + 1)).toNat

end

end A147439.P973885019924700098

/-! ## A147439.P17166550353027971306

`A342441(A147371(n+1))`
-/

namespace A147439.P17166550353027971306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342441 (A147371 (n + 1)).toNat

end

end A147439.P17166550353027971306

/-! ## A147439.P1759914197659047958

`A055181(A046650(n+2))`
-/

namespace A147439.P1759914197659047958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055181 (A046650 (n + 2)).toNat

end

end A147439.P1759914197659047958

/-!
# A147443: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1010-1111-1010 pattern in any orientation.

The programs for A147443, there is no canonical definition to state claims against.
-/

/-! ## A147443.P18410206440345967060

`A032570(or(1, A032350(n+1)))`
-/

namespace A147443.P18410206440345967060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032570 (Int.lor 1 (A032350 (n + 1))).toNat

end

end A147443.P18410206440345967060

/-!
# A147444: Number of n X n binary arrays with all ones connected only in a 11000-01100-00110-00011 pattern in any orientation.

The programs for A147444, there is no canonical definition to state claims against.
-/

/-! ## A147444.P13838289220115492874

`A147446(2*n+3)`
-/

namespace A147444.P13838289220115492874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147446 (2 * n + 3)

end

end A147444.P13838289220115492874

/-! ## A147444.P16136159390118262448

`A104177(A001256(n))`
-/

namespace A147444.P16136159390118262448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104177 (A001256 n).toNat

end

end A147444.P16136159390118262448

/-! ## A147444.P13279418482036614906

`A171727(A110886(n))`
-/

namespace A147444.P13279418482036614906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171727 (A110886 n).toNat

end

end A147444.P13279418482036614906

/-!
# A147446: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 11000-01100-00110-00011 pattern in any orientation.

The programs for A147446, there is no canonical definition to state claims against.
-/

/-! ## A147446.P15287491994007886385

`A032568(A147499(n+1))`
-/

namespace A147446.P15287491994007886385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032568 (A147499 (n + 1)).toNat

end

end A147446.P15287491994007886385

/-! ## A147446.P16154973708124652440

`A160325(A056457(n+1))`
-/

namespace A147446.P16154973708124652440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160325 (A056457 (n + 1)).toNat

end

end A147446.P16154973708124652440

/-! ## A147446.P5767455855785507609

`A072088(A147378(n+1))`
-/

namespace A147446.P5767455855785507609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A147378 (n + 1)).toNat

end

end A147446.P5767455855785507609

/-! ## A147446.P11356966184685277663

`A089654(A147187(n+1))`
-/

namespace A147446.P11356966184685277663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089654 (A147187 (n + 1)).toNat

end

end A147446.P11356966184685277663

/-! ## A147446.P2300597892252565966

`A097873(A147013(n+1))`
-/

namespace A147446.P2300597892252565966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097873 (A147013 (n + 1)).toNat

end

end A147446.P2300597892252565966

/-!
# A147447: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 11000-01100-00110-00011 pattern in any orientation.

The programs for A147447, there is no canonical definition to state claims against.
-/

/-! ## A147447.P12504212918336747587

`A147449(2*n+3)`
-/

namespace A147447.P12504212918336747587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147449 (2 * n + 3)

end

end A147447.P12504212918336747587

/-! ## A147447.P1455862505001133096

`A196372(A174300(n+1))`
-/

namespace A147447.P1455862505001133096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196372 (A174300 (n + 1)).toNat

end

end A147447.P1455862505001133096

/-! ## A147447.P6155571142800898320

`A130157(A275071(n+1))`
-/

namespace A147447.P6155571142800898320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130157 (A275071 (n + 1)).toNat

end

end A147447.P6155571142800898320

/-! ## A147447.P926109897421837479

`A361320(A119445(n+1))`
-/

namespace A147447.P926109897421837479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361320 (A119445 (n + 1)).toNat

end

end A147447.P926109897421837479

/-! ## A147447.P13830511174567362583

`A395633(A230509(n+1))`
-/

namespace A147447.P13830511174567362583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395633 ((A230509 (n + 1)).toNat + 11)

end

end A147447.P13830511174567362583

/-!
# A147448: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 11000-01100-00110-00011 pattern in any orientation.

The programs for A147448, there is no canonical definition to state claims against.
-/

/-! ## A147448.P8578336444445766689

`A218123(A323423(n))`
-/

namespace A147448.P8578336444445766689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218123 (A323423 n).toNat

end

end A147448.P8578336444445766689

/-! ## A147448.P14707853643132566480

`A358194(A212586(n))`
-/

namespace A147448.P14707853643132566480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358194 (A212586 n).toNat

end

end A147448.P14707853643132566480

/-! ## A147448.P14915033238741302144

`A382152(A147380(n+2))`
-/

namespace A147448.P14915033238741302144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382152 (A147380 (n + 2)).toNat

end

end A147448.P14915033238741302144

/-!
# A147449: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 11000-01100-00110-00011 pattern in any orientation.

The programs for A147449, there is no canonical definition to state claims against.
-/

/-! ## A147449.P3958645428952014611

`A232353(3*A146631(n+1))`
-/

namespace A147449.P3958645428952014611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232353 (3 * A146631 (n + 1)).toNat

end

end A147449.P3958645428952014611

/-! ## A147449.P15558808342851267864

`A118765(A147252(n+1))`
-/

namespace A147449.P15558808342851267864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118765 (A147252 (n + 1)).toNat

end

end A147449.P15558808342851267864

/-! ## A147449.P13964014091804711950

`A173815(A147190(n+1))`
-/

namespace A147449.P13964014091804711950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173815 (A147190 (n + 1)).toNat

end

end A147449.P13964014091804711950

/-! ## A147449.P2497493078005744132

`A239963(A146237(n+1))`
-/

namespace A147449.P2497493078005744132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239963 (A146237 (n + 1)).toNat

end

end A147449.P2497493078005744132

/-!
# A147450: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 11000-01100-00110-00011 pattern in any orientation.

The programs for A147450, there is no canonical definition to state claims against.
-/

/-! ## A147450.P1604169288532550462

`A129618(A250666(n))`
-/

namespace A147450.P1604169288532550462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129618 (A250666 n).toNat

end

end A147450.P1604169288532550462

/-! ## A147450.P12077474896644503923

`A218979(A147279(n+1))`
-/

namespace A147450.P12077474896644503923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218979 (A147279 (n + 1)).toNat

end

end A147450.P12077474896644503923

/-! ## A147450.P255676234185900528

`A274988(A127194(n+2))`
-/

namespace A147450.P255676234185900528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274988 (A127194 (n + 2)).toNat

end

end A147450.P255676234185900528

/-! ## A147450.P411574539108861576

`A038566(A268199(n)^A093347(n+4))`
-/

namespace A147450.P411574539108861576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038566 (SequenceMachineLib.roundAway ((A268199 n : ℚ) ^ (A093347 (n + 4) : ℤ))).toNat

end

end A147450.P411574539108861576

/-! ## A147450.P17145736128622382939

`A343251(A133512(n+5)^A024794(n+1))`
-/

namespace A147450.P17145736128622382939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343251 (SequenceMachineLib.roundAway ((A133512 (n + 5) : ℚ) ^ (A024794 (n + 1) : ℤ))).toNat

end

end A147450.P17145736128622382939

/-!
# A147451: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 11000-01100-00110-00011 pattern in any orientation.

The programs for A147451, there is no canonical definition to state claims against.
-/

/-! ## A147451.P6829806375737119578

`A002635(xor(A000110(n), A059841(n)))`
-/

namespace A147451.P6829806375737119578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 (Int.xor (A000110 n) (A059841 n)).toNat

end

end A147451.P6829806375737119578

/-!
# A147452: Number of n X n binary arrays with all ones connected only in a 11000-01111-11000 pattern in any orientation.

The programs for A147452, there is no canonical definition to state claims against.
-/

/-! ## A147452.P787335185895696428

`A147454(2*(n+2))`
-/

namespace A147452.P787335185895696428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147454 (2 * (n + 2))

end

end A147452.P787335185895696428

/-! ## A147452.P3305578377843528165

`A318405(A042085(n))`
-/

namespace A147452.P3305578377843528165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318405 (A042085 n).toNat

end

end A147452.P3305578377843528165

/-!
# A147453: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 11000-01111-11000 pattern in any orientation.

The programs for A147453, there is no canonical definition to state claims against.
-/

/-! ## A147453.P4204402347920815856

`A123244(A001222(n!))`
-/

namespace A147453.P4204402347920815856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123244 (A001222 (Nat.factorial n)).toNat

end

end A147453.P4204402347920815856

/-! ## A147453.P8274339669674800175

`A144269(record[A202389(n)])`
-/

namespace A147453.P8274339669674800175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144269 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A147453.P8274339669674800175

/-! ## A147453.P15968128571384192078

`A035342(floor(4^n/A060968(3^n)))`
-/

namespace A147453.P15968128571384192078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035342 ⌊(4 ^ n : ℚ) / (A060968 (3 ^ n) : ℚ)⌋.toNat

end

end A147453.P15968128571384192078

/-!
# A147455: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 11000-01111-11000 pattern in any orientation.

The programs for A147455, there is no canonical definition to state claims against.
-/

/-! ## A147455.P12576235465239019402

`A147457(2*(n+2))`
-/

namespace A147455.P12576235465239019402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147457 (2 * (n + 2))

end

end A147455.P12576235465239019402

/-! ## A147455.P895603843790485241

`A274988(A174300(n))`
-/

namespace A147455.P895603843790485241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274988 (A174300 n).toNat

end

end A147455.P895603843790485241

/-! ## A147455.P12573573212754607362

`A180493(A146184(n+1))`
-/

namespace A147455.P12573573212754607362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180493 (A146184 (n + 1)).toNat

end

end A147455.P12573573212754607362

/-! ## A147455.P423880153978305085

`A247431(A147006(n+1))`
-/

namespace A147455.P423880153978305085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247431 (A147006 (n + 1)).toNat

end

end A147455.P423880153978305085

/-! ## A147455.P9679340873484397137

`A092842(A146662(n+2))`
-/

namespace A147455.P9679340873484397137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092842 (A146662 (n + 2)).toNat

end

end A147455.P9679340873484397137

/-!
# A147458: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 11000-01111-11000 pattern in any orientation.

The programs for A147458, there is no canonical definition to state claims against.
-/

/-! ## A147458.P1669395213137756571

`A174231(A068041(n))`
-/

namespace A147458.P1669395213137756571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174231 (A068041 n).toNat

end

end A147458.P1669395213137756571

/-! ## A147458.P8441810755139203731

`A084827(A285981(n)+1)`
-/

namespace A147458.P8441810755139203731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084827 (A285981 n + 1).toNat

end

end A147458.P8441810755139203731

/-! ## A147458.P6202885840879418026

`A307032(A147158(n+2))`
-/

namespace A147458.P6202885840879418026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307032 (A147158 (n + 2)).toNat

end

end A147458.P6202885840879418026

/-! ## A147458.P18427872434354450094

`A287616(A074639(∑[C(n, 6)]))`
-/

namespace A147458.P18427872434354450094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287616 (A074639 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A147458.P18427872434354450094

/-!
# A147459: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 11000-01111-11000 pattern in any orientation.

The programs for A147459, there is no canonical definition to state claims against.
-/

/-! ## A147459.P5197546869207202786

`A334111(A287644(n+1)%A066897(n+1))`
-/

namespace A147459.P5197546869207202786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334111 (Int.tmod (A287644 (n + 1)) (A066897 (n + 1))).toNat

end

end A147459.P5197546869207202786

/-!
# A147460: Number of n X n binary arrays with all ones connected only in a 1100-1111-0011 pattern in any orientation.

The programs for A147460, there is no canonical definition to state claims against.
-/

/-! ## A147460.P2336349395281936182

`A147462(2*n+3)`
-/

namespace A147460.P2336349395281936182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147462 (2 * n + 3)

end

end A147460.P2336349395281936182

/-!
# A147461: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-1111-0011 pattern in any orientation.

The programs for A147461, there is no canonical definition to state claims against.
-/

/-! ## A147461.P11238341725540315498

`A180171(A309504(n))`
-/

namespace A147461.P11238341725540315498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180171 (A309504 n).toNat

end

end A147461.P11238341725540315498

/-! ## A147461.P7801673415357509897

`A076610(A092674(C(n, 6)+1)+1)`
-/

namespace A147461.P7801673415357509897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (A092674 (Nat.choose n 6 + 1) + 1).toNat

end

end A147461.P7801673415357509897

/-! ## A147461.P7000742310384184863

`A147414(or(xor(1, n), A147415(n+1)))`
-/

namespace A147461.P7000742310384184863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147414 (Int.lor (Nat.xor 1 n : ℤ) (A147415 (n + 1))).toNat

end

end A147461.P7000742310384184863

/-! ## A147461.P6606856382258585675

`A263109(A092986(n+1)-floor(n/5))`
-/

namespace A147461.P6606856382258585675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263109 (A092986 (n + 1) - ⌊(n : ℚ) / 5⌋).toNat

end

end A147461.P6606856382258585675

/-!
# A147462: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-1111-0011 pattern in any orientation.

The programs for A147462, there is no canonical definition to state claims against.
-/

/-! ## A147462.P13018290398977013644

`row(A007733(A147029(n+1)²))`
-/

namespace A147462.P13018290398977013644
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A007733 (A147029 (n + 1) ^ 2).toNat).toNat

end

end A147462.P13018290398977013644

/-!
# A147463: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1111-0011 pattern in any orientation.

The programs for A147463, there is no canonical definition to state claims against.
-/

/-! ## A147463.P662461142789123696

`A141472(A360811(n))`
-/

namespace A147463.P662461142789123696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141472 (A360811 n).toNat

end

end A147463.P662461142789123696

/-! ## A147463.P3515028141267980553

`A167047(A369434(n))`
-/

namespace A147463.P3515028141267980553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167047 (A369434 n).toNat

end

end A147463.P3515028141267980553

/-! ## A147463.P14032280765181702949

`A005848(A068040(n+1))`
-/

namespace A147463.P14032280765181702949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005848 (A068040 (n + 1)).toNat

end

end A147463.P14032280765181702949

/-! ## A147463.P11865193057064565245

`A105363(A216631(n+2))`
-/

namespace A147463.P11865193057064565245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105363 (A216631 (n + 2)).toNat

end

end A147463.P11865193057064565245

/-! ## A147463.P8109101245459938360

`A290966(A146928(n+2))`
-/

namespace A147463.P8109101245459938360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290966 (A146928 (n + 2)).toNat

end

end A147463.P8109101245459938360

/-!
# A147464: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-1111-0011 pattern in any orientation.

The programs for A147464, there is no canonical definition to state claims against.
-/

/-! ## A147464.P13348216658590447255

`or(A010872(A147321(n+1)), A147335(n+2))`
-/

namespace A147464.P13348216658590447255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010872 (A147321 (n + 1)).toNat) (A147335 (n + 2))

end

end A147464.P13348216658590447255

/-! ## A147464.P9892442126661785056

`or(A147501(n+1), A269245(A147432(n+1)²))`
-/

namespace A147464.P9892442126661785056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147501 (n + 1)) (A269245 (A147432 (n + 1) ^ 2).toNat)

end

end A147464.P9892442126661785056

/-! ## A147464.P14514117959590310109

`A147501(A043318(n+1))`
-/

namespace A147464.P14514117959590310109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147501 (A043318 (n + 1)).toNat

end

end A147464.P14514117959590310109

/-! ## A147464.P5336239074156765514

`A147335(A077168(n+1))`
-/

namespace A147464.P5336239074156765514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147335 (A077168 (n + 1)).toNat

end

end A147464.P5336239074156765514

/-! ## A147464.P7899003364143314037

`A097448(A147501(n+1))`
-/

namespace A147464.P7899003364143314037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097448 (A147501 (n + 1)).toNat

end

end A147464.P7899003364143314037

/-!
# A147465: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-1111-0011 pattern in any orientation.

The programs for A147465, there is no canonical definition to state claims against.
-/

/-! ## A147465.P11197804522414413744

`A330998(A146175(n+1))`
-/

namespace A147465.P11197804522414413744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330998 (A146175 (n + 1)).toNat

end

end A147465.P11197804522414413744

/-! ## A147465.P7970273746570138723

`A347498(A146923(n+1))`
-/

namespace A147465.P7970273746570138723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347498 (A146923 (n + 1)).toNat

end

end A147465.P7970273746570138723

/-! ## A147465.P10301972233620627960

`A037162(∏{p}[A251760(2*(n+1))-n, #])`
-/

namespace A147465.P10301972233620627960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251760 (2 * (n + 1)) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037162 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A147465.P10301972233620627960

/-! ## A147465.P18060766021508967014

`or(A026492(n), A316945(A374634(n)))`
-/

namespace A147465.P18060766021508967014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A026492 n) (A316945 (A374634 n).toNat)

end

end A147465.P18060766021508967014

/-! ## A147465.P10975435313353759632

`or(A047996(n), A316945(A374634(n)))`
-/

namespace A147465.P10975435313353759632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A047996 n) (A316945 (A374634 n).toNat)

end

end A147465.P10975435313353759632

/-!
# A147467: Number of n X n binary arrays with all ones connected only in a 1100-1111-0100-0100 pattern in any orientation.

The programs for A147467, there is no canonical definition to state claims against.
-/

/-! ## A147467.P6597529411522962197

`A147469(2*n+3)`
-/

namespace A147467.P6597529411522962197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147469 (2 * n + 3)

end

end A147467.P6597529411522962197

/-! ## A147467.P13423286801470367721

`A129140(A107269(n+1))`
-/

namespace A147467.P13423286801470367721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129140 (A107269 (n + 1)).toNat

end

end A147467.P13423286801470367721

/-! ## A147467.P8968111168527546460

`A146719(A091311(n+1))`
-/

namespace A147467.P8968111168527546460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146719 (A091311 (n + 1)).toNat

end

end A147467.P8968111168527546460

/-!
# A147469: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-1111-0100-0100 pattern in any orientation.

The programs for A147469, there is no canonical definition to state claims against.
-/

/-! ## A147469.P3183103210176866760

`A146719(n+5)^A003415(A214732(n))`
-/

namespace A147469.P3183103210176866760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146719 (n + 5) : ℚ) ^ (A003415 (A214732 n).toNat : ℤ)

end

end A147469.P3183103210176866760

/-! ## A147469.P10692800166284629175

`or(A130779(A206399(n)), A146719(n+5))`
-/

namespace A147469.P10692800166284629175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A130779 (A206399 n).toNat) (A146719 (n + 5))

end

end A147469.P10692800166284629175

/-!
# A147470: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1111-0100-0100 pattern in any orientation.

The programs for A147470, there is no canonical definition to state claims against.
-/

/-! ## A147470.P6348930889381590227

`A147472(2*n+3)`
-/

namespace A147470.P6348930889381590227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147472 (2 * n + 3)

end

end A147470.P6348930889381590227

/-!
# A147471: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-1111-0100-0100 pattern in any orientation.

The programs for A147471, there is no canonical definition to state claims against.
-/

/-! ## A147471.P9431907313248195229

`A032568(∑[∑[A103919(2*(n+1))]])`
-/

namespace A147471.P9431907313248195229
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103919 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032568 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A147471.P9431907313248195229

/-! ## A147471.P4414742926215780601

`A032568(A063978(n))`
-/

namespace A147471.P4414742926215780601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032568 (A063978 n).toNat

end

end A147471.P4414742926215780601

/-! ## A147471.P9463075726758983009

`A286885(A254314(n))`
-/

namespace A147471.P9463075726758983009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286885 (A254314 n).toNat

end

end A147471.P9463075726758983009

/-! ## A147471.P13144800760999343098

`A379384(A216641(n+1))`
-/

namespace A147471.P13144800760999343098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379384 (A216641 (n + 1)).toNat

end

end A147471.P13144800760999343098

/-! ## A147471.P8759526361875044496

`A178832(A369084(n+2))`
-/

namespace A147471.P8759526361875044496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178832 (A369084 (n + 2)).toNat

end

end A147471.P8759526361875044496

/-!
# A147472: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-1111-0100-0100 pattern in any orientation.

The programs for A147472, there is no canonical definition to state claims against.
-/

/-! ## A147472.P2405154783313150788

`A071912(A147195(n+1))`
-/

namespace A147472.P2405154783313150788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071912 (A147195 (n + 1)).toNat

end

end A147472.P2405154783313150788

/-! ## A147472.P2144085806430896013

`A102452(A146914(n+1))`
-/

namespace A147472.P2144085806430896013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102452 (A146914 (n + 1)).toNat

end

end A147472.P2144085806430896013

/-!
# A147473: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-1111-0100-0100 pattern in any orientation.

The programs for A147473, there is no canonical definition to state claims against.
-/

/-! ## A147473.P2227382834523052681

`A127914(A146590(n+1))`
-/

namespace A147473.P2227382834523052681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127914 (A146590 (n + 1)).toNat

end

end A147473.P2227382834523052681

/-! ## A147473.P15551732292937824884

`A132075(A147191(n+1))`
-/

namespace A147473.P15551732292937824884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132075 (A147191 (n + 1)).toNat

end

end A147473.P15551732292937824884

/-! ## A147473.P17171349197477411402

`A166015(A146662(n+1))`
-/

namespace A147473.P17171349197477411402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166015 (A146662 (n + 1)).toNat

end

end A147473.P17171349197477411402

/-! ## A147473.P6583340309215326409

`A180101(A147129(n+1))`
-/

namespace A147473.P6583340309215326409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180101 (A147129 (n + 1)).toNat

end

end A147473.P6583340309215326409

/-! ## A147473.P7984970264105883616

`A006530(A007318(A036631(n+2)))`
-/

namespace A147473.P7984970264105883616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A007318 (A036631 (n + 2)).toNat).toNat

end

end A147473.P7984970264105883616

/-!
# A147474: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-1111-0100-0100 pattern in any orientation.

The programs for A147474, there is no canonical definition to state claims against.
-/

/-! ## A147474.P2922073809415243943

`A177849(A192401(n+1))`
-/

namespace A147474.P2922073809415243943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177849 (A192401 (n + 1)).toNat

end

end A147474.P2922073809415243943

/-! ## A147474.P147681510174497925

`A364341(A325918(n+1))`
-/

namespace A147474.P147681510174497925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364341 (A325918 (n + 1)).toNat

end

end A147474.P147681510174497925

/-! ## A147474.P16627085852328001980

`A334228(A007021(n+3))`
-/

namespace A147474.P16627085852328001980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334228 (A007021 (n + 3)).toNat

end

end A147474.P16627085852328001980

/-! ## A147474.P12432733420199118357

`A049811(A049864(n)%A062516(n+1))`
-/

namespace A147474.P12432733420199118357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049811 (Int.tmod (A049864 n) (A062516 (n + 1))).toNat

end

end A147474.P12432733420199118357

/-! ## A147474.P15384855773081902707

`A384673(A398231(n)%A400404(n+1))`
-/

namespace A147474.P15384855773081902707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384673 (Int.tmod (A398231 n) (A400404 (n + 1))).toNat

end

end A147474.P15384855773081902707

/-!
# A147476: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-1111-1100 pattern in any orientation.

The programs for A147476, there is no canonical definition to state claims against.
-/

/-! ## A147476.P14398697355519871454

`A151903(lcm(A022838(n+1), A086931(n)))`
-/

namespace A147476.P14398697355519871454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151903 (Int.lcm (A022838 (n + 1)) (A086931 n))

end

end A147476.P14398697355519871454

/-!
# A147477: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1111-1100 pattern in any orientation.

The programs for A147477, there is no canonical definition to state claims against.
-/

/-! ## A147477.P1227055298547452723

`A307891(A193536(n))+A147431(n+1)`
-/

namespace A147477.P1227055298547452723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307891 (A193536 n).toNat + A147431 (n + 1)

end

end A147477.P1227055298547452723

/-! ## A147477.P14492390545191073618

`A147356(n+1)-A037824(A000108(n))`
-/

namespace A147477.P14492390545191073618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147356 (n + 1) - A037824 (A000108 n).toNat

end

end A147477.P14492390545191073618

/-! ## A147477.P14482253222280663675

`A146677(n+1)-A006983(A269369(n+1))`
-/

namespace A147477.P14482253222280663675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146677 (n + 1) - A006983 (A269369 (n + 1)).toNat

end

end A147477.P14482253222280663675

/-! ## A147477.P8987015641101956325

`A147356(n+1)-A281446(A147455(n+1))`
-/

namespace A147477.P8987015641101956325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147356 (n + 1) - A281446 (A147455 (n + 1)).toNat

end

end A147477.P8987015641101956325

/-! ## A147477.P7084605964571368939

`A307891(A193536(n))+A147433(2*(n+2))`
-/

namespace A147477.P7084605964571368939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307891 (A193536 n).toNat + A147433 (2 * (n + 2))

end

end A147477.P7084605964571368939

/-!
# A147478: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-1111-1100 pattern in any orientation.

The programs for A147478, there is no canonical definition to state claims against.
-/

/-! ## A147478.P5343736937277461317

`A072089(A146417(n+1))`
-/

namespace A147478.P5343736937277461317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072089 (A146417 (n + 1)).toNat

end

end A147478.P5343736937277461317

/-! ## A147478.P7121671571755283353

`A167904(A147372(n+1))`
-/

namespace A147478.P7121671571755283353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167904 (A147372 (n + 1)).toNat

end

end A147478.P7121671571755283353

/-! ## A147478.P12111269878954310950

`A147372(n+1)-A055641(A147445(n+1))`
-/

namespace A147478.P12111269878954310950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147372 (n + 1) - A055641 (A147445 (n + 1)).toNat

end

end A147478.P12111269878954310950

/-!
# A147481: Number of n X n binary arrays with all ones connected only in a 11011-01110-00100 pattern in any orientation.

The programs for A147481, there is no canonical definition to state claims against.
-/

/-! ## A147481.P13922606874343625453

`A147483(2*(n+2))`
-/

namespace A147481.P13922606874343625453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147483 (2 * (n + 2))

end

end A147481.P13922606874343625453

/-! ## A147481.P2784471960149021411

`A091570((2-5*(1-n))*a(n-1)+1)` with `a(0)=1`
-/

namespace A147481.P2784471960149021411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A091570 ((2 - 5 * (1 - (n : ℤ))) * a (n - 1) + 1).toNat

end

end A147481.P2784471960149021411

/-! ## A147481.P4353876201302159356

`A340678(A150594(n+1))`
-/

namespace A147481.P4353876201302159356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340678 (A150594 (n + 1)).toNat

end

end A147481.P4353876201302159356

/-!
# A147483: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 11011-01110-00100 pattern in any orientation.

The programs for A147483, there is no canonical definition to state claims against.
-/

/-! ## A147483.P14844906491265598188

`A184955(A089633(n))+A146997(n+1)`
-/

namespace A147483.P14844906491265598188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184955 (A089633 n).toNat + A146997 (n + 1)

end

end A147483.P14844906491265598188

/-! ## A147483.P6935572372515877754

`A280164(A147498(n+1))+A146997(n+1)`
-/

namespace A147483.P6935572372515877754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280164 (A147498 (n + 1)).toNat + A146997 (n + 1)

end

end A147483.P6935572372515877754

/-! ## A147483.P2473266940442317593

`A184955(A320928(n+1))+A146997(n+1)`
-/

namespace A147483.P2473266940442317593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184955 (A320928 (n + 1)).toNat + A146997 (n + 1)

end

end A147483.P2473266940442317593

/-! ## A147483.P9432053637907669636

`A184955(A261355(n+3))+A146997(n+1)`
-/

namespace A147483.P9432053637907669636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184955 (A261355 (n + 3)).toNat + A146997 (n + 1)

end

end A147483.P9432053637907669636

/-! ## A147483.P10054470825015906485

`A173992(C(A222275(n+1), A000005(n+1)))`
-/

namespace A147483.P10054470825015906485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173992 (Nat.choose (A222275 (n + 1)).toNat (A000005 (n + 1)).toNat)

end

end A147483.P10054470825015906485

/-!
# A147484: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 11011-01110-00100 pattern in any orientation.

The programs for A147484, there is no canonical definition to state claims against.
-/

/-! ## A147484.P3597692761570882741

`A147486(2*(n+2))`
-/

namespace A147484.P3597692761570882741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147486 (2 * (n + 2))

end

end A147484.P3597692761570882741

/-! ## A147484.P15536786423447309712

`A300163(A346735(n+1))`
-/

namespace A147484.P15536786423447309712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300163 (A346735 (n + 1)).toNat

end

end A147484.P15536786423447309712

/-! ## A147484.P1540370069433463832

`or(A146998(n+1), A265370(A107475(n)))`
-/

namespace A147484.P1540370069433463832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146998 (n + 1)) (A265370 (A107475 n).toNat)

end

end A147484.P1540370069433463832

/-! ## A147484.P6421684600228537214

`or(A045887(A172449(n+1)), A146998(n+1))`
-/

namespace A147484.P6421684600228537214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A045887 (A172449 (n + 1)).toNat) (A146998 (n + 1))

end

end A147484.P6421684600228537214

/-! ## A147484.P154562566645315401

`A209885(a(n-1)+1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A147484.P154562566645315401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  A209885 (a (n - 1) + 1).toNat

end

end A147484.P154562566645315401

/-!
# A147485: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 11011-01110-00100 pattern in any orientation.

The programs for A147485, there is no canonical definition to state claims against.
-/

/-! ## A147485.P10265456193930517249

`A341936(A146999(n+1))`
-/

namespace A147485.P10265456193930517249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341936 (A146999 (n + 1)).toNat

end

end A147485.P10265456193930517249

/-! ## A147485.P3267375221052653526

`A187946(A026677(n))+A146999(n+1)`
-/

namespace A147485.P3267375221052653526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187946 (A026677 n).toNat + A146999 (n + 1)

end

end A147485.P3267375221052653526

/-! ## A147485.P1088574409654794672

`xor(A146999(n+1), A185037(A261764(n)))`
-/

namespace A147485.P1088574409654794672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A146999 (n + 1)) (A185037 (A261764 n).toNat)

end

end A147485.P1088574409654794672

/-!
# A147487: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 11011-01110-00100 pattern in any orientation.

The programs for A147487, there is no canonical definition to state claims against.
-/

/-! ## A147487.P9435183296631875624

`A101906(A147458(n+2))`
-/

namespace A147487.P9435183296631875624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101906 (A147458 (n + 2)).toNat

end

end A147487.P9435183296631875624

/-! ## A147487.P4346313855905190502

`A055171(A321231(n)+A000122(n))`
-/

namespace A147487.P4346313855905190502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055171 (A321231 n + A000122 n).toNat

end

end A147487.P4346313855905190502

/-!
# A147489: Number of n X n binary arrays with all ones connected only in a 11101-10111 pattern in any orientation.

The programs for A147489, there is no canonical definition to state claims against.
-/

/-! ## A147489.P8192521044541515881

`A147491(2*n+3)`
-/

namespace A147489.P8192521044541515881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147491 (2 * n + 3)

end

end A147489.P8192521044541515881

/-! ## A147489.P16950516260045360955

`∏{d}[A144396(n+1), A147491(#)]`
-/

namespace A147489.P16950516260045360955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A147491 d

end

end A147489.P16950516260045360955

/-!
# A147490: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 11101-10111 pattern in any orientation.

The programs for A147490, there is no canonical definition to state claims against.
-/

/-! ## A147490.P16494619857367674851

`A309014(A326339(n))`
-/

namespace A147490.P16494619857367674851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309014 (A326339 n).toNat

end

end A147490.P16494619857367674851

/-! ## A147490.P9404618250535467622

`A254764(A210540(n))-2`
-/

namespace A147490.P9404618250535467622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254764 (A210540 n).toNat - 2

end

end A147490.P9404618250535467622

/-! ## A147490.P9479311000341547862

`or(1, A111660(A299437(n)))`
-/

namespace A147490.P9479311000341547862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A111660 (A299437 n).toNat)

end

end A147490.P9479311000341547862

/-! ## A147490.P9094526532795009357

`A007306(A000055(n)^A081604(n))`
-/

namespace A147490.P9094526532795009357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (SequenceMachineLib.roundAway ((A000055 n : ℚ) ^ (A081604 n : ℤ))).toNat

end

end A147490.P9094526532795009357

/-!
# A147491: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 11101-10111 pattern in any orientation.

The programs for A147491, there is no canonical definition to state claims against.
-/

/-! ## A147491.P4970318625779421708

`A382092(A147187(n+1))`
-/

namespace A147491.P4970318625779421708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382092 (A147187 (n + 1)).toNat

end

end A147491.P4970318625779421708

/-! ## A147491.P11048122289284017451

`A110566(A330626(floor(n/2)))`
-/

namespace A147491.P11048122289284017451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110566 (A330626 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A147491.P11048122289284017451

/-! ## A147491.P12744980720470664677

`A234640(∑[A165685(n+2)]!)`
-/

namespace A147491.P12744980720470664677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165685 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234640 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A147491.P12744980720470664677

/-! ## A147491.P4243023516777048326

`A158384(A265275(n)^A026816(n))`
-/

namespace A147491.P4243023516777048326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158384 (SequenceMachineLib.roundAway ((A265275 n : ℚ) ^ (A026816 n : ℤ))).toNat

end

end A147491.P4243023516777048326

/-!
# A147492: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 11101-10111 pattern in any orientation.

The programs for A147492, there is no canonical definition to state claims against.
-/

/-! ## A147492.P11562299699391980414

`A147494(2*n+3)`
-/

namespace A147492.P11562299699391980414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147494 (2 * n + 3)

end

end A147492.P11562299699391980414

/-!
# A147493: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 11101-10111 pattern in any orientation.

The programs for A147493, there is no canonical definition to state claims against.
-/

/-! ## A147493.P2194962872929960292

`A273190(A174613(n)+7)`
-/

namespace A147493.P2194962872929960292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273190 (A174613 n + 7).toNat

end

end A147493.P2194962872929960292

/-! ## A147493.P9332909449933985340

`A239931(A363124(n)^A054896(n))`
-/

namespace A147493.P9332909449933985340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239931 (SequenceMachineLib.roundAway ((A363124 n : ℚ) ^ (A054896 n : ℤ))).toNat

end

end A147493.P9332909449933985340

/-! ## A147493.P16773304700274692278

`A003056(A194805(2*n+3))-A133263(n)`
-/

namespace A147493.P16773304700274692278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A194805 (2 * n + 3)).toNat - A133263 n

end

end A147493.P16773304700274692278

/-!
# A147494: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 11101-10111 pattern in any orientation.

The programs for A147494, there is no canonical definition to state claims against.
-/

/-! ## A147494.P6138183409372574771

`A147492(gcd(A004526(n), A214916(n)))`
-/

namespace A147494.P6138183409372574771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147492 (Int.gcd (A004526 n) (A214916 n))

end

end A147494.P6138183409372574771

/-!
# A147495: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 11101-10111 pattern in any orientation.

The programs for A147495, there is no canonical definition to state claims against.
-/

/-! ## A147495.P6787687024401225932

`A102510(A060455(n))`
-/

namespace A147495.P6787687024401225932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102510 (A060455 n).toNat

end

end A147495.P6787687024401225932

/-! ## A147495.P1097396839636933900

`xor(A060455(n), A280618(A001788(n)))`
-/

namespace A147495.P1097396839636933900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A060455 n) (A280618 (A001788 n).toNat)

end

end A147495.P1097396839636933900

/-!
# A147496: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 11101-10111 pattern in any orientation.

The programs for A147496, there is no canonical definition to state claims against.
-/

/-! ## A147496.P17853637942278341447

`A245325(A360099(2*(n+2))+A000110(n))`
-/

namespace A147496.P17853637942278341447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245325 (A360099 (2 * (n + 2)) + A000110 n).toNat

end

end A147496.P17853637942278341447

/-!
# A147497: Number of n X n binary arrays with all ones connected only in a 1110-0110-0111 pattern in any orientation.

The programs for A147497, there is no canonical definition to state claims against.
-/

/-! ## A147497.P16587508241198135239

`A147499(2*n+3)`
-/

namespace A147497.P16587508241198135239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147499 (2 * n + 3)

end

end A147497.P16587508241198135239

/-!
# A147498: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1110-0110-0111 pattern in any orientation.

The programs for A147498, there is no canonical definition to state claims against.
-/

/-! ## A147498.P797594174126794317

`A337823(n+1)^A061798(A061808(n+1))`
-/

namespace A147498.P797594174126794317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337823 (n + 1) : ℚ) ^ (A061798 (A061808 (n + 1)).toNat : ℤ)

end

end A147498.P797594174126794317

/-! ## A147498.P14670589118111832951

`A061795(n+4)^A061798(A061808(n+1))`
-/

namespace A147498.P14670589118111832951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061795 (n + 4) : ℚ) ^ (A061798 (A061808 (n + 1)).toNat : ℤ)

end

end A147498.P14670589118111832951

/-!
# A147499: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1110-0110-0111 pattern in any orientation.

The programs for A147499, there is no canonical definition to state claims against.
-/

/-! ## A147499.P5520539816314743386

`A147497(∏{e}[A258439(n), #])`
-/

namespace A147499.P5520539816314743386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258439 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147497 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A147499.P5520539816314743386

/-! ## A147499.P17728543450881417338

`A082375(A146724(n+1))`
-/

namespace A147499.P17728543450881417338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082375 (A146724 (n + 1)).toNat

end

end A147499.P17728543450881417338

/-! ## A147499.P1528530782264139170

`A167047(A147037(n+1))`
-/

namespace A147499.P1528530782264139170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167047 (A147037 (n + 1)).toNat

end

end A147499.P1528530782264139170

/-! ## A147499.P13829926074224728790

`A239931(A146825(n+1))`
-/

namespace A147499.P13829926074224728790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239931 (A146825 (n + 1)).toNat

end

end A147499.P13829926074224728790

/-! ## A147499.P9474070011031351208

`A375815(A146865(n+1))`
-/

namespace A147499.P9474070011031351208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375815 (A146865 (n + 1)).toNat

end

end A147499.P9474070011031351208

