import SequenceMachineLib
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C008
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C053
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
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

/-!
# A146600: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1000-1111 pattern in any orientation.

The programs for A146600, there is no canonical definition to state claims against.
-/

/-! ## A146600.P10934795496450354534

`A122213(A373912(n))`
-/

namespace A146600.P10934795496450354534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122213 (A373912 n).toNat

end

end A146600.P10934795496450354534

/-! ## A146600.P6823563282936246357

`A167662(A146861(n+1))`
-/

namespace A146600.P6823563282936246357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167662 (A146861 (n + 1)).toNat

end

end A146600.P6823563282936246357

/-! ## A146600.P2313168289185704642

`A210524(A146616(n+1))`
-/

namespace A146600.P2313168289185704642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210524 (A146616 (n + 1)).toNat

end

end A146600.P2313168289185704642

/-! ## A146600.P16124865095428784232

`A366519(A041283(n+1))`
-/

namespace A146600.P16124865095428784232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366519 (A041283 (n + 1)).toNat

end

end A146600.P16124865095428784232

/-! ## A146600.P11900405363119300120

`A330774(A147137(n+1))`
-/

namespace A146600.P11900405363119300120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330774 (A147137 (n + 1)).toNat

end

end A146600.P11900405363119300120

/-!
# A146602: Number of n X n binary arrays with all ones connected only in a 1000-1111-0001 pattern in any orientation.

The programs for A146602, there is no canonical definition to state claims against.
-/

/-! ## A146602.P12049564606948872795

`A146604(2*n+3)`
-/

namespace A146602.P12049564606948872795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146604 (2 * n + 3)

end

end A146602.P12049564606948872795

/-!
# A146604: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1000-1111-0001 pattern in any orientation.

The programs for A146604, there is no canonical definition to state claims against.
-/

/-! ## A146604.P15338036338768198329

`A147180(n+1)+56%A000188(2^n)+1-A146857(n+1)`
-/

namespace A146604.P15338036338768198329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147180 (n + 1) + (Int.tmod 56 (A000188 (2 ^ n)) + 1) - A146857 (n + 1)

end

end A146604.P15338036338768198329

/-! ## A146604.P12648465679242511277

`A147499(n+1)+A147180(n+1)-A219931(A146367(n+1))`
-/

namespace A146604.P12648465679242511277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147499 (n + 1) + A147180 (n + 1) - A219931 (A146367 (n + 1)).toNat

end

end A146604.P12648465679242511277

/-!
# A146605: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1000-1111-0001 pattern in any orientation.

The programs for A146605, there is no canonical definition to state claims against.
-/

/-! ## A146605.P12250265125205436983

`A146607(2*n+3)`
-/

namespace A146605.P12250265125205436983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146607 (2 * n + 3)

end

end A146605.P12250265125205436983

/-! ## A146605.P7253516077127690879

`A143999(A303117(n))`
-/

namespace A146605.P7253516077127690879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143999 (A303117 n).toNat

end

end A146605.P7253516077127690879

/-! ## A146605.P5634659466991883579

`A125978(A393247(n))`
-/

namespace A146605.P5634659466991883579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125978 (A393247 n).toNat

end

end A146605.P5634659466991883579

/-! ## A146605.P4969753011327508093

`A168134(A068038(n+1))`
-/

namespace A146605.P4969753011327508093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168134 (A068038 (n + 1)).toNat

end

end A146605.P4969753011327508093

/-!
# A146606: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1000-1111-0001 pattern in any orientation.

The programs for A146606, there is no canonical definition to state claims against.
-/

/-! ## A146606.P1892931576310959212

`A285356(A147432(n+1))`
-/

namespace A146606.P1892931576310959212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285356 (A147432 (n + 1)).toNat

end

end A146606.P1892931576310959212

/-! ## A146606.P6947013769223022897

`A359077(A147464(n+1))`
-/

namespace A146606.P6947013769223022897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359077 (A147464 (n + 1)).toNat

end

end A146606.P6947013769223022897

/-! ## A146606.P9738711927438912829

`A147380(A382083(n+1))`
-/

namespace A146606.P9738711927438912829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147380 (A382083 (n + 1)).toNat

end

end A146606.P9738711927438912829

/-!
# A146607: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1000-1111-0001 pattern in any orientation.

The programs for A146607, there is no canonical definition to state claims against.
-/

/-! ## A146607.P8555975077537152527

`A125157(A147433(n+1))`
-/

namespace A146607.P8555975077537152527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125157 (A147433 (n + 1)).toNat

end

end A146607.P8555975077537152527

/-! ## A146607.P15064369416230813486

`A130499(A147167(n+1))`
-/

namespace A146607.P15064369416230813486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130499 (A147167 (n + 1)).toNat

end

end A146607.P15064369416230813486

/-! ## A146607.P15956223112955121155

`A347179(A147190(n+1))`
-/

namespace A146607.P15956223112955121155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347179 (A147190 (n + 1)).toNat

end

end A146607.P15956223112955121155

/-! ## A146607.P10122139022356506734

`A175427(A147433(n+1))+A147280(A147381(n+1))`
-/

namespace A146607.P10122139022356506734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175427 (A147433 (n + 1)).toNat + A147280 (A147381 (n + 1)).toNat

end

end A146607.P10122139022356506734

/-! ## A146607.P17720244833155046070

`A362981(A147381(n+1))+A175427(A147449(n+1))`
-/

namespace A146607.P17720244833155046070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362981 (A147381 (n + 1)).toNat + A175427 (A147449 (n + 1)).toNat

end

end A146607.P17720244833155046070

/-!
# A146608: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1111-0001 pattern in any orientation.

The programs for A146608, there is no canonical definition to state claims against.
-/

/-! ## A146608.P8281829428771627944

`A185284((4-n)²)+A100135(n)`
-/

namespace A146608.P8281829428771627944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 ((4 - (n : ℤ)) ^ 2).toNat + A100135 n

end

end A146608.P8281829428771627944

/-!
# A146610: Number of n X n binary arrays with all ones connected only in a 1000-1111-0110 pattern in any orientation.

The programs for A146610, there is no canonical definition to state claims against.
-/

/-! ## A146610.P3483299691073243307

`A146612(2*n+3)`
-/

namespace A146610.P3483299691073243307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146612 (2 * n + 3)

end

end A146610.P3483299691073243307

/-!
# A146611: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1000-1111-0110 pattern in any orientation.

The programs for A146611, there is no canonical definition to state claims against.
-/

/-! ## A146611.P11836427852380500428

`A004525(C(A167499(n), A026812(n)))`
-/

namespace A146611.P11836427852380500428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (Nat.choose (A167499 n).toNat (A026812 n).toNat)

end

end A146611.P11836427852380500428

/-! ## A146611.P752188954703981959

`A008619(C(A167499(n), A026812(n)))`
-/

namespace A146611.P752188954703981959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Nat.choose (A167499 n).toNat (A026812 n).toNat)

end

end A146611.P752188954703981959

/-!
# A146612: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1000-1111-0110 pattern in any orientation.

The programs for A146612, there is no canonical definition to state claims against.
-/

/-! ## A146612.P11348950919276056806

`A146644(A077168(n))`
-/

namespace A146612.P11348950919276056806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146644 (A077168 n).toNat

end

end A146612.P11348950919276056806

/-! ## A146612.P5073985729318776167

`A146841(A055646(n+1))`
-/

namespace A146612.P5073985729318776167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146841 (A055646 (n + 1)).toNat

end

end A146612.P5073985729318776167

/-! ## A146612.P12417009289907178895

`A059806(A146644(n+1))`
-/

namespace A146612.P12417009289907178895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059806 (A146644 (n + 1)).toNat

end

end A146612.P12417009289907178895

/-! ## A146612.P7532033279248924814

`A060653(A146841(n+1))`
-/

namespace A146612.P7532033279248924814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060653 (A146841 (n + 1)).toNat

end

end A146612.P7532033279248924814

/-! ## A146612.P17429680146951797645

`A147180(A065673(n+1))`
-/

namespace A146612.P17429680146951797645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147180 (A065673 (n + 1)).toNat

end

end A146612.P17429680146951797645

/-!
# A146613: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1000-1111-0110 pattern in any orientation.

The programs for A146613, there is no canonical definition to state claims against.
-/

/-! ## A146613.P13109288344010064740

`A146615(2*n+3)`
-/

namespace A146613.P13109288344010064740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146615 (2 * n + 3)

end

end A146613.P13109288344010064740

/-!
# A146614: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1000-1111-0110 pattern in any orientation.

The programs for A146614, there is no canonical definition to state claims against.
-/

/-! ## A146614.P1229794068425990671

`A146670(A043317(n+1))`
-/

namespace A146614.P1229794068425990671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146670 (A043317 (n + 1)).toNat

end

end A146614.P1229794068425990671

/-! ## A146614.P6123113704136328861

`A097449(A146670(n+1))`
-/

namespace A146614.P6123113704136328861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097449 (A146670 (n + 1)).toNat

end

end A146614.P6123113704136328861

/-! ## A146614.P5457167651543241106

`A117924(A146803(n+1))`
-/

namespace A146614.P5457167651543241106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117924 (A146803 (n + 1)).toNat

end

end A146614.P5457167651543241106

/-!
# A146615: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1000-1111-0110 pattern in any orientation.

The programs for A146615, there is no canonical definition to state claims against.
-/

/-! ## A146615.P6930703889501959325

`A347179(A147190(n+1))+A146671(n+1)-A147433(n+1)`
-/

namespace A146615.P6930703889501959325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347179 (A147190 (n + 1)).toNat + A146671 (n + 1) - A147433 (n + 1)

end

end A146615.P6930703889501959325

/-! ## A146615.P954872400391457395

`A347179(A147252(n+1))+A146703(n+1)-A147502(n+1)`
-/

namespace A146615.P954872400391457395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347179 (A147252 (n + 1)).toNat + A146703 (n + 1) - A147502 (n + 1)

end

end A146615.P954872400391457395

/-! ## A146615.P14343519947074390331

`A146639(A067033(n+1))`
-/

namespace A146615.P14343519947074390331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146639 (A067033 (n + 1)).toNat

end

end A146615.P14343519947074390331

/-! ## A146615.P8381990177952055367

`A072088(A146639(n+1))`
-/

namespace A146615.P8381990177952055367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A146639 (n + 1)).toNat

end

end A146615.P8381990177952055367

/-! ## A146615.P15916503420545227350

`A072089(A146671(n+1))`
-/

namespace A146615.P15916503420545227350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072089 (A146671 (n + 1)).toNat

end

end A146615.P15916503420545227350

/-!
# A146616: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1111-0110 pattern in any orientation.

The programs for A146616, there is no canonical definition to state claims against.
-/

/-! ## A146616.P13482436636982792704

`A140202(A146781(n+1))`
-/

namespace A146616.P13482436636982792704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140202 (A146781 (n + 1)).toNat

end

end A146616.P13482436636982792704

/-! ## A146616.P1790685795208918737

`A247424(A146184(n+1))`
-/

namespace A146616.P1790685795208918737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247424 (A146184 (n + 1)).toNat

end

end A146616.P1790685795208918737

/-! ## A146616.P5269901762133076579

`A352774(A058058(n+2))`
-/

namespace A146616.P5269901762133076579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352774 (A058058 (n + 2)).toNat

end

end A146616.P5269901762133076579

/-!
# A146617: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1000-1111-0110 pattern in any orientation.

The programs for A146617, there is no canonical definition to state claims against.
-/

/-! ## A146617.P6472700504385242609

`A003963(A177477(n)+A000720(n+1))`
-/

namespace A146617.P6472700504385242609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A177477 n + A000720 (n + 1)).toNat

end

end A146617.P6472700504385242609

/-! ## A146617.P5531090842167955155

`A065766(A276096(2*(n+1))+A180503(n))`
-/

namespace A146617.P5531090842167955155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065766 (A276096 (2 * (n + 1)) + A180503 n).toNat

end

end A146617.P5531090842167955155

/-! ## A146617.P6132498499034769096

`or(A106619(A124355(n+1)), A147256(n+1))`
-/

namespace A146617.P6132498499034769096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A106619 (A124355 (n + 1)).toNat) (A147256 (n + 1))

end

end A146617.P6132498499034769096

/-!
# A146618: Number of n X n binary arrays with all ones connected only in a 1001-1111 pattern in any orientation.

The programs for A146618, there is no canonical definition to state claims against.
-/

/-! ## A146618.P1103140320058508234

`A146620(2*n+3)`
-/

namespace A146618.P1103140320058508234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146620 (2 * n + 3)

end

end A146618.P1103140320058508234

/-! ## A146618.P6639849527390142808

`A177407(A015163(n))`
-/

namespace A146618.P6639849527390142808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177407 (A015163 n).toNat

end

end A146618.P6639849527390142808

/-!
# A146620: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1001-1111 pattern in any orientation.

The programs for A146620, there is no canonical definition to state claims against.
-/

/-! ## A146620.P11255112820933984118

`A274300(A297497(n)^A258709(n))`
-/

namespace A146620.P11255112820933984118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274300 (SequenceMachineLib.roundAway ((A297497 n : ℚ) ^ (A258709 n : ℤ))).toNat

end

end A146620.P11255112820933984118

/-! ## A146620.P7149335297686777492

`A283646(n)%A001316(A320950(n))`
-/

namespace A146620.P7149335297686777492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A283646 n) (A001316 (A320950 n).toNat)

end

end A146620.P7149335297686777492

/-! ## A146620.P17421402238890366557

`gcd(A114229(n+1), A229096(A307509(n)))`
-/

namespace A146620.P17421402238890366557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114229 (n + 1)) (A229096 (A307509 n).toNat)

end

end A146620.P17421402238890366557

/-! ## A146620.P17237639234278569678

`A123326(gcd(A123409(n+1), A215489(n+1)))`
-/

namespace A146620.P17237639234278569678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123326 (Int.gcd (A123409 (n + 1)) (A215489 (n + 1)))

end

end A146620.P17237639234278569678

/-!
# A146621: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1001-1111 pattern in any orientation.

The programs for A146621, there is no canonical definition to state claims against.
-/

/-! ## A146621.P789686774596577076

`A146623(2*n+3)`
-/

namespace A146621.P789686774596577076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146623 (2 * n + 3)

end

end A146621.P789686774596577076

/-!
# A146622: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1001-1111 pattern in any orientation.

The programs for A146622, there is no canonical definition to state claims against.
-/

/-! ## A146622.P11489593152886926710

`A178832(A054172(n))`
-/

namespace A146622.P11489593152886926710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178832 (A054172 n).toNat

end

end A146622.P11489593152886926710

/-! ## A146622.P14700089248195615347

`A156724(A401606(n))`
-/

namespace A146622.P14700089248195615347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156724 (A401606 n).toNat

end

end A146622.P14700089248195615347

/-! ## A146622.P18062412272277065616

`A328518(A308989(n+1))`
-/

namespace A146622.P18062412272277065616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328518 (A308989 (n + 1)).toNat

end

end A146622.P18062412272277065616

/-! ## A146622.P16136918383424882379

`A342515(A342129(n)+A146638(n+1))`
-/

namespace A146622.P16136918383424882379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342515 (A342129 n + A146638 (n + 1)).toNat

end

end A146622.P16136918383424882379

/-!
# A146624: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1001-1111 pattern in any orientation.

The programs for A146624, there is no canonical definition to state claims against.
-/

/-! ## A146624.P14822506762917592989

`A262882(A147089(n+2))`
-/

namespace A146624.P14822506762917592989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262882 (A147089 (n + 2)).toNat

end

end A146624.P14822506762917592989

/-! ## A146624.P706029487048566

`A115379(A115178(n*A139352(n)))`
-/

namespace A146624.P706029487048566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115379 (A115178 ((n : ℤ) * A139352 n).toNat).toNat

end

end A146624.P706029487048566

/-!
# A146625: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1001-1111 pattern in any orientation.

The programs for A146625, there is no canonical definition to state claims against.
-/

/-! ## A146625.P15815602236430877385

`A347358(A036375(n))-A070787(n+1)`
-/

namespace A146625.P15815602236430877385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347358 (A036375 n).toNat - A070787 (n + 1)

end

end A146625.P15815602236430877385

/-!
# A146626: Number of n X n binary arrays with all ones connected only in a 1010-1111-0010 pattern in any orientation.

The programs for A146626, there is no canonical definition to state claims against.
-/

/-! ## A146626.P18413422298337588763

`A146628(2*n+3)`
-/

namespace A146626.P18413422298337588763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146628 (2 * n + 3)

end

end A146626.P18413422298337588763

/-!
# A146627: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1010-1111-0010 pattern in any orientation.

The programs for A146627, there is no canonical definition to state claims against.
-/

/-! ## A146627.P2969935193311602581

`A146635(n+1)%p?[floor(n^3/3)]`
-/

namespace A146627.P2969935193311602581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 3 : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146635 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A146627.P2969935193311602581

/-! ## A146627.P12658222525561886559

`A146635(∑[A213217(n)])`
-/

namespace A146627.P12658222525561886559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146635 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146627.P12658222525561886559

/-! ## A146627.P2516924604090841147

`A004151(A146635(n+1))`
-/

namespace A146627.P2516924604090841147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (A146635 (n + 1)).toNat

end

end A146627.P2516924604090841147

/-!
# A146628: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1010-1111-0010 pattern in any orientation.

The programs for A146628, there is no canonical definition to state claims against.
-/

/-! ## A146628.P13528733091405873512

`A146636(A077168(n))`
-/

namespace A146628.P13528733091405873512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146636 (A077168 n).toNat

end

end A146628.P13528733091405873512

/-! ## A146628.P11713014432500780652

`A032742(3*A146636(n+1))`
-/

namespace A146628.P11713014432500780652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (3 * A146636 (n + 1)).toNat

end

end A146628.P11713014432500780652

/-!
# A146629: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1010-1111-0010 pattern in any orientation.

The programs for A146629, there is no canonical definition to state claims against.
-/

/-! ## A146629.P11252746064389421055

`A146631(2*n+3)`
-/

namespace A146629.P11252746064389421055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146631 (2 * n + 3)

end

end A146629.P11252746064389421055

/-!
# A146630: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1010-1111-0010 pattern in any orientation.

The programs for A146630, there is no canonical definition to state claims against.
-/

/-! ## A146630.P8653169677551668383

`A146710(n+1)-A185035(A185035(n))`
-/

namespace A146630.P8653169677551668383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146710 (n + 1) - A185035 (A185035 n).toNat

end

end A146630.P8653169677551668383

/-! ## A146630.P1172925437941235929

`A146710(A043317(n+1))`
-/

namespace A146630.P1172925437941235929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146710 (A043317 (n + 1)).toNat

end

end A146630.P1172925437941235929

/-! ## A146630.P14480137369547500482

`A089867(A146638(n+1))`
-/

namespace A146630.P14480137369547500482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (A146638 (n + 1)).toNat

end

end A146630.P14480137369547500482

/-! ## A146630.P12136654977714333189

`A097449(A146710(n+1))`
-/

namespace A146630.P12136654977714333189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097449 (A146710 (n + 1)).toNat

end

end A146630.P12136654977714333189

/-! ## A146630.P5135747405950558473

`A345965(A147458(n+1))`
-/

namespace A146630.P5135747405950558473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345965 (A147458 (n + 1)).toNat

end

end A146630.P5135747405950558473

/-!
# A146631: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1010-1111-0010 pattern in any orientation.

The programs for A146631, there is no canonical definition to state claims against.
-/

/-! ## A146631.P3668968055304249470

`A146836(n+1)+A146852(n+1)%A356903(A146607(n+1))`
-/

namespace A146631.P3668968055304249470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146836 (n + 1) + Int.tmod (A146852 (n + 1)) (A356903 (A146607 (n + 1)).toNat)

end

end A146631.P3668968055304249470

/-! ## A146631.P9418272026068574723

`A146804(A067033(n+1))`
-/

namespace A146631.P9418272026068574723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146804 (A067033 (n + 1)).toNat

end

end A146631.P9418272026068574723

/-! ## A146631.P2607551673408952520

`A072089(A146410(n+1))`
-/

namespace A146631.P2607551673408952520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072089 (A146410 (n + 1)).toNat

end

end A146631.P2607551673408952520

/-! ## A146631.P5398299226375294742

`A147056(A076084(n+1))`
-/

namespace A146631.P5398299226375294742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147056 (A076084 (n + 1)).toNat

end

end A146631.P5398299226375294742

/-! ## A146631.P3541820979517783984

`A089230(A147152(n+1))`
-/

namespace A146631.P3541820979517783984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089230 (A147152 (n + 1)).toNat

end

end A146631.P3541820979517783984

/-!
# A146632: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1010-1111-0010 pattern in any orientation.

The programs for A146632, there is no canonical definition to state claims against.
-/

/-! ## A146632.P4859171607804136708

`A130011(A146457(n+1))`
-/

namespace A146632.P4859171607804136708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130011 (A146457 (n + 1)).toNat

end

end A146632.P4859171607804136708

/-! ## A146632.P7117551454365179737

`A193592(or(A020079(n), A037952(n)))`
-/

namespace A146632.P7117551454365179737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (Int.lor (A020079 n) (A037952 n)).toNat

end

end A146632.P7117551454365179737

/-! ## A146632.P4593882831008694054

`A196186(A019500(n))`
-/

namespace A146632.P4593882831008694054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196186 (A019500 n).toNat

end

end A146632.P4593882831008694054

/-! ## A146632.P11037742697705873836

`A071854(A148169(n))`
-/

namespace A146632.P11037742697705873836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071854 (A148169 n).toNat

end

end A146632.P11037742697705873836

/-! ## A146632.P17423280880498741066

`A106285(A229885(n))`
-/

namespace A146632.P17423280880498741066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106285 (A229885 n).toNat

end

end A146632.P17423280880498741066

/-!
# A146633: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1010-1111-0010 pattern in any orientation.

The programs for A146633, there is no canonical definition to state claims against.
-/

/-! ## A146633.P2784578226083374095

`2*A201909(A123014(n))-1`
-/

namespace A146633.P2784578226083374095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A201909 (A123014 n).toNat - 1

end

end A146633.P2784578226083374095

/-! ## A146633.P17636924738896518634

`A123621(4*A146380(n+1))`
-/

namespace A146633.P17636924738896518634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123621 (4 * A146380 (n + 1)).toNat

end

end A146633.P17636924738896518634

/-! ## A146633.P12730887837498492248

`A028234(or(A000088(n), A224977(n)))`
-/

namespace A146633.P12730887837498492248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (Int.lor (A000088 n) (A224977 n)).toNat

end

end A146633.P12730887837498492248

/-!
# A146634: Number of n X n binary arrays with all ones connected only in a 1010-1111-0100 pattern in any orientation.

The programs for A146634, there is no canonical definition to state claims against.
-/

/-! ## A146634.P15152533514492677504

`A146636(2*n+3)`
-/

namespace A146634.P15152533514492677504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146636 (2 * n + 3)

end

end A146634.P15152533514492677504

/-!
# A146635: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1010-1111-0100 pattern in any orientation.

The programs for A146635, there is no canonical definition to state claims against.
-/

/-! ## A146635.P17954710613636053846

`or(A146627(n+1), A353390(A353390(n)))`
-/

namespace A146635.P17954710613636053846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146627 (n + 1)) (A353390 (A353390 n).toNat)

end

end A146635.P17954710613636053846

/-!
# A146636: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1010-1111-0100 pattern in any orientation.

The programs for A146636, there is no canonical definition to state claims against.
-/

/-! ## A146636.P5354057945392576221

`A146634(round(sqrt(floor(n/2)²+1)))`
-/

namespace A146636.P5354057945392576221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146634 (SequenceMachineLib.roundAway (Real.sqrt (⌊(n : ℚ) / 2⌋ ^ 2 + 1 : ℝ))).toNat

end

end A146636.P5354057945392576221

/-!
# A146637: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1010-1111-0100 pattern in any orientation.

The programs for A146637, there is no canonical definition to state claims against.
-/

/-! ## A146637.P1322295668577113088

`A146639(2*n+3)`
-/

namespace A146637.P1322295668577113088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146639 (2 * n + 3)

end

end A146637.P1322295668577113088

/-!
# A146638: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1010-1111-0100 pattern in any orientation.

The programs for A146638, there is no canonical definition to state claims against.
-/

/-! ## A146638.P8763765041615627112

`A146630(n+1)-A373128(n+1)%A061827(n+1)`
-/

namespace A146638.P8763765041615627112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146630 (n + 1) - Int.tmod (A373128 (n + 1)) (A061827 (n + 1))

end

end A146638.P8763765041615627112

/-! ## A146638.P5038797111943834460

`A089867(A146630(n+1))`
-/

namespace A146638.P5038797111943834460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (A146630 (n + 1)).toNat

end

end A146638.P5038797111943834460

/-! ## A146638.P1706093945942561905

`A089868(A146710(n+1))`
-/

namespace A146638.P1706093945942561905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089868 (A146710 (n + 1)).toNat

end

end A146638.P1706093945942561905

/-! ## A146638.P5727652690293005867

`A210524(A146803(n+1))`
-/

namespace A146638.P5727652690293005867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210524 (A146803 (n + 1)).toNat

end

end A146638.P5727652690293005867

/-! ## A146638.P6959095491429983208

`A071854(A398786(n+1))`
-/

namespace A146638.P6959095491429983208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071854 (A398786 (n + 1)).toNat

end

end A146638.P6959095491429983208

/-!
# A146639: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1010-1111-0100 pattern in any orientation.

The programs for A146639, there is no canonical definition to state claims against.
-/

/-! ## A146639.P14945826349565387296

`A147502(n+1)+A146703(n+1)-A347179(A147252(n+1))`
-/

namespace A146639.P14945826349565387296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147502 (n + 1) + A146703 (n + 1) - A347179 (A147252 (n + 1)).toNat

end

end A146639.P14945826349565387296

/-!
# A146640: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1010-1111-0100 pattern in any orientation.

The programs for A146640, there is no canonical definition to state claims against.
-/

/-! ## A146640.P8286717558582129759

`A285054(A146720(n+1))`
-/

namespace A146640.P8286717558582129759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285054 (A146720 (n + 1)).toNat

end

end A146640.P8286717558582129759

/-! ## A146640.P3045251334912286623

`A071766(∑[∑[A210326(n+1)]])`
-/

namespace A146640.P3045251334912286623
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210326 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071766 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146640.P3045251334912286623

/-! ## A146640.P15382710012718939983

`A147183(n+1)+A037834(A146643(n+1))`
-/

namespace A146640.P15382710012718939983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147183 (n + 1) + A037834 (A146643 (n + 1)).toNat

end

end A146640.P15382710012718939983

/-! ## A146640.P10520942035473279855

`A093697(A019500(n))`
-/

namespace A146640.P10520942035473279855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093697 (A019500 n).toNat

end

end A146640.P10520942035473279855

/-! ## A146640.P10329212336421795296

`A146720(A082743(n))`
-/

namespace A146640.P10329212336421795296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146720 (A082743 n).toNat

end

end A146640.P10329212336421795296

/-!
# A146641: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1010-1111-0100 pattern in any orientation.

The programs for A146641, there is no canonical definition to state claims against.
-/

/-! ## A146641.P17994714045888212607

`A345992(∏[A000005(n+4)]-1)`
-/

namespace A146641.P17994714045888212607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345992 (∏ j ∈ Finset.range (n + 1), f1 j - 1).toNat

end

end A146641.P17994714045888212607

/-! ## A146641.P9470661830373970059

`A240831(A143494(2*n+3)+A111004(n))`
-/

namespace A146641.P9470661830373970059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240831 (A143494 (2 * n + 3) + A111004 n).toNat

end

end A146641.P9470661830373970059

/-!
# A146642: Number of n X n binary arrays with all ones connected only in a 1010-1111-1000 pattern in any orientation.

The programs for A146642, there is no canonical definition to state claims against.
-/

/-! ## A146642.P11459546615292423956

`A146644(2*n+3)`
-/

namespace A146642.P11459546615292423956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146644 (2 * n + 3)

end

end A146642.P11459546615292423956

/-!
# A146643: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1010-1111-1000 pattern in any orientation.

The programs for A146643, there is no canonical definition to state claims against.
-/

/-! ## A146643.P1470308740570457688

`A146715((T(n-1,k)+T(n-1,k-1)-T(n-2,k-1))*(1+n))` with `a(0)=1`
-/

namespace A146643.P1470308740570457688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A146715 ((SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n) * (1 + n : ℤ)).toNat

end

end A146643.P1470308740570457688

/-! ## A146643.P11047394483652766239

`A000026(A146715(n+1))`
-/

namespace A146643.P11047394483652766239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000026 (A146715 (n + 1)).toNat

end

end A146643.P11047394483652766239

/-!
# A146645: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1010-1111-1000 pattern in any orientation.

The programs for A146645, there is no canonical definition to state claims against.
-/

/-! ## A146645.P4344317900611615978

`A146647(2*n+3)`
-/

namespace A146645.P4344317900611615978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146647 (2 * n + 3)

end

end A146645.P4344317900611615978

/-!
# A146646: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1010-1111-1000 pattern in any orientation.

The programs for A146646, there is no canonical definition to state claims against.
-/

/-! ## A146646.P13071013782585600869

`A146718(A043317(n+1))`
-/

namespace A146646.P13071013782585600869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146718 (A043317 (n + 1)).toNat

end

end A146646.P13071013782585600869

/-! ## A146646.P6270641961821314647

`A147258(A055648(n+1))`
-/

namespace A146646.P6270641961821314647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147258 (A055648 (n + 1)).toNat

end

end A146646.P6270641961821314647

/-! ## A146646.P218957103905733260

`A089867(A147258(n+1))`
-/

namespace A146646.P218957103905733260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (A147258 (n + 1)).toNat

end

end A146646.P218957103905733260

/-!
# A146647: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1010-1111-1000 pattern in any orientation.

The programs for A146647, there is no canonical definition to state claims against.
-/

/-! ## A146647.P1201329064751009207

`A247233(A146780(n+1))`
-/

namespace A146647.P1201329064751009207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247233 (A146780 (n + 1)).toNat

end

end A146647.P1201329064751009207

/-! ## A146647.P7770026283302350783

`A356903(A147449(n+1))+A004526(A146796(n+1))`
-/

namespace A146647.P7770026283302350783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356903 (A147449 (n + 1)).toNat + A004526 (A146796 (n + 1)).toNat

end

end A146647.P7770026283302350783

/-! ## A146647.P3736583904257316606

`A316530(A147252(n+1))+A147167(n+1)-A147402(n+1)`
-/

namespace A146647.P3736583904257316606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316530 (A147252 (n + 1)).toNat + A147167 (n + 1) - A147402 (n + 1)

end

end A146647.P3736583904257316606

/-! ## A146647.P16272057763039861074

`A356903(A146607(n+1))+A147056(n+1)-A147167(n+1)`
-/

namespace A146647.P16272057763039861074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356903 (A146607 (n + 1)).toNat + A147056 (n + 1) - A147167 (n + 1)

end

end A146647.P16272057763039861074

/-! ## A146647.P7568820839091839850

`A146719(A067033(n+1))`
-/

namespace A146647.P7568820839091839850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146719 (A067033 (n + 1)).toNat

end

end A146647.P7568820839091839850

/-!
# A146648: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1010-1111-1000 pattern in any orientation.

The programs for A146648, there is no canonical definition to state claims against.
-/

/-! ## A146648.P11771842431261983354

`A342194(A362318(n))`
-/

namespace A146648.P11771842431261983354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342194 (A362318 n).toNat

end

end A146648.P11771842431261983354

/-! ## A146648.P4666644492454988418

`A287086(A146633(n+1))+A147259(n+1)`
-/

namespace A146648.P4666644492454988418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287086 (A146633 (n + 1)).toNat + A147259 (n + 1)

end

end A146648.P4666644492454988418

/-! ## A146648.P7967913095751327370

`or(A002024(A146579(n+1)), A146590(n+1))`
-/

namespace A146648.P7967913095751327370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002024 (A146579 (n + 1)).toNat) (A146590 (n + 1))

end

end A146648.P7967913095751327370

/-! ## A146648.P888745393702568155

`A274773(((n-1)%2-C(n, 5))²+1)`
-/

namespace A146648.P888745393702568155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274773 ((Int.tmod ((n : ℤ) - 1) 2 - (Nat.choose n 5 : ℤ)) ^ 2 + 1).toNat

end

end A146648.P888745393702568155

/-! ## A146648.P4596467792932766991

`A195935(A010750(n))`
-/

namespace A146648.P4596467792932766991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195935 (A010750 n).toNat

end

end A146648.P4596467792932766991

/-!
# A146649: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1010-1111-1000 pattern in any orientation.

The programs for A146649, there is no canonical definition to state claims against.
-/

/-! ## A146649.P13255137534818304487

`A049456(A255541(n)+A240577(n))`
-/

namespace A146649.P13255137534818304487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (A255541 n + A240577 n).toNat

end

end A146649.P13255137534818304487

/-!
# A146650: Number of n X n binary arrays with all ones connected only in a 1100-0100-1111 pattern in any orientation.

The programs for A146650, there is no canonical definition to state claims against.
-/

/-! ## A146650.P10811781012414602200

`A146652(2*n+3)`
-/

namespace A146650.P10811781012414602200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146652 (2 * n + 3)

end

end A146650.P10811781012414602200

/-! ## A146650.P18069168004245048517

`A146684(A175817(n+1))`
-/

namespace A146650.P18069168004245048517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146684 (A175817 (n + 1)).toNat

end

end A146650.P18069168004245048517

/-!
# A146651: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-0100-1111 pattern in any orientation.

The programs for A146651, there is no canonical definition to state claims against.
-/

/-! ## A146651.P2184803333511473227

`A371835(A000626(n+1))`
-/

namespace A146651.P2184803333511473227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371835 (A000626 (n + 1)).toNat

end

end A146651.P2184803333511473227

/-! ## A146651.P653852035781505193

`or(A147218(A001104(n+1)), A175773(n))`
-/

namespace A146651.P653852035781505193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147218 (A001104 (n + 1)).toNat) (A175773 n)

end

end A146651.P653852035781505193

/-! ## A146651.P4106886128810276124

`or(A146776(A001104(n+1)), A212385(n))`
-/

namespace A146651.P4106886128810276124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146776 (A001104 (n + 1)).toNat) (A212385 n)

end

end A146651.P4106886128810276124

/-! ## A146651.P4342997131052916313

`or(A105353(A212385(n)), A147218(n+1))`
-/

namespace A146651.P4342997131052916313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A105353 (A212385 n).toNat) (A147218 (n + 1))

end

end A146651.P4342997131052916313

/-!
# A146652: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-0100-1111 pattern in any orientation.

The programs for A146652, there is no canonical definition to state claims against.
-/

/-! ## A146652.P16832534768580081401

`A146650(∏{e}[A038754(n), #])`
-/

namespace A146652.P16832534768580081401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146650 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A146652.P16832534768580081401

/-! ## A146652.P4405336493069731813

`A000026(A146684(n+1))`
-/

namespace A146652.P4405336493069731813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000026 (A146684 (n + 1)).toNat

end

end A146652.P4405336493069731813

/-! ## A146652.P6785966523804378560

`A146684(A032951(n+1))`
-/

namespace A146652.P6785966523804378560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146684 (A032951 (n + 1)).toNat

end

end A146652.P6785966523804378560

/-! ## A146652.P15398645143579070312

`A146684(A077168(n))`
-/

namespace A146652.P15398645143579070312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146684 (A077168 n).toNat

end

end A146652.P15398645143579070312

/-! ## A146652.P11188392841969958239

`A028899(A146040(n+1))`
-/

namespace A146652.P11188392841969958239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028899 (A146040 (n + 1)).toNat

end

end A146652.P11188392841969958239

/-!
# A146653: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-0100-1111 pattern in any orientation.

The programs for A146653, there is no canonical definition to state claims against.
-/

/-! ## A146653.P3588306595782503194

`A146655(2*n+3)`
-/

namespace A146653.P3588306595782503194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146655 (2 * n + 3)

end

end A146653.P3588306595782503194

/-!
# A146654: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-0100-1111 pattern in any orientation.

The programs for A146654, there is no canonical definition to state claims against.
-/

/-! ## A146654.P13427160672149608350

`A342194(A251653(n))`
-/

namespace A146654.P13427160672149608350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342194 (A251653 n).toNat

end

end A146654.P13427160672149608350

/-! ## A146654.P4759099382680232343

`A336358(A351755(n))`
-/

namespace A146654.P4759099382680232343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336358 (A351755 n).toNat

end

end A146654.P4759099382680232343

/-! ## A146654.P16032266363846666282

`A376453(ceil(A279674(n)/A017317(3*n)))`
-/

namespace A146654.P16032266363846666282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376453 ⌈(A279674 n : ℚ) / (A017317 (3 * n) : ℚ)⌉.toNat

end

end A146654.P16032266363846666282

/-! ## A146654.P11479919900574422942

`A178832(A000055(n))`
-/

namespace A146654.P11479919900574422942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178832 (A000055 n).toNat

end

end A146654.P11479919900574422942

/-! ## A146654.P2713505699167262076

`A159072(A060455(n))`
-/

namespace A146654.P2713505699167262076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159072 (A060455 n).toNat

end

end A146654.P2713505699167262076

/-!
# A146655: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-0100-1111 pattern in any orientation.

The programs for A146655, there is no canonical definition to state claims against.
-/

/-! ## A146655.P10947916658104515321

`A146687(A067033(n+1))`
-/

namespace A146655.P10947916658104515321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146687 (A067033 (n + 1)).toNat

end

end A146655.P10947916658104515321

/-! ## A146655.P11195716982161790934

`A118759(A146687(n+1))`
-/

namespace A146655.P11195716982161790934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A146687 (n + 1)).toNat

end

end A146655.P11195716982161790934

/-! ## A146655.P2132614185751264116

`A210524(A146812(n+1))`
-/

namespace A146655.P2132614185751264116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210524 (A146812 (n + 1)).toNat

end

end A146655.P2132614185751264116

/-! ## A146655.P2495643467405247138

`A329577(A146442(n+1))`
-/

namespace A146655.P2495643467405247138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329577 (A146442 (n + 1)).toNat

end

end A146655.P2495643467405247138

/-! ## A146655.P16998205235192617363

`A365099(A147236(n+1))`
-/

namespace A146655.P16998205235192617363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365099 (A147236 (n + 1)).toNat

end

end A146655.P16998205235192617363

/-!
# A146656: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-0100-1111 pattern in any orientation.

The programs for A146656, there is no canonical definition to state claims against.
-/

/-! ## A146656.P911232302047902822

`A146688(A081408(n))`
-/

namespace A146656.P911232302047902822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146688 (A081408 n).toNat

end

end A146656.P911232302047902822

/-! ## A146656.P7279020456704164566

`A040004(A146688(n+1))`
-/

namespace A146656.P7279020456704164566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040004 (A146688 (n + 1)).toNat

end

end A146656.P7279020456704164566

/-! ## A146656.P13322561246623723760

`A229618(A196876(n+1))`
-/

namespace A146656.P13322561246623723760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229618 (A196876 (n + 1)).toNat

end

end A146656.P13322561246623723760

/-! ## A146656.P3694621891299380262

`A007732(A327506(n)+15)`
-/

namespace A146656.P3694621891299380262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007732 (A327506 n + 15).toNat

end

end A146656.P3694621891299380262

/-! ## A146656.P5000052883835959409

`A233508(5*A157162(n+1))`
-/

namespace A146656.P5000052883835959409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233508 (5 * A157162 (n + 1)).toNat

end

end A146656.P5000052883835959409

/-!
# A146657: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-0100-1111 pattern in any orientation.

The programs for A146657, there is no canonical definition to state claims against.
-/

/-! ## A146657.P15506299813277782926

`A077581(or(7, n!))`
-/

namespace A146657.P15506299813277782926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077581 (Nat.lor 7 (Nat.factorial n))

end

end A146657.P15506299813277782926

/-! ## A146657.P11839275381807357360

`A054576(C(n, 2)+n!)`
-/

namespace A146657.P11839275381807357360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054576 (Nat.choose n 2 + Nat.factorial n)

end

end A146657.P11839275381807357360

/-! ## A146657.P8264040830647268579

`A267872(A113439(n)!)`
-/

namespace A146657.P8264040830647268579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267872 (Nat.factorial (A113439 n).toNat)

end

end A146657.P8264040830647268579

/-! ## A146657.P10388970977841499503

`A014085(A052518(n))+1`
-/

namespace A146657.P10388970977841499503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 (A052518 n).toNat + 1

end

end A146657.P10388970977841499503

/-!
# A146658: Number of n X n binary arrays with all ones connected only in a 1100-0111-0001 pattern in any orientation.

The programs for A146658, there is no canonical definition to state claims against.
-/

/-! ## A146658.P9678173520194575513

`A146660(2*(n+2))`
-/

namespace A146658.P9678173520194575513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146660 (2 * (n + 2))

end

end A146658.P9678173520194575513

/-!
# A146660: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-0111-0001 pattern in any orientation.

The programs for A146660, there is no canonical definition to state claims against.
-/

/-! ## A146660.P15064434211136094522

`A146658(∏{e}[A038754(n), #])`
-/

namespace A146660.P15064434211136094522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146658 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A146660.P15064434211136094522

/-! ## A146660.P12134087941686394574

`A120242(A146471(n+1))`
-/

namespace A146660.P12134087941686394574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120242 (A146471 (n + 1)).toNat

end

end A146660.P12134087941686394574

/-! ## A146660.P770135443631805173

`A123302(A146367(n+1))`
-/

namespace A146660.P770135443631805173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123302 (A146367 (n + 1)).toNat

end

end A146660.P770135443631805173

/-! ## A146660.P12559756593354581971

`A171561(A147430(n+1))`
-/

namespace A146660.P12559756593354581971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171561 (A147430 (n + 1)).toNat

end

end A146660.P12559756593354581971

/-! ## A146660.P6121566579375619145

`A241263(A147093(n+1))`
-/

namespace A146660.P6121566579375619145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241263 (A147093 (n + 1)).toNat

end

end A146660.P6121566579375619145

/-!
# A146661: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-0111-0001 pattern in any orientation.

The programs for A146661, there is no canonical definition to state claims against.
-/

/-! ## A146661.P13237052636433661088

`A146663(2*n+3)`
-/

namespace A146661.P13237052636433661088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146663 (2 * n + 3)

end

end A146661.P13237052636433661088

/-!
# A146662: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-0111-0001 pattern in any orientation.

The programs for A146662, there is no canonical definition to state claims against.
-/

/-! ## A146662.P7649764722466151323

`A101435(A068042(n))`
-/

namespace A146662.P7649764722466151323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101435 (A068042 n).toNat

end

end A146662.P7649764722466151323

/-! ## A146662.P10313773367089600827

`A092629(A058058(n+1))`
-/

namespace A146662.P10313773367089600827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092629 (A058058 (n + 1)).toNat

end

end A146662.P10313773367089600827

/-! ## A146662.P11573677051159137144

`A004438(A146441(n+1))`
-/

namespace A146662.P11573677051159137144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004438 (A146441 (n + 1)).toNat

end

end A146662.P11573677051159137144

/-! ## A146662.P18151244102663320159

`A156724(A006979(n)+1)`
-/

namespace A146662.P18151244102663320159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156724 (A006979 n + 1).toNat

end

end A146662.P18151244102663320159

/-! ## A146662.P10816120616220339407

`A135579(A146401(n+1))`
-/

namespace A146662.P10816120616220339407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135579 (A146401 (n + 1)).toNat

end

end A146662.P10816120616220339407

/-!
# A146663: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-0111-0001 pattern in any orientation.

The programs for A146663, there is no canonical definition to state claims against.
-/

/-! ## A146663.P9880942986469063162

`A004438(A147214(n+1))`
-/

namespace A146663.P9880942986469063162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004438 (A147214 (n + 1)).toNat

end

end A146663.P9880942986469063162

/-! ## A146663.P17255433144954471346

`A194965(A147187(n+1))`
-/

namespace A146663.P17255433144954471346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194965 (A147187 (n + 1)).toNat

end

end A146663.P17255433144954471346

/-! ## A146663.P5022880260827842317

`A257738(A146442(n+1))`
-/

namespace A146663.P5022880260827842317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257738 (A146442 (n + 1)).toNat

end

end A146663.P5022880260827842317

/-! ## A146663.P5703982938546710529

`A258266(A146695(n+1))`
-/

namespace A146663.P5703982938546710529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258266 (A146695 (n + 1)).toNat

end

end A146663.P5703982938546710529

/-! ## A146663.P15384245711286176785

`A175427(A147112(n+1))+A147449(n+3)`
-/

namespace A146663.P15384245711286176785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175427 (A147112 (n + 1)).toNat + A147449 (n + 3)

end

end A146663.P15384245711286176785

/-!
# A146664: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-0111-0001 pattern in any orientation.

The programs for A146664, there is no canonical definition to state claims against.
-/

/-! ## A146664.P10626433637469903990

`A347406(A147137(n+1))`
-/

namespace A146664.P10626433637469903990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347406 (A147137 (n + 1)).toNat

end

end A146664.P10626433637469903990

/-! ## A146664.P2422543328339173362

`A193592(or(n+1, A067648(n)))`
-/

namespace A146664.P2422543328339173362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (Int.lor (n + 1 : ℤ) (A067648 n)).toNat

end

end A146664.P2422543328339173362

/-! ## A146664.P15903188983582348222

`A365139(∏[∏[A292505(n+2)]])`
-/

namespace A146664.P15903188983582348222
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292505 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365139 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146664.P15903188983582348222

/-! ## A146664.P13620379450805470337

`A227140(A028408(A187328(n)))`
-/

namespace A146664.P13620379450805470337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227140 (A028408 (A187328 n).toNat).toNat

end

end A146664.P13620379450805470337

/-! ## A146664.P10710873449466558551

`A146672(A082743(n))`
-/

namespace A146664.P10710873449466558551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146672 (A082743 n).toNat

end

end A146664.P10710873449466558551

/-!
# A146666: Number of n X n binary arrays with all ones connected only in a 1100-0111-0110 pattern in any orientation.

The programs for A146666, there is no canonical definition to state claims against.
-/

/-! ## A146666.P16644222544987140348

`A146668(2*(n+2))`
-/

namespace A146666.P16644222544987140348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146668 (2 * (n + 2))

end

end A146666.P16644222544987140348

/-!
# A146667: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-0111-0110 pattern in any orientation.

The programs for A146667, there is no canonical definition to state claims against.
-/

/-! ## A146667.P15185545089952310367

`A184955(A004956(n))+A146731(n+1)`
-/

namespace A146667.P15185545089952310367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184955 (A004956 n).toNat + A146731 (n + 1)

end

end A146667.P15185545089952310367

/-!
# A146668: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-0111-0110 pattern in any orientation.

The programs for A146668, there is no canonical definition to state claims against.
-/

/-! ## A146668.P13438503106247076219

`A146732(A077168(n))`
-/

namespace A146668.P13438503106247076219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146732 (A077168 n).toNat

end

end A146668.P13438503106247076219

/-! ## A146668.P4616033966927971654

`A289437(3*A146732(n+1))`
-/

namespace A146668.P4616033966927971654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289437 (3 * A146732 (n + 1)).toNat

end

end A146668.P4616033966927971654

/-!
# A146669: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-0111-0110 pattern in any orientation.

The programs for A146669, there is no canonical definition to state claims against.
-/

/-! ## A146669.P7986416494506262411

`A146671(2*n+3)`
-/

namespace A146669.P7986416494506262411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146671 (2 * n + 3)

end

end A146669.P7986416494506262411

/-!
# A146670: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-0111-0110 pattern in any orientation.

The programs for A146670, there is no canonical definition to state claims against.
-/

/-! ## A146670.P3125150309042369982

`or(A146577(A146615(n+2)), A146614(n+1))`
-/

namespace A146670.P3125150309042369982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146577 (A146615 (n + 2)).toNat) (A146614 (n + 1))

end

end A146670.P3125150309042369982

/-!
# A146671: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-0111-0110 pattern in any orientation.

The programs for A146671, there is no canonical definition to state claims against.
-/

/-! ## A146671.P774603410263562075

`A147252(n+1)+A146703(n+1)-A316530(A147252(n+1))`
-/

namespace A146671.P774603410263562075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147252 (n + 1) + A146703 (n + 1) - A316530 (A147252 (n + 1)).toNat

end

end A146671.P774603410263562075

/-!
# A146672: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-0111-0110 pattern in any orientation.

The programs for A146672, there is no canonical definition to state claims against.
-/

/-! ## A146672.P1799925364468725233

`or(A147215(n+1), A237593(A146705(n+1)))`
-/

namespace A146672.P1799925364468725233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147215 (n + 1)) (A237593 (A146705 (n + 1)).toNat)

end

end A146672.P1799925364468725233

/-! ## A146672.P14217500640096319350

`or(A001222(A147210(n+3)), A147215(n+1))`
-/

namespace A146672.P14217500640096319350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A147210 (n + 3)).toNat) (A147215 (n + 1))

end

end A146672.P14217500640096319350

/-! ## A146672.P777749219354812301

`A060775(A000040(2*(n+1))*A146664(n+1))`
-/

namespace A146672.P777749219354812301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060775 (A000040 (2 * (n + 1)) * A146664 (n + 1)).toNat

end

end A146672.P777749219354812301

/-! ## A146672.P6528587875607878050

`or(A001222(A147195(2*(n+1))), A147215(n+1))`
-/

namespace A146672.P6528587875607878050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A147195 (2 * (n + 1))).toNat) (A147215 (n + 1))

end

end A146672.P6528587875607878050

/-!
# A146673: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-0111-0110 pattern in any orientation.

The programs for A146673, there is no canonical definition to state claims against.
-/

/-! ## A146673.P9032621198638616109

`A114512(∑[A296245(3*n+4)%A146449(n+4)])`
-/

namespace A146673.P9032621198638616109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A296245 (3 * n + 4)) (A146449 (n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114512 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146673.P9032621198638616109

/-!
# A146674: Number of n X n binary arrays with all ones connected only in a 1100-0111-1100 pattern in any orientation.

The programs for A146674, there is no canonical definition to state claims against.
-/

/-! ## A146674.P1983474007136128062

`A146676(2*(n+2))`
-/

namespace A146674.P1983474007136128062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146676 (2 * (n + 2))

end

end A146674.P1983474007136128062

/-!
# A146676: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-0111-1100 pattern in any orientation.

The programs for A146676, there is no canonical definition to state claims against.
-/

/-! ## A146676.P15406099838940939909

`A263274(A055226(n)*A332639(n))`
-/

namespace A146676.P15406099838940939909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263274 (A055226 n * A332639 n).toNat

end

end A146676.P15406099838940939909

/-! ## A146676.P10192237971389416886

`A006226(A061395(2*n+1)%A383799(n+3))`
-/

namespace A146676.P10192237971389416886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006226 (Int.tmod (A061395 (2 * n + 1)) (A383799 (n + 3))).toNat

end

end A146676.P10192237971389416886

/-!
# A146677: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-0111-1100 pattern in any orientation.

The programs for A146677, there is no canonical definition to state claims against.
-/

/-! ## A146677.P10875255396040322762

`A146679(2*(n+2))`
-/

namespace A146677.P10875255396040322762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146679 (2 * (n + 2))

end

end A146677.P10875255396040322762

/-! ## A146677.P6419951230226321322

`A147477(n+1)+A006983(A269369(n+1))`
-/

namespace A146677.P6419951230226321322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147477 (n + 1) + A006983 (A269369 (n + 1)).toNat

end

end A146677.P6419951230226321322

/-! ## A146677.P1253236037524705856

`A118168(A287141(n))`
-/

namespace A146677.P1253236037524705856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118168 (A287141 n).toNat

end

end A146677.P1253236037524705856

/-! ## A146677.P11283847427339130086

`A147477(A032555(n+1))`
-/

namespace A146677.P11283847427339130086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147477 (A032555 (n + 1)).toNat

end

end A146677.P11283847427339130086

/-!
# A146678: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-0111-1100 pattern in any orientation.

The programs for A146678, there is no canonical definition to state claims against.
-/

/-! ## A146678.P8084763475085312794

`A004438(A147372(n+1))`
-/

namespace A146678.P8084763475085312794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004438 (A147372 (n + 1)).toNat

end

end A146678.P8084763475085312794

/-! ## A146678.P11740067522275154245

`A147440(A043318(n+1))`
-/

namespace A146678.P11740067522275154245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147440 (A043318 (n + 1)).toNat

end

end A146678.P11740067522275154245

/-! ## A146678.P6259320339981912634

`A072088(A147440(n+1))`
-/

namespace A146678.P6259320339981912634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A147440 (n + 1)).toNat

end

end A146678.P6259320339981912634

/-! ## A146678.P8282597762483055372

`A085735(A146417(n+1))`
-/

namespace A146678.P8282597762483055372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085735 (A146417 (n + 1)).toNat

end

end A146678.P8282597762483055372

/-! ## A146678.P6620985995897097158

`A197640(A147478(n+1))`
-/

namespace A146678.P6620985995897097158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197640 (A147478 (n + 1)).toNat

end

end A146678.P6620985995897097158

/-!
# A146680: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-0111-1100 pattern in any orientation.

The programs for A146680, there is no canonical definition to state claims against.
-/

/-! ## A146680.P1346007325322697683

`A147479(A043316(n+1))`
-/

namespace A146680.P1346007325322697683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147479 (A043316 (n + 1)).toNat

end

end A146680.P1346007325322697683

/-! ## A146680.P4019078815250594375

`A088847(A147479(n+1))`
-/

namespace A146680.P4019078815250594375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088847 (A147479 (n + 1)).toNat

end

end A146680.P4019078815250594375

/-! ## A146680.P12078069384837012679

`A338941(A147031(n+2))`
-/

namespace A146680.P12078069384837012679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338941 (A147031 (n + 2)).toNat

end

end A146680.P12078069384837012679

/-! ## A146680.P2850819493653093630

`A147479(A081408(n))`
-/

namespace A146680.P2850819493653093630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147479 (A081408 n).toNat

end

end A146680.P2850819493653093630

/-! ## A146680.P17182602558099900760

`A341866(A056505(n))`
-/

namespace A146680.P17182602558099900760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341866 (A056505 n).toNat

end

end A146680.P17182602558099900760

/-!
# A146682: Number of n X n binary arrays with all ones connected only in a 1100-1000-1111 pattern in any orientation.

The programs for A146682, there is no canonical definition to state claims against.
-/

/-! ## A146682.P1999566524484193988

`A146684(2*n+3)`
-/

namespace A146682.P1999566524484193988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146684 (2 * n + 3)

end

end A146682.P1999566524484193988

/-!
# A146683: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-1000-1111 pattern in any orientation.

The programs for A146683, there is no canonical definition to state claims against.
-/

/-! ## A146683.P10288837821917624795

`A147052(n+1)+A037186(A147081(n+2))`
-/

namespace A146683.P10288837821917624795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147052 (n + 1) + A037186 (A147081 (n + 2)).toNat

end

end A146683.P10288837821917624795

/-!
# A146685: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1000-1111 pattern in any orientation.

The programs for A146685, there is no canonical definition to state claims against.
-/

/-! ## A146685.P3869691861850773682

`A146687(2*n+3)`
-/

namespace A146685.P3869691861850773682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146687 (2 * n + 3)

end

end A146685.P3869691861850773682

/-!
# A146689: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-1000-1111 pattern in any orientation.

The programs for A146689, there is no canonical definition to state claims against.
-/

/-! ## A146689.P15323059666802952711

`A007310((n-n%4)^xor(4, n)+1)`
-/

namespace A146689.P15323059666802952711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (((n : ℤ) - ((n % 4 : ℕ) : ℤ)) ^ Nat.xor 4 n + 1).toNat

end

end A146689.P15323059666802952711

/-! ## A146689.P8738518488104958058

`A272882(A350249(n+1))`
-/

namespace A146689.P8738518488104958058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272882 (A350249 (n + 1)).toNat

end

end A146689.P8738518488104958058

/-! ## A146689.P9833398041999091520

`A317543(A335472(n+1))`
-/

namespace A146689.P9833398041999091520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317543 (A335472 (n + 1)).toNat

end

end A146689.P9833398041999091520

/-!
# A146690: Number of n X n binary arrays with all ones connected only in a 1100-1100-0111 pattern in any orientation.

The programs for A146690, there is no canonical definition to state claims against.
-/

/-! ## A146690.P3027666785127824754

`A146692(2*n+3)`
-/

namespace A146690.P3027666785127824754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146692 (2 * n + 3)

end

end A146690.P3027666785127824754

/-!
# A146691: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-1100-0111 pattern in any orientation.

The programs for A146691, there is no canonical definition to state claims against.
-/

/-! ## A146691.P15857502671429288816

`xor(3, A233583(A146792(n+1)))`
-/

namespace A146691.P15857502671429288816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A233583 (A146792 (n + 1)).toNat)

end

end A146691.P15857502671429288816

/-! ## A146691.P557986264052982847

`xor(3, A233583(A146872(n+1)))`
-/

namespace A146691.P557986264052982847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A233583 (A146872 (n + 1)).toNat)

end

end A146691.P557986264052982847

/-! ## A146691.P11935397884729168773

`or(A001222(A113031(n+1)), A146792(n+1))`
-/

namespace A146691.P11935397884729168773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A113031 (n + 1)).toNat) (A146792 (n + 1))

end

end A146691.P11935397884729168773

/-! ## A146691.P7718444749420006642

`or(A001222(A113031(n+1)), A146872(n+1))`
-/

namespace A146691.P7718444749420006642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A113031 (n + 1)).toNat) (A146872 (n + 1))

end

end A146691.P7718444749420006642

/-! ## A146691.P3217387362382882202

`or(A102669(A146822(n+1)), A146792(n+1))`
-/

namespace A146691.P3217387362382882202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A102669 (A146822 (n + 1)).toNat) (A146792 (n + 1))

end

end A146691.P3217387362382882202

/-!
# A146693: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1100-0111 pattern in any orientation.

The programs for A146693, there is no canonical definition to state claims against.
-/

/-! ## A146693.P11790096771465686230

`A146695(2*(n+2))`
-/

namespace A146693.P11790096771465686230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146695 (2 * (n + 2))

end

end A146693.P11790096771465686230

/-!
# A146694: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-1100-0111 pattern in any orientation.

The programs for A146694, there is no canonical definition to state claims against.
-/

/-! ## A146694.P4789582330290559637

`A138234(A146803(n+1))`
-/

namespace A146694.P4789582330290559637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138234 (A146803 (n + 1)).toNat

end

end A146694.P4789582330290559637

/-! ## A146694.P11888085161727697690

`A366066(A322262(n))`
-/

namespace A146694.P11888085161727697690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366066 (A322262 n).toNat

end

end A146694.P11888085161727697690

/-! ## A146694.P8856619763449612166

`A001948(A146931(n+1))`
-/

namespace A146694.P8856619763449612166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001948 (A146931 (n + 1)).toNat

end

end A146694.P8856619763449612166

/-! ## A146694.P17155696221680373956

`A138234(A058058(n+1))`
-/

namespace A146694.P17155696221680373956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138234 (A058058 (n + 1)).toNat

end

end A146694.P17155696221680373956

/-! ## A146694.P8717516236776751873

`A117924(A146393(n+1))`
-/

namespace A146694.P8717516236776751873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117924 (A146393 (n + 1)).toNat

end

end A146694.P8717516236776751873

/-!
# A146695: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-1100-0111 pattern in any orientation.

The programs for A146695, there is no canonical definition to state claims against.
-/

/-! ## A146695.P6134423313502349851

`A117924(A147214(n+1))`
-/

namespace A146695.P6134423313502349851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117924 (A147214 (n + 1)).toNat

end

end A146695.P6134423313502349851

/-! ## A146695.P4955757435625719388

`A345965(A146442(n+1))`
-/

namespace A146695.P4955757435625719388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345965 (A146442 (n + 1)).toNat

end

end A146695.P4955757435625719388

/-! ## A146695.P9835299744016124831

`A089868(A146812(n+1))+A077600(A146607(n+1))`
-/

namespace A146695.P9835299744016124831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089868 (A146812 (n + 1)).toNat + A077600 (A146607 (n + 1)).toNat

end

end A146695.P9835299744016124831

/-! ## A146695.P4902898553390045737

`A089868(A146812(n+1))+A077600(A147433(n+1))`
-/

namespace A146695.P4902898553390045737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089868 (A146812 (n + 1)).toNat + A077600 (A147433 (n + 1)).toNat

end

end A146695.P4902898553390045737

/-! ## A146695.P6076487650865398878

`A089868(A146812(n+1))+A077600(A147510(n+1))`
-/

namespace A146695.P6076487650865398878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089868 (A146812 (n + 1)).toNat + A077600 (A147510 (n + 1)).toNat

end

end A146695.P6076487650865398878

/-!
# A146696: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-1100-0111 pattern in any orientation.

The programs for A146696, there is no canonical definition to state claims against.
-/

/-! ## A146696.P9858459491635884913

`or(A147221(n+1), A249223(A147224(n+1)))`
-/

namespace A146696.P9858459491635884913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147221 (n + 1)) (A249223 (A147224 (n + 1)).toNat)

end

end A146696.P9858459491635884913

/-! ## A146696.P5604197457171380432

`A345452(A360038(n+1)%A031141(3*n+2))`
-/

namespace A146696.P5604197457171380432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345452 (Int.tmod (A360038 (n + 1)) (A031141 (3 * n + 2))).toNat

end

end A146696.P5604197457171380432

/-! ## A146696.P11694178669863422923

`fp[Δ[A199281(n+3)]]`
-/

namespace A146696.P11694178669863422923
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199281 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A146696.P11694178669863422923

/-! ## A146696.P13644156667549660156

`A056059(A148710(n))`
-/

namespace A146696.P13644156667549660156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056059 (A148710 n).toNat

end

end A146696.P13644156667549660156

/-! ## A146696.P14703035683493634662

`A205810(A006967(n))`
-/

namespace A146696.P14703035683493634662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205810 (A006967 n).toNat

end

end A146696.P14703035683493634662

/-!
# A146697: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-1100-0111 pattern in any orientation.

The programs for A146697, there is no canonical definition to state claims against.
-/

/-! ## A146697.P2440513074979925344

`A002635(A150349(n))`
-/

namespace A146697.P2440513074979925344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 (A150349 n).toNat

end

end A146697.P2440513074979925344

/-! ## A146697.P7691062007624270457

`A008618(A175395(n)*A295685(n))`
-/

namespace A146697.P7691062007624270457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A175395 n * A295685 n).toNat

end

end A146697.P7691062007624270457

/-!
# A146698: Number of n X n binary arrays with all ones connected only in a 1100-1111-0010 pattern in any orientation.

The programs for A146698, there is no canonical definition to state claims against.
-/

/-! ## A146698.P15629924642360747977

`A146700(2*n+3)`
-/

namespace A146698.P15629924642360747977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146700 (2 * n + 3)

end

end A146698.P15629924642360747977

/-!
# A146699: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-1111-0010 pattern in any orientation.

The programs for A146699, there is no canonical definition to state claims against.
-/

/-! ## A146699.P8409141654724362922

`A146707(∑[(1-(∑{digits}[n, #]-n))²])`
-/

namespace A146699.P8409141654724362922
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) - (n : ℤ))) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146707 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146699.P8409141654724362922

/-! ## A146699.P522935071765129654

`A022998(A146707(n+1))`
-/

namespace A146699.P522935071765129654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (A146707 (n + 1)).toNat

end

end A146699.P522935071765129654

