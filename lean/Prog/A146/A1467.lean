import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C045
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Tactics.Generated.bitwise_constants
import Tactics.Generated.floor_residues
import Tactics.Generated.keepers_merged
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A146700: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-1111-0010 pattern in any orientation.

The programs for A146700, there is no canonical definition to state claims against.
-/

/-! ## A146700.P10105837864316420138

`A146708(A077168(n))`
-/

namespace A146700.P10105837864316420138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146708 (A077168 n).toNat

end

end A146700.P10105837864316420138

/-! ## A146700.P16637006679778035826

`A059806(A146708(n+1))`
-/

namespace A146700.P16637006679778035826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059806 (A146708 (n + 1)).toNat

end

end A146700.P16637006679778035826

/-! ## A146700.P9381212164822794340

`A146708(n+1)%A000384(A000051(n))`
-/

namespace A146700.P9381212164822794340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146708 (n + 1)) (A000384 (A000051 n).toNat)

end

end A146700.P9381212164822794340

/-! ## A146700.P17407959595336266767

`A146708(n+1)+A010054(A136154(n+1))`
-/

namespace A146700.P17407959595336266767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146708 (n + 1) + A010054 (A136154 (n + 1)).toNat

end

end A146700.P17407959595336266767

/-! ## A146700.P6812606243995650235

`A146708(n+1)+A007814(A146696(n+1))`
-/

namespace A146700.P6812606243995650235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146708 (n + 1) + A007814 (A146696 (n + 1)).toNat

end

end A146700.P6812606243995650235

/-!
# A146701: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1111-0010 pattern in any orientation.

The programs for A146701, there is no canonical definition to state claims against.
-/

/-! ## A146701.P3005080995685982817

`A146703(2*n+3)`
-/

namespace A146701.P3005080995685982817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146703 (2 * n + 3)

end

end A146701.P3005080995685982817

/-!
# A146702: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-1111-0010 pattern in any orientation.

The programs for A146702, there is no canonical definition to state claims against.
-/

/-! ## A146702.P4906936112458383990

`A184955(A147266(n+4))+A146710(n+1)`
-/

namespace A146702.P4906936112458383990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184955 (A147266 (n + 4)).toNat + A146710 (n + 1)

end

end A146702.P4906936112458383990

/-! ## A146702.P16567100355354063900

`A281116(A146716(n+4))+A146710(n+1)`
-/

namespace A146702.P16567100355354063900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281116 (A146716 (n + 4)).toNat + A146710 (n + 1)

end

end A146702.P16567100355354063900

/-! ## A146702.P1829160044494955902

`and(A033553(A146670(n+3)), A146670(n+1))`
-/

namespace A146702.P1829160044494955902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033553 (A146670 (n + 3)).toNat) (A146670 (n + 1))

end

end A146702.P1829160044494955902

/-! ## A146702.P2880019604550277006

`A146734(A043317(n+1))`
-/

namespace A146702.P2880019604550277006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146734 (A043317 (n + 1)).toNat

end

end A146702.P2880019604550277006

/-! ## A146702.P8529576980071785312

`A089867(A146734(n+1))`
-/

namespace A146702.P8529576980071785312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (A146734 (n + 1)).toNat

end

end A146702.P8529576980071785312

/-!
# A146704: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-1111-0010 pattern in any orientation.

The programs for A146704, there is no canonical definition to state claims against.
-/

/-! ## A146704.P7081317078484781241

`A316793(A147073(n+2))`
-/

namespace A146704.P7081317078484781241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316793 (A147073 (n + 2)).toNat

end

end A146704.P7081317078484781241

/-! ## A146704.P11874193914636842834

`A146616(n+1)-A048105(A146616(n+5))`
-/

namespace A146704.P11874193914636842834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146616 (n + 1) - A048105 (A146616 (n + 5)).toNat

end

end A146704.P11874193914636842834

/-!
# A146705: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-1111-0010 pattern in any orientation.

The programs for A146705, there is no canonical definition to state claims against.
-/

/-! ## A146705.P11786686161179859646

`A326546(A147232(n+1))+A147222(n+1)`
-/

namespace A146705.P11786686161179859646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326546 (A147232 (n + 1)).toNat + A147222 (n + 1)

end

end A146705.P11786686161179859646

/-!
# A146706: Number of n X n binary arrays with all ones connected only in a 1100-1111-0100 pattern in any orientation.

The programs for A146706, there is no canonical definition to state claims against.
-/

/-! ## A146706.P381348590413521141

`A146708(2*n+3)`
-/

namespace A146706.P381348590413521141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146708 (2 * n + 3)

end

end A146706.P381348590413521141

/-!
# A146709: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1111-0100 pattern in any orientation.

The programs for A146709, there is no canonical definition to state claims against.
-/

/-! ## A146709.P17550547950601730027

`A146711(2*(n+2))`
-/

namespace A146709.P17550547950601730027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146711 (2 * (n + 2))

end

end A146709.P17550547950601730027

/-!
# A146710: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-1111-0100 pattern in any orientation.

The programs for A146710, there is no canonical definition to state claims against.
-/

/-! ## A146710.P9583389184376981156

`A185035(A185035(n))+A146630(n+1)`
-/

namespace A146710.P9583389184376981156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185035 (A185035 n).toNat + A146630 (n + 1)

end

end A146710.P9583389184376981156

/-!
# A146711: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-1111-0100 pattern in any orientation.

The programs for A146711, there is no canonical definition to state claims against.
-/

/-! ## A146711.P5804359961393184560

`A147510(n+1)+A146631(n+1)-A125157(A147433(n+1))`
-/

namespace A146711.P5804359961393184560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147510 (n + 1) + A146631 (n + 1) - A125157 (A147433 (n + 1)).toNat

end

end A146711.P5804359961393184560

/-! ## A146711.P14770578656338008120

`A147510(n+1)+A146631(n+1)-A347179(A147190(n+1))`
-/

namespace A146711.P14770578656338008120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147510 (n + 1) + A146631 (n + 1) - A347179 (A147190 (n + 1)).toNat

end

end A146711.P14770578656338008120

/-! ## A146711.P1321861142150500151

`A146836(n+1)+A146836(n+1)%A356903(A146607(n+1))`
-/

namespace A146711.P1321861142150500151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146836 (n + 1) + Int.tmod (A146836 (n + 1)) (A356903 (A146607 (n + 1)).toNat)

end

end A146711.P1321861142150500151

/-!
# A146712: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-1111-0100 pattern in any orientation.

The programs for A146712, there is no canonical definition to state claims against.
-/

/-! ## A146712.P5576568206241164411

`A175542(or(3, A185231(n)))`
-/

namespace A146712.P5576568206241164411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175542 (Int.lor 3 (A185231 n)).toNat

end

end A146712.P5576568206241164411

/-! ## A146712.P1222304702218839239

`and(A007947(A146422(n+1)), A146411(n+1))`
-/

namespace A146712.P1222304702218839239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007947 (A146422 (n + 1)).toNat) (A146411 (n + 1))

end

end A146712.P1222304702218839239

/-! ## A146712.P14217107887325636371

`A132851(A000626(n+1))`
-/

namespace A146712.P14217107887325636371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132851 (A000626 (n + 1)).toNat

end

end A146712.P14217107887325636371

/-! ## A146712.P11982920441365121564

`A088861(A146592(n+1))`
-/

namespace A146712.P11982920441365121564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088861 (A146592 (n + 1)).toNat

end

end A146712.P11982920441365121564

/-! ## A146712.P5719986618204699559

`A106848(A146034(n+1))`
-/

namespace A146712.P5719986618204699559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106848 (A146034 (n + 1)).toNat

end

end A146712.P5719986618204699559

/-!
# A146713: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-1111-0100 pattern in any orientation.

The programs for A146713, there is no canonical definition to state claims against.
-/

/-! ## A146713.P9903195862616009329

`or(A000332(n), A028234(A000088(n)))`
-/

namespace A146713.P9903195862616009329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000332 n) (A028234 (A000088 n).toNat)

end

end A146713.P9903195862616009329

/-! ## A146713.P15192310716217545510

`A146593(n+1)-A345298(A146603(n+1)²)`
-/

namespace A146713.P15192310716217545510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146593 (n + 1) - A345298 (A146603 (n + 1) ^ 2).toNat

end

end A146713.P15192310716217545510

/-!
# A146714: Number of n X n binary arrays with all ones connected only in a 1100-1111-1000 pattern in any orientation.

The programs for A146714, there is no canonical definition to state claims against.
-/

/-! ## A146714.P14072337381416359425

`A146716(2*n+3)`
-/

namespace A146714.P14072337381416359425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146716 (2 * n + 3)

end

end A146714.P14072337381416359425

/-!
# A146716: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-1111-1000 pattern in any orientation.

The programs for A146716, there is no canonical definition to state claims against.
-/

/-! ## A146716.P4021817448272527610

`A146714(∏{e}[A038754(n), #])`
-/

namespace A146716.P4021817448272527610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146714 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A146716.P4021817448272527610

/-! ## A146716.P15207103658269614444

`A146849(A077168(n))`
-/

namespace A146716.P15207103658269614444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146849 (A077168 n).toNat

end

end A146716.P15207103658269614444

/-! ## A146716.P17123997577918444780

`A050367(A146849(n+1))`
-/

namespace A146716.P17123997577918444780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050367 (A146849 (n + 1)).toNat

end

end A146716.P17123997577918444780

/-!
# A146717: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1111-1000 pattern in any orientation.

The programs for A146717, there is no canonical definition to state claims against.
-/

/-! ## A146717.P1500499127512489567

`A146719(2*n+3)`
-/

namespace A146717.P1500499127512489567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146719 (2 * n + 3)

end

end A146717.P1500499127512489567

/-!
# A146720: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-1111-1000 pattern in any orientation.

The programs for A146720, there is no canonical definition to state claims against.
-/

/-! ## A146720.P17470216978322388984

`A294748(A146184(n+1))+Δ[A061827(n+3)]`
-/

namespace A146720.P17470216978322388984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061827 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294748 (A146184 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A146720.P17470216978322388984

/-!
# A146721: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-1111-1000 pattern in any orientation.

The programs for A146721, there is no canonical definition to state claims against.
-/

/-! ## A146721.P12107078477599080826

`A134719(A117604(n+1)+A004525(n))`
-/

namespace A146721.P12107078477599080826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134719 (A117604 (n + 1) + A004525 n).toNat

end

end A146721.P12107078477599080826

/-!
# A146722: Number of n X n binary arrays with all ones connected only in a 1101-0111 pattern in any orientation.

The programs for A146722, there is no canonical definition to state claims against.
-/

/-! ## A146722.P419003532642285852

`A146724(2*(n+2))`
-/

namespace A146722.P419003532642285852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146724 (2 * (n + 2))

end

end A146722.P419003532642285852

/-!
# A146724: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1101-0111 pattern in any orientation.

The programs for A146724, there is no canonical definition to state claims against.
-/

/-! ## A146724.P12975181266435840428

`A146740(lcm(n+1, 2*col(n)-1))`
-/

namespace A146724.P12975181266435840428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146740 (Int.lcm (n + 1 : ℤ) ((2 * SequenceMachineLib.triCol n : ℤ) - 1))

end

end A146724.P12975181266435840428

/-! ## A146724.P18439287855959462820

`A060653(A146740(n+1))`
-/

namespace A146724.P18439287855959462820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060653 (A146740 (n + 1)).toNat

end

end A146724.P18439287855959462820

/-! ## A146724.P12467818822816359227

`A256796(A146865(n+1))`
-/

namespace A146724.P12467818822816359227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256796 (A146865 (n + 1)).toNat

end

end A146724.P12467818822816359227

/-!
# A146725: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1101-0111 pattern in any orientation.

The programs for A146725, there is no canonical definition to state claims against.
-/

/-! ## A146725.P80500577029458272

`A146727(2*n+3)`
-/

namespace A146725.P80500577029458272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146727 (2 * n + 3)

end

end A146725.P80500577029458272

/-! ## A146725.P13496042196226470081

`A129590(A146012(n+2))`
-/

namespace A146725.P13496042196226470081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129590 (A146012 (n + 2)).toNat

end

end A146725.P13496042196226470081

/-!
# A146726: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1101-0111 pattern in any orientation.

The programs for A146726, there is no canonical definition to state claims against.
-/

/-! ## A146726.P13185586133868366752

`or(A080080(A147108(n+1)), A147127(n+3))`
-/

namespace A146726.P13185586133868366752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A080080 (A147108 (n + 1)).toNat) (A147127 (n + 3))

end

end A146726.P13185586133868366752

/-! ## A146726.P7793789474926634318

`or(A080080(A147116(n+1)), A147127(n+3))`
-/

namespace A146726.P7793789474926634318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A080080 (A147116 (n + 1)).toNat) (A147127 (n + 3))

end

end A146726.P7793789474926634318

/-! ## A146726.P6733704924356531636

`A378278(n)^Δ[C(n, floor(n/6))]`
-/

namespace A146726.P6733704924356531636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n ⌊(n : ℚ) / 6⌋.toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A378278 n : ℚ) ^ ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℤ)

end

end A146726.P6733704924356531636

/-! ## A146726.P5692933031830218188

`A138095(A068042(n))`
-/

namespace A146726.P5692933031830218188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138095 (A068042 n).toNat

end

end A146726.P5692933031830218188

/-! ## A146726.P3959321849179293399

`A292570(A146228(n+1))`
-/

namespace A146726.P3959321849179293399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292570 (A146228 (n + 1)).toNat

end

end A146726.P3959321849179293399

/-!
# A146727: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1101-0111 pattern in any orientation.

The programs for A146727, there is no canonical definition to state claims against.
-/

/-! ## A146727.P5233519908413155326

`A293689(A147013(n+1))`
-/

namespace A146727.P5233519908413155326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293689 (A147013 (n + 1)).toNat

end

end A146727.P5233519908413155326

/-!
# A146728: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1101-0111 pattern in any orientation.

The programs for A146728, there is no canonical definition to state claims against.
-/

/-! ## A146728.P14014644372401254403

`A092556(A146012(n+1))`
-/

namespace A146728.P14014644372401254403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092556 (A146012 (n + 1)).toNat

end

end A146728.P14014644372401254403

/-! ## A146728.P13271963235462892206

`A238256(A146184(n+2))`
-/

namespace A146728.P13271963235462892206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238256 (A146184 (n + 2)).toNat

end

end A146728.P13271963235462892206

/-! ## A146728.P6358991329965042075

`A140129(6*A073190(n))`
-/

namespace A146728.P6358991329965042075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140129 (6 * A073190 n).toNat

end

end A146728.P6358991329965042075

/-! ## A146728.P2984822031064157193

`A066657(A350655(n)%A303160(n))`
-/

namespace A146728.P2984822031064157193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 (Int.tmod (A350655 n) (A303160 n)).toNat

end

end A146728.P2984822031064157193

/-! ## A146728.P11811510402165151296

`or(A023425(n), A231010(A023425(n)))`
-/

namespace A146728.P11811510402165151296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A023425 n) (A231010 (A023425 n).toNat)

end

end A146728.P11811510402165151296

/-!
# A146729: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1101-0111 pattern in any orientation.

The programs for A146729, there is no canonical definition to state claims against.
-/

/-! ## A146729.P7970978827901130203

`A359567(A374727(n+1))`
-/

namespace A146729.P7970978827901130203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359567 (A374727 (n + 1)).toNat

end

end A146729.P7970978827901130203

/-! ## A146729.P15809741855365863461

`A099375(A192372(n+1)+1)`
-/

namespace A146729.P15809741855365863461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 (A192372 (n + 1) + 1).toNat

end

end A146729.P15809741855365863461

/-! ## A146729.P1887216972340131924

`A197401(A000108(n))%A191037(2*(n+1))`
-/

namespace A146729.P1887216972340131924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A197401 (A000108 n).toNat) (A191037 (2 * (n + 1)))

end

end A146729.P1887216972340131924

/-!
# A146730: Number of n X n binary arrays with all ones connected only in a 1110-0111-0100 pattern in any orientation.

The programs for A146730, there is no canonical definition to state claims against.
-/

/-! ## A146730.P14113565238603007553

`A146732(2*(n+2))`
-/

namespace A146730.P14113565238603007553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146732 (2 * (n + 2))

end

end A146730.P14113565238603007553

/-!
# A146731: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1110-0111-0100 pattern in any orientation.

The programs for A146731, there is no canonical definition to state claims against.
-/

/-! ## A146731.P13836434591190395062

`A146667(n+1)-A184955(A004956(n))`
-/

namespace A146731.P13836434591190395062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146667 (n + 1) - A184955 (A004956 n).toNat

end

end A146731.P13836434591190395062

/-!
# A146732: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1110-0111-0100 pattern in any orientation.

The programs for A146732, there is no canonical definition to state claims against.
-/

/-! ## A146732.P5456628385087752296

`A146730(∏{e}[A038754(n), #])`
-/

namespace A146732.P5456628385087752296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146730 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A146732.P5456628385087752296

/-!
# A146733: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1110-0111-0100 pattern in any orientation.

The programs for A146733, there is no canonical definition to state claims against.
-/

/-! ## A146733.P7784154251544689764

`A146735(2*n+3)`
-/

namespace A146733.P7784154251544689764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146735 (2 * n + 3)

end

end A146733.P7784154251544689764

/-!
# A146736: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1110-0111-0100 pattern in any orientation.

The programs for A146736, there is no canonical definition to state claims against.
-/

/-! ## A146736.P9701837600347101276

`A196416(A138002(n²+1+n))`
-/

namespace A146736.P9701837600347101276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196416 (A138002 (n ^ 2 + 1 + n)).toNat

end

end A146736.P9701837600347101276

/-! ## A146736.P4016273664440076482

`or(A110029(A146632(n+1)), A256268(n))`
-/

namespace A146736.P4016273664440076482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A110029 (A146632 (n + 1)).toNat) (A256268 n)

end

end A146736.P4016273664440076482

/-! ## A146736.P11076276800411097094

`A110029(A146632(n+1)+A256268(n)-1)`
-/

namespace A146736.P11076276800411097094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110029 (A146632 (n + 1) + (A256268 n - 1)).toNat

end

end A146736.P11076276800411097094

/-! ## A146736.P16864705763122295272

`or(A001221(2*n+1), A110029(A146632(n+1)))`
-/

namespace A146736.P16864705763122295272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001221 (2 * n + 1)) (A110029 (A146632 (n + 1)).toNat)

end

end A146736.P16864705763122295272

/-! ## A146736.P5020587689490519206

`A140274(A261478(n))`
-/

namespace A146736.P5020587689490519206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140274 (A261478 n).toNat

end

end A146736.P5020587689490519206

/-!
# A146737: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1110-0111-0100 pattern in any orientation.

The programs for A146737, there is no canonical definition to state claims against.
-/

/-! ## A146737.P5027102800433647693

`∑[A321411(A305924(n))²]`
-/

namespace A146737.P5027102800433647693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321411 (A305924 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146737.P5027102800433647693

/-! ## A146737.P3584126211074129718

`or(A146862(n+1), A161492(A213173(n)))`
-/

namespace A146737.P3584126211074129718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146862 (n + 1)) (A161492 (A213173 n).toNat)

end

end A146737.P3584126211074129718

/-! ## A146737.P8990727761797005667

`or(A146813(A146825(n+3)), A146862(n+1))`
-/

namespace A146737.P8990727761797005667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146813 (A146825 (n + 3)).toNat) (A146862 (n + 1))

end

end A146737.P8990727761797005667

/-! ## A146737.P10863161282139295312

`or(A146852(A146841(n+3)), A146862(n+1))`
-/

namespace A146737.P10863161282139295312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146852 (A146841 (n + 3)).toNat) (A146862 (n + 1))

end

end A146737.P10863161282139295312

/-!
# A146738: Number of n X n binary arrays with all ones connected only in a 1110-1111 pattern in any orientation.

The programs for A146738, there is no canonical definition to state claims against.
-/

/-! ## A146738.P13526456517100669934

`A146740(2*(n+2))`
-/

namespace A146738.P13526456517100669934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146740 (2 * (n + 2))

end

end A146738.P13526456517100669934

/-!
# A146740: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1110-1111 pattern in any orientation.

The programs for A146740, there is no canonical definition to state claims against.
-/

/-! ## A146740.P5491563513298311634

`A146738(ceil(A000124(n)/(n+3)))`
-/

namespace A146740.P5491563513298311634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146738 ⌈(A000124 n : ℚ) / (n + 3 : ℚ)⌉.toNat

end

end A146740.P5491563513298311634

/-!
# A146741: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1110-1111 pattern in any orientation.

The programs for A146741, there is no canonical definition to state claims against.
-/

/-! ## A146741.P8930948749861494670

`A175019(∑[A243244(n+1)])`
-/

namespace A146741.P8930948749861494670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243244 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175019 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146741.P8930948749861494670

/-! ## A146741.P5715805910862818366

`A220122(A006785(n+1)+4)`
-/

namespace A146741.P5715805910862818366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (A006785 (n + 1) + 4).toNat

end

end A146741.P5715805910862818366

/-! ## A146741.P14385545425924083406

`A263110(A123521(n)+A116540(n))`
-/

namespace A146741.P14385545425924083406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263110 (A123521 n + A116540 n).toNat

end

end A146741.P14385545425924083406

/-! ## A146741.P3647877534924416856

`and(A049150(n), A117838(A049158(n)))`
-/

namespace A146741.P3647877534924416856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A049150 n) (A117838 (A049158 n).toNat)

end

end A146741.P3647877534924416856

/-!
# A146743: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1110-1111 pattern in any orientation.

The programs for A146743, there is no canonical definition to state claims against.
-/

/-! ## A146743.P16416768155145122849

`or(A000196(A146137(n+1)), A146140(n+1))`
-/

namespace A146743.P16416768155145122849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000196 (A146137 (n + 1)).toNat) (A146140 (n + 1))

end

end A146743.P16416768155145122849

/-! ## A146743.P18343044307680674639

`or(A147220(n+3), A294748(A147220(n+3)))`
-/

namespace A146743.P18343044307680674639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147220 (n + 3)) (A294748 (A147220 (n + 3)).toNat)

end

end A146743.P18343044307680674639

/-! ## A146743.P9211503556643608183

`(record[Δ[A212954(n+1)]]-n)*n+1`
-/

namespace A146743.P9211503556643608183
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212954 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)) * (n : ℤ) + 1

end

end A146743.P9211503556643608183

/-! ## A146743.P11726572075694550442

`∑[and(C(n, 2), A006362(2*n+1))]+1`
-/

namespace A146743.P11726572075694550442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (Nat.choose n 2 : ℤ) (A006362 (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A146743.P11726572075694550442

/-! ## A146743.P9776766757263703928

`A161179(A146177(n+1))`
-/

namespace A146743.P9776766757263703928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161179 (A146177 (n + 1)).toNat

end

end A146743.P9776766757263703928

/-!
# A146744: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1110-1111 pattern in any orientation.

The programs for A146744, there is no canonical definition to state claims against.
-/

/-! ## A146744.P3461180024075131234

`A162235(A095344(n+1))`
-/

namespace A146744.P3461180024075131234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162235 (A095344 (n + 1)).toNat

end

end A146744.P3461180024075131234

/-! ## A146744.P17744222405937386409

`A357705(A283785(n+1))`
-/

namespace A146744.P17744222405937386409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357705 (A283785 (n + 1)).toNat

end

end A146744.P17744222405937386409

/-! ## A146744.P3705414691492120561

`A312304(A172519(n+1))%A250120(A312326(n))`
-/

namespace A146744.P3705414691492120561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A312304 (A172519 (n + 1)).toNat) (A250120 (A312326 n).toNat)

end

end A146744.P3705414691492120561

/-!
# A146745: Coefficients of Pascal's triangle polynomial minus MacMahon polynomial A060187 with minus the first and last row terms and powers of x divided out: f(n)=3^n - 2*n - 1; q(x,n)=2^n*(1 - x)^(n + 1)* LerchPhi[x, -n, 1/2]; p(x,n)=((q[x, n] - (x + 1)^n)/x - f[n] - f[n]*x^(n - 2))/x.

The programs for A146745, there is no canonical definition to state claims against.
-/

/-! ## A146745.P2624973143541889810

`A146568(lt[A225117(n), A177429(n)]+1)`
-/

namespace A146745.P2624973143541889810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225117 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177429 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146568 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A146745.P2624973143541889810

/-!
# A146748: Numbers of the form j^k * k^j, where j,k > 1.

The programs for A146748, there is no canonical definition to state claims against.
-/

/-! ## A146748.P18158176493102977871

`A066800(A005159(n))*A326709(n+1)`
-/

namespace A146748.P18158176493102977871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066800 (A005159 n).toNat * A326709 (n + 1)

end

end A146748.P18158176493102977871

/-!
# A146749: Coefficients of the Pascal sequence minus the Eulerian numbers: q(x,n)= = (1 - x)^(n + 1)*PolyLog[ -n, x]; p(x,n) = (q(x, n)/x - (x + 1)^(n - 1))/x.

The programs for A146749, there is no canonical definition to state claims against.
-/

/-! ## A146749.P13784111979069331435

`A014449(n+1)-(A014430(n)+1)`
-/

namespace A146749.P13784111979069331435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014449 (n + 1) - (A014430 n + 1)

end

end A146749.P13784111979069331435

/-! ## A146749.P13952675179738762719

`A014449(n+1)-A180986(n+1)`
-/

namespace A146749.P13952675179738762719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014449 (n + 1) - A180986 (n + 1)

end

end A146749.P13952675179738762719

/-! ## A146749.P14771265137294511498

`A014449(n+1)-A014410(n+2)`
-/

namespace A146749.P14771265137294511498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014449 (n + 1) - A014410 (n + 2)

end

end A146749.P14771265137294511498

/-! ## A146749.P14375892268266594699

`sqrt(A014732(n+1))-A014410(n+2)`
-/

namespace A146749.P14375892268266594699
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014732 (n + 1) : ℝ) - (A014410 (n + 2) : ℝ)

end

end A146749.P14375892268266594699

/-! ## A146749.P7724786238961016238

`A014449(n+1)-sqrt(A014719(n+2))`
-/

namespace A146749.P7724786238961016238
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A014449 (n + 1) : ℝ) - Real.sqrt (A014719 (n + 2) : ℝ)

end

end A146749.P7724786238961016238

/-!
# A146750: Coefficients of the Pascal sequence minus the Eulerian numbers with first and last columns subtracted: f(n)=2^n - 2n; q(x,n)= = (1 - x)^(n + 1)*PolyLog[ -n, x]; p(x,n) = ((q(x, n)/x - (x + 1)^(n - 1))/x - f[n] - f[n]*x^(n - 3))/x.

The programs for A146750, there is no canonical definition to state claims against.
-/

/-! ## A146750.P1644374656364818439

`2*A290448(lt[1, A004197(n)])`
-/

namespace A146750.P1644374656364818439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004197 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A290448 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A146750.P1644374656364818439

/-! ## A146750.P2094435655000841649

`filter[A146749(n+3), A288520(#)]`
-/

namespace A146750.P2094435655000841649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146749 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288520 (f1 j).toNat = 1) n)

end

end A146750.P2094435655000841649

/-!
# A146751: Coefficients of a new recursive polynomial: a = 11; b = 19; c = -8; r(x,n)=(a*x + b)*r(x, n - 1) + c*r(x, n - 2).

The programs for A146751, there is no canonical definition to state claims against.
-/

/-! ## A146751.P7556353185496326326

`A209969(n+1)+A123431(A188881(n+1))`
-/

namespace A146751.P7556353185496326326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209969 (n + 1) + A123431 (A188881 (n + 1)).toNat

end

end A146751.P7556353185496326326

/-! ## A146751.P8888027341973412204

`A123431(A188881(n+1))+A209848(n+1)-A209829(n+1)`
-/

namespace A146751.P8888027341973412204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123431 (A188881 (n + 1)).toNat + (A209848 (n + 1) - A209829 (n + 1))

end

end A146751.P8888027341973412204

/-!
# A146753: a(n) = denominator((1/2)*(1 + Product_{k=0..n-1} 2*(1 + 3*k)/(5 + 6*k))).

The programs for A146753, there is no canonical definition to state claims against.
-/

/-! ## A146753.P7535853571894933993

`2*A349161(3*A349161(a(n-1)))` with `a(0)=1`
-/

namespace A146753.P7535853571894933993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A349161 (3 * A349161 (a (n - 1)).toNat).toNat

end

end A146753.P7535853571894933993

/-!
# A146755: Alliterative numbers: Positive integers n such that all words in n's name begin with the same letter; ignore numbers with one-word names.

The programs for A146755, there is no canonical definition to state claims against.
-/

/-! ## A146755.P10634952483585287064

`eq[2, A351653(n-A103181(n))]`
-/

namespace A146755.P10634952483585287064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351653 ((n : ℤ) - A103181 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A146755.P10634952483585287064

/-! ## A146755.P6555965262470481017

`eq[A257588(A106746(n)), A259567(n)]`
-/

namespace A146755.P6555965262470481017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257588 (A106746 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259567 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A146755.P6555965262470481017

/-! ## A146755.P9056162532489064207

`lt[A259567(n), A107846(A106747(n))]`
-/

namespace A146755.P9056162532489064207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259567 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A106747 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A146755.P9056162532489064207

/-!
# A146757: Number of primes p < 10^n such that s - p is prime, where s is the next square greater than p.

The programs for A146757, there is no canonical definition to state claims against.
-/

/-! ## A146757.P9926055887074159218

`A026785(n+2)+A000005(A317546(3*n+1))`
-/

namespace A146757.P9926055887074159218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026785 (n + 2) + A000005 (A317546 (3 * n + 1)).toNat

end

end A146757.P9926055887074159218

/-!
# A146758: Last prime subtrahend at 10^n in A146757.

The programs for A146758, there is no canonical definition to state claims against.
-/

/-! ## A146758.P5086086551407262060

`A000040(A057793(n+1)-A224918(n+1))`
-/

namespace A146758.P5086086551407262060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A057793 (n + 1) - A224918 (n + 1)).toNat

end

end A146758.P5086086551407262060

/-!
# A146759: Number of primes p < 10^n such that c - p is prime, where c is the next cube greater than p.

The programs for A146759, there is no canonical definition to state claims against.
-/

/-! ## A146759.P13986179827598209372

`A213363(A059182(n+1))+A000400(n)`
-/

namespace A146759.P13986179827598209372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213363 (A059182 (n + 1)).toNat + A000400 n

end

end A146759.P13986179827598209372

/-!
# A146761: Period 6: repeat [0, 0, 6, 6, 3, 3].

The programs for A146761, the canonical program `A146761.P2499493355366120269` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146761 has offset 0).

The definition of A146761 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A146761.anchor (n : ℕ) : A146761 n = [0, 0, 6, 6, 3, 3].getD (n % 6) 0` in `Proof.A146.A146761`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146761.P2499493355366120269

`a(n-1)-a(n-2)+a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=6, a(4)=3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146761

/-- `a(n-1)-a(n-2)+a(n-3)-a(n-4)+a(n-5)` -/
def P2499493355366120269.Spec : Prop :=
  ∀ n, P2499493355366120269.a n = A146761 n

theorem P2499493355366120269.correct : P2499493355366120269.Spec := by
  intro n
  simp only [A146761]

end A146761

/-!
# A146762: Terms of A061039 that are multiple of 10, in the order in which they appear.

The programs for A146762, the canonical program `A146762.P10012972820318630194` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146762 has offset 1).

The definition of A146762 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146762.P10012972820318630194

`A144448(A047219(1+n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146762

/-- `A144448(A047219(1+n))` -/
def P10012972820318630194.Spec : Prop :=
  ∀ n, P10012972820318630194.a n = A146762 (n + 1)

theorem P10012972820318630194.correct : P10012972820318630194.Spec := by
  intro n
  simp only [A146762, Nat.add_sub_cancel]

end A146762

/-! ## A146762.P6945112962165667831

`A061039(A063226(n+1))`
-/

namespace A146762.P6945112962165667831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061039 (A063226 (n + 1)).toNat

end

end A146762.P6945112962165667831

namespace A146762

/-- `A061039(A063226(n+1))` -/
def P6945112962165667831.Spec : Prop :=
  ∀ n, P6945112962165667831.a n = A146762 (n + 1)

end A146762

/-! ## A146762.P9115507895729416910

`filter[A144448(n+1), A079998(#)]`
-/

namespace A146762.P9115507895729416910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144448 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079998 (f1 j).toNat = 1) n)

end

end A146762.P9115507895729416910

namespace A146762

/-- `filter[A144448(n+1), A079998(#)]` -/
def P9115507895729416910.Spec : Prop :=
  ∀ n, P9115507895729416910.a n = A146762 (n + 1)

end A146762

/-! ## A146762.P2367462109473593341

`filter[A061039(2*n+3), A079998(#)]`
-/

namespace A146762.P2367462109473593341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061039 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079998 (f1 j).toNat = 1) n)

end

end A146762.P2367462109473593341

namespace A146762

/-- `filter[A061039(2*n+3), A079998(#)]` -/
def P2367462109473593341.Spec : Prop :=
  ∀ n, P2367462109473593341.a n = A146762 (n + 1)

end A146762

/-!
# A146763: Rank of terms ending in 0 in A061039.

The programs for A146763, the canonical program `A146763.P7672107579147738351` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146763 has offset 0).

The definition of A146763 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146763.P7672107579147738351

`5*n-n%2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146763

/-- `5*n-n%2` -/
def P7672107579147738351.Spec : Prop :=
  ∀ n, P7672107579147738351.a n = A146763 n

theorem P7672107579147738351.correct : P7672107579147738351.Spec := by
  intro n
  simp only [A146763]

end A146763

/-! ## A146763.P7551499205581583957

`ogf((4x+6x^2)/(1-x-x^2+x^3))`
-/

namespace A146763.P7551499205581583957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 6] [1, -1, -1, 1] n

end

end A146763.P7551499205581583957

namespace A146763

/-- `ogf((4x+6x^2)/(1-x-x^2+x^3))` -/
def P7551499205581583957.Spec : Prop :=
  ∀ n, P7551499205581583957.a n = A146763 n

/-- Found by the tactic `generating_function`. -/
theorem P7551499205581583957.correct : P7551499205581583957.Spec := by
  sequence_tactic Tactics.generating_function [A146763] [A146763.P7551499205581583957.a, A146763.P7672107579147738351.a] [] {numerator := [0, 4, 6], denominator := [1, -1, -1, 1], expansion := "program", features := []}

end A146763

/-! ## A146763.P10237969465490016599

`10*n-6-a(n-1)` with `a(0)=0`
-/

namespace A146763.P10237969465490016599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (10 * n : ℤ) - 6 - a (n - 1)

end

end A146763.P10237969465490016599

namespace A146763

/-- `10*n-6-a(n-1)` -/
def P10237969465490016599.Spec : Prop :=
  ∀ n, P10237969465490016599.a n = A146763 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10237969465490016599.correct : P10237969465490016599.Spec := by
  sequence_tactic Tactics.keepers_merged [A146763] [A146763.P10237969465490016599.a, A146763.P7672107579147738351.a] []

end A146763

/-! ## A146763.P8702859625592020182

`and(5*n, -2)`
-/

namespace A146763.P8702859625592020182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (5 * n : ℤ) (-2)

end

end A146763.P8702859625592020182

namespace A146763

/-- `and(5*n, -2)` -/
def P8702859625592020182.Spec : Prop :=
  ∀ n, P8702859625592020182.a n = A146763 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P8702859625592020182.correct : P8702859625592020182.Spec := by
  sequence_tactic Tactics.bitwise_constants [A146763] [A146763.P8702859625592020182.a, A146763.P7672107579147738351.a] []

end A146763

/-! ## A146763.P4897431144560976979

`or(1, 5*n)-1`
-/

namespace A146763.P4897431144560976979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (5 * n) : ℤ) - 1

end

end A146763.P4897431144560976979

namespace A146763

/-- `or(1, 5*n)-1` -/
def P4897431144560976979.Spec : Prop :=
  ∀ n, P4897431144560976979.a n = A146763 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P4897431144560976979.correct : P4897431144560976979.Spec := by
  sequence_tactic Tactics.bitwise_constants [A146763] [A146763.P4897431144560976979.a, A146763.P7672107579147738351.a] []

end A146763

/-! ## A146763.P3376341076345302928

`xor(1, or(1, 5*n))`
-/

namespace A146763.P3376341076345302928
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.lor 1 (5 * n))

end

end A146763.P3376341076345302928

namespace A146763

/-- `xor(1, or(1, 5*n))` -/
def P3376341076345302928.Spec : Prop :=
  ∀ n, (P3376341076345302928.a n : ℤ) = A146763 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P3376341076345302928.correct : P3376341076345302928.Spec := by
  sequence_tactic Tactics.bitwise_constants [A146763] [A146763.P3376341076345302928.a, A146763.P7672107579147738351.a] []

end A146763

/-! ## A146763.P15442531698535838043

`a(n-2)+10` with `a(0)=0, a(1)=4`
-/

namespace A146763.P15442531698535838043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 4] fun n a =>
  a (n - 2) + 10

end

end A146763.P15442531698535838043

namespace A146763

/-- `a(n-2)+10` -/
def P15442531698535838043.Spec : Prop :=
  ∀ n, (P15442531698535838043.a n : ℤ) = A146763 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15442531698535838043.correct : P15442531698535838043.Spec := by
  sequence_tactic Tactics.keepers_merged [A146763] [A146763.P15442531698535838043.a, A146763.P7672107579147738351.a] []

end A146763

/-! ## A146763.P10791637886464630481

`2*floor(5*n/2)`
-/

namespace A146763.P10791637886464630481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊5 * ((n : ℚ) / 2)⌋

end

end A146763.P10791637886464630481

namespace A146763

/-- `2*floor(5*n/2)` -/
def P10791637886464630481.Spec : Prop :=
  ∀ n, P10791637886464630481.a n = A146763 n

/-- Found by the tactic `floor_residues`. -/
theorem P10791637886464630481.correct : P10791637886464630481.Spec := by
  sequence_tactic Tactics.floor_residues [A146763] [A146763.P10791637886464630481.a, A146763.P7672107579147738351.a] []

end A146763

/-! ## A146763.P13129340164183589889

`fp[(or(1, n)+1)/5]`
-/

namespace A146763.P13129340164183589889
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n + 1 : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A146763.P13129340164183589889

namespace A146763

/-- `fp[(or(1, n)+1)/5]` -/
def P13129340164183589889.Spec : Prop :=
  ∀ n, (P13129340164183589889.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P10969846012446421028

`fp[(xor(1, n)+1)/5]`
-/

namespace A146763.P10969846012446421028
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 n + 1 : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A146763.P10969846012446421028

namespace A146763

/-- `fp[(xor(1, n)+1)/5]` -/
def P10969846012446421028.Spec : Prop :=
  ∀ n, (P10969846012446421028.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P17686179715387136499

`fp[or(3, 2*n)/10]`
-/

namespace A146763.P17686179715387136499
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 (2 * n) : ℚ) / 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A146763.P17686179715387136499

namespace A146763

/-- `fp[or(3, 2*n)/10]` -/
def P17686179715387136499.Spec : Prop :=
  ∀ n, (P17686179715387136499.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P5720022565848635860

`fp[xor(3, 2*n)/10]`
-/

namespace A146763.P5720022565848635860
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 (2 * n) : ℚ) / 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A146763.P5720022565848635860

namespace A146763

/-- `fp[xor(3, 2*n)/10]` -/
def P5720022565848635860.Spec : Prop :=
  ∀ n, (P5720022565848635860.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P1286649189146078292

`comp[or(2, n)]+3*n`
-/

namespace A146763.P1286649189146078292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 3 * n

end

end A146763.P1286649189146078292

namespace A146763

/-- `comp[or(2, n)]+3*n` -/
def P1286649189146078292.Spec : Prop :=
  ∀ n, (P1286649189146078292.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P6919066781474221345

`fp[(gcd(2, n)+n)/5]`
-/

namespace A146763.P6919066781474221345
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n + n : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A146763.P6919066781474221345

namespace A146763

/-- `fp[(gcd(2, n)+n)/5]` -/
def P6919066781474221345.Spec : Prop :=
  ∀ n, (P6919066781474221345.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P11892636777919612847

`∑[2*∑{d}[n, C(2, #)]]`
-/

namespace A146763.P11892636777919612847
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ d ∈ Nat.divisors (f2 n), Nat.choose 2 d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146763.P11892636777919612847

namespace A146763

/-- `∑[2*∑{d}[n, C(2, #)]]` -/
def P11892636777919612847.Spec : Prop :=
  ∀ n, (P11892636777919612847.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P13141416925499481732

`fp[-(xor(n, -2)/5)]`
-/

namespace A146763.P13141416925499481732
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((Int.xor (n : ℤ) (-2) : ℚ) / 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A146763.P13141416925499481732

namespace A146763

/-- `fp[-(xor(n, -2)/5)]` -/
def P13141416925499481732.Spec : Prop :=
  ∀ n, (P13141416925499481732.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P181535674437545393

`∑[abs(a(n-2))]` with `a(0)=0, a(1)=4, a(2)=6`
-/

namespace A146763.P181535674437545393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4, 6] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146763.P181535674437545393

namespace A146763

/-- `∑[abs(a(n-2))]` -/
def P181535674437545393.Spec : Prop :=
  ∀ n, (P181535674437545393.a n : ℤ) = A146763 n

/-- Found by the tactic `keepers_merged`. -/
theorem P181535674437545393.correct : P181535674437545393.Spec := by
  sequence_tactic Tactics.keepers_merged [A146763] [A146763.P181535674437545393.f1, A146763.P181535674437545393.a, A146763.P7672107579147738351.a] []

end A146763

/-! ## A146763.P10366328589630457674

`∑[10-a(n-1)]` with `a(0)=0, a(1)=4`
-/

namespace A146763.P10366328589630457674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146763.P10366328589630457674

namespace A146763

/-- `∑[10-a(n-1)]` -/
def P10366328589630457674.Spec : Prop :=
  ∀ n, P10366328589630457674.a n = A146763 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10366328589630457674.correct : P10366328589630457674.Spec := by
  sequence_tactic Tactics.keepers_merged [A146763] [A146763.P10366328589630457674.f1, A146763.P10366328589630457674.a, A146763.P7672107579147738351.a] []

end A146763

/-! ## A146763.P732611045204432425

`xor(5*n, (n+2)%2)`
-/

namespace A146763.P732611045204432425
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (5 * n) ((n + 2) % 2)

end

end A146763.P732611045204432425

namespace A146763

/-- `xor(5*n, (n+2)%2)` -/
def P732611045204432425.Spec : Prop :=
  ∀ n, (P732611045204432425.a n : ℤ) = A146763 n

end A146763

/-! ## A146763.P3981729761777915247

`filter[2*n, C(4, #%5)]`
-/

namespace A146763.P3981729761777915247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.choose 4 (f1 j % 5) = 1) n)

end

end A146763.P3981729761777915247

namespace A146763

/-- `filter[2*n, C(4, #%5)]` -/
def P3981729761777915247.Spec : Prop :=
  ∀ n, (P3981729761777915247.a n : ℤ) = A146763 n

end A146763

/-!
# A146764: Primes not in A075255.

The programs for A146764, there is no canonical definition to state claims against.
-/

/-! ## A146764.P3159835936771935237

`p?[comp[n-A107463(n)]]`
-/

namespace A146764.P3159835936771935237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A107463 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A146764.P3159835936771935237

/-! ## A146764.P7618097107766767599

`eq[A067565(n+1), A067566(n+1)]+1`
-/

namespace A146764.P7618097107766767599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067565 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067566 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A146764.P7618097107766767599

/-! ## A146764.P15200033087218044151

`A006512(lt[A369227(3*n+5), A039692(n+1)])`
-/

namespace A146764.P15200033087218044151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369227 (3 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039692 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A146764.P15200033087218044151

/-!
# A146765: Triangle read by rows: expansion of p(x,n)=If[n == 0, 1, (x + 1)^n + 2^(n - 1)*Sum[Binomial[n, m]*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146765, the canonical program `A146765.P9238956451817701903` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146765 has offset 0).

The definition of A146765 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146765.P9238956451817701903

`2*A146766(n)-A007318(n)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A146765

/-- `2*A146766(n)-A007318(n)` -/
def P9238956451817701903.Spec : Prop :=
  ∀ n, P9238956451817701903.a n = A146765 n

theorem P9238956451817701903.correct : P9238956451817701903.Spec := by
  intro n
  simp only [A146765]

end A146765

/-! ## A146765.P16013528420742690172

`2*A146766(n)-abs(A108086(n))`
-/

namespace A146765.P16013528420742690172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146766 n - |A108086 n|

end

end A146765.P16013528420742690172

namespace A146765

/-- `2*A146766(n)-abs(A108086(n))` -/
def P16013528420742690172.Spec : Prop :=
  ∀ n, P16013528420742690172.a n = A146765 n

end A146765

/-! ## A146765.P13352950658690711187

`2*A146766(n)-abs(A117440(n))`
-/

namespace A146765.P13352950658690711187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146766 n - |A117440 n|

end

end A146765.P13352950658690711187

namespace A146765

/-- `2*A146766(n)-abs(A117440(n))` -/
def P13352950658690711187.Spec : Prop :=
  ∀ n, P13352950658690711187.a n = A146765 n

end A146765

/-! ## A146765.P8800283370060415551

`2*A146766(n)-abs(A130595(n))`
-/

namespace A146765.P8800283370060415551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146766 n - |A130595 n|

end

end A146765.P8800283370060415551

namespace A146765

/-- `2*A146766(n)-abs(A130595(n))` -/
def P8800283370060415551.Spec : Prop :=
  ∀ n, P8800283370060415551.a n = A146765 n

end A146765

/-! ## A146765.P4319229137945130925

`2*A146766(n)-Δ[A102363(n)]`
-/

namespace A146765.P4319229137945130925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146766 n - (f1 (n + 1) - f1 n)

end

end A146765.P4319229137945130925

namespace A146765

/-- `2*A146766(n)-Δ[A102363(n)]` -/
def P4319229137945130925.Spec : Prop :=
  ∀ n, P4319229137945130925.a n = A146765 n

end A146765

/-! ## A146765.P15084336871462520637

`2*A146766(n)-(A014473(n)+1)`
-/

namespace A146765.P15084336871462520637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146766 n - (A014473 n + 1)

end

end A146765.P15084336871462520637

namespace A146765

/-- `2*A146766(n)-(A014473(n)+1)` -/
def P15084336871462520637.Spec : Prop :=
  ∀ n, P15084336871462520637.a n = A146765 n

end A146765

/-! ## A146765.P9481129315072134278

`A007318(n)+A038208(n)%A256890(n)`
-/

namespace A146765.P9481129315072134278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + Int.tmod (A038208 n) (A256890 n)

end

end A146765.P9481129315072134278

namespace A146765

/-- `A007318(n)+A038208(n)%A256890(n)` -/
def P9481129315072134278.Spec : Prop :=
  ∀ n, P9481129315072134278.a n = A146765 n

end A146765

/-! ## A146765.P16504185463360564309

`A007318(n)*A005408(A113402(n+1)%A174690(n))`
-/

namespace A146765.P16504185463360564309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A005408 (Int.tmod (A113402 (n + 1)) (A174690 n)).toNat

end

end A146765.P16504185463360564309

namespace A146765

/-- `A007318(n)*A005408(A113402(n+1)%A174690(n))` -/
def P16504185463360564309.Spec : Prop :=
  ∀ n, P16504185463360564309.a n = A146765 n

end A146765

/-!
# A146766: Triangle read by rows: expansion of p(x,n)=If[n == 0, 1, (x + 1)^n + 2^(n - 2)*Sum[Binomial[n, m]*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146766, the canonical program `A146766.P17458479349599861697` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146766 has offset 0).

The definition of A146766 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146766.P17458479349599861697

`2*A146767(n)-A007318(n)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A146766

/-- `2*A146767(n)-A007318(n)` -/
def P17458479349599861697.Spec : Prop :=
  ∀ n, P17458479349599861697.a n = A146766 n

theorem P17458479349599861697.correct : P17458479349599861697.Spec := by
  intro n
  simp only [A146766]

end A146766

/-! ## A146766.P17809126683930055172

`2*A146767(n)-sqrt(A008459(n))`
-/

namespace A146766.P17809126683930055172
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * A146767 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A146766.P17809126683930055172

namespace A146766

/-- `2*A146767(n)-sqrt(A008459(n))` -/
def P17809126683930055172.Spec : Prop :=
  ∀ n, P17809126683930055172.a n = (A146766 n : ℝ)

end A146766

/-! ## A146766.P16780322529085487299

`2*A146767(n)-Δ[A102363(n)]`
-/

namespace A146766.P16780322529085487299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146767 n - (f1 (n + 1) - f1 n)

end

end A146766.P16780322529085487299

namespace A146766

/-- `2*A146767(n)-Δ[A102363(n)]` -/
def P16780322529085487299.Spec : Prop :=
  ∀ n, P16780322529085487299.a n = A146766 n

end A146766

/-! ## A146766.P2021285063714843444

`2*A146767(n)-(A014473(n)+1)`
-/

namespace A146766.P2021285063714843444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146767 n - (A014473 n + 1)

end

end A146766.P2021285063714843444

namespace A146766

/-- `2*A146767(n)-(A014473(n)+1)` -/
def P2021285063714843444.Spec : Prop :=
  ∀ n, P2021285063714843444.a n = A146766 n

end A146766

/-! ## A146766.P1356133270573081681

`A007318(n)*A004273(A154221(n))`
-/

namespace A146766.P1356133270573081681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A004273 (A154221 n).toNat

end

end A146766.P1356133270573081681

namespace A146766

/-- `A007318(n)*A004273(A154221(n))` -/
def P1356133270573081681.Spec : Prop :=
  ∀ n, P1356133270573081681.a n = A146766 n

end A146766

/-! ## A146766.P9407918926381247598

`Δ[A102363(n)]*A004273(A154221(n))`
-/

namespace A146766.P9407918926381247598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A004273 (A154221 n).toNat

end

end A146766.P9407918926381247598

namespace A146766

/-- `Δ[A102363(n)]*A004273(A154221(n))` -/
def P9407918926381247598.Spec : Prop :=
  ∀ n, P9407918926381247598.a n = A146766 n

end A146766

/-! ## A146766.P850566807247030503

`A028326(n)/2*A004273(A154221(n))`
-/

namespace A146766.P850566807247030503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 * (A004273 (A154221 n).toNat : ℚ)

end

end A146766.P850566807247030503

namespace A146766

/-- `A028326(n)/2*A004273(A154221(n))` -/
def P850566807247030503.Spec : Prop :=
  ∀ n, P850566807247030503.a n = (A146766 n : ℚ)

end A146766

/-! ## A146766.P9936993010526024339

`2*A146767(n)-A004526(A028326(n))`
-/

namespace A146766.P9936993010526024339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146767 n - A004526 (A028326 n).toNat

end

end A146766.P9936993010526024339

namespace A146766

/-- `2*A146767(n)-A004526(A028326(n))` -/
def P9936993010526024339.Spec : Prop :=
  ∀ n, P9936993010526024339.a n = A146766 n

end A146766

/-! ## A146766.P17143315183320568710

`A004273(A154221(n))*A004526(A028326(n))`
-/

namespace A146766.P17143315183320568710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A154221 n).toNat * A004526 (A028326 n).toNat

end

end A146766.P17143315183320568710

namespace A146766

/-- `A004273(A154221(n))*A004526(A028326(n))` -/
def P17143315183320568710.Spec : Prop :=
  ∀ n, P17143315183320568710.a n = A146766 n

end A146766

/-!
# A146767: Triangle read by rows: expansion of p(x,n)=If[n == 0, 1, (x + 1)^n + 2^(n - 3)*Sum[Binomial[n, m]*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146767, the canonical program `A146767.P8872630246576523177` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146767 has offset 0).

The definition of A146767 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146767.P8872630246576523177

`A007318(n)*A154221(n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A146767

/-- `A007318(n)*A154221(n)` -/
def P8872630246576523177.Spec : Prop :=
  ∀ n, P8872630246576523177.a n = A146767 n

theorem P8872630246576523177.correct : P8872630246576523177.Spec := by
  intro n
  simp only [A146767]

end A146767

/-! ## A146767.P4816715527751923

`abs(A108086(n)*A154221(n))`
-/

namespace A146767.P4816715527751923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n * A154221 n|

end

end A146767.P4816715527751923

namespace A146767

/-- `abs(A108086(n)*A154221(n))` -/
def P4816715527751923.Spec : Prop :=
  ∀ n, P4816715527751923.a n = A146767 n

end A146767

/-! ## A146767.P11285219845451052436

`abs(A117440(n)*A154221(n))`
-/

namespace A146767.P11285219845451052436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 n * A154221 n|

end

end A146767.P11285219845451052436

namespace A146767

/-- `abs(A117440(n)*A154221(n))` -/
def P11285219845451052436.Spec : Prop :=
  ∀ n, P11285219845451052436.a n = A146767 n

end A146767

/-! ## A146767.P17462908322694841579

`abs(A130595(n)*A154221(n))`
-/

namespace A146767.P17462908322694841579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n * A154221 n|

end

end A146767.P17462908322694841579

namespace A146767

/-- `abs(A130595(n)*A154221(n))` -/
def P17462908322694841579.Spec : Prop :=
  ∀ n, P17462908322694841579.a n = A146767 n

end A146767

/-! ## A146767.P15885792162521613089

`sqrt(A008459(n))*A154221(n)`
-/

namespace A146767.P15885792162521613089
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A154221 n : ℝ)

end

end A146767.P15885792162521613089

namespace A146767

/-- `sqrt(A008459(n))*A154221(n)` -/
def P15885792162521613089.Spec : Prop :=
  ∀ n, P15885792162521613089.a n = (A146767 n : ℝ)

end A146767

/-! ## A146767.P6932295824988666687

`Δ[A102363(n)]*A154221(n)`
-/

namespace A146767.P6932295824988666687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A154221 n

end

end A146767.P6932295824988666687

namespace A146767

/-- `Δ[A102363(n)]*A154221(n)` -/
def P6932295824988666687.Spec : Prop :=
  ∀ n, P6932295824988666687.a n = A146767 n

end A146767

/-! ## A146767.P3591745963122216389

`(A146766(n)+A007318(n))/2`
-/

namespace A146767.P3591745963122216389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146766 n + A007318 n : ℚ) / 2

end

end A146767.P3591745963122216389

namespace A146767

/-- `(A146766(n)+A007318(n))/2` -/
def P3591745963122216389.Spec : Prop :=
  ∀ n, P3591745963122216389.a n = (A146767 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3591745963122216389.correct : P3591745963122216389.Spec := by
  sequence_tactic Tactics.unfold_references [A146767] [A146767.P3591745963122216389.a, A146767.P8872630246576523177.a] [A007318, A007318.P11755526479805562006.a, A146766, A146766.P17458479349599861697.a, A154221, A154221.P5455517007548933589.a, A034008, A034008.P3865077651518371232.a, A318274, A318274.P2677241247150053118.f1, A318274.P2677241247150053118.a, A023531, A023531.P13036811505051547859.a, A103452, A103452.P3230523001495895955.f1, A103452.P3230523001495895955.a, A010054, A010054.P18347828677204923252.a] {features := ["choose"]}

end A146767

/-! ## A146767.P2787989925865449102

`2*A146769(n)-A007318(n)`
-/

namespace A146767.P2787989925865449102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146769 n - A007318 n

end

end A146767.P2787989925865449102

namespace A146767

/-- `2*A146769(n)-A007318(n)` -/
def P2787989925865449102.Spec : Prop :=
  ∀ n, P2787989925865449102.a n = A146767 n

end A146767

/-! ## A146767.P4364800889038690015

`A028326(n)/2*A154221(n)`
-/

namespace A146767.P4364800889038690015
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 * (A154221 n : ℚ)

end

end A146767.P4364800889038690015

namespace A146767

/-- `A028326(n)/2*A154221(n)` -/
def P4364800889038690015.Spec : Prop :=
  ∀ n, P4364800889038690015.a n = (A146767 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4364800889038690015.correct : P4364800889038690015.Spec := by
  sequence_tactic Tactics.unfold_references [A146767] [A146767.P4364800889038690015.a, A146767.P8872630246576523177.a] [A007318, A007318.P11755526479805562006.a, A028326, A028326.P7676793339942299677.a, A154221, A154221.P5455517007548933589.a, A034008, A034008.P3865077651518371232.a, A318274, A318274.P2677241247150053118.f1, A318274.P2677241247150053118.a, A023531, A023531.P13036811505051547859.a, A103452, A103452.P3230523001495895955.f1, A103452.P3230523001495895955.a, A010054, A010054.P18347828677204923252.a] {features := ["choose"]}

end A146767

/-! ## A146767.P3440398397470111019

`A004525(A028326(n))*A154221(n)`
-/

namespace A146767.P3440398397470111019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A028326 n).toNat * A154221 n

end

end A146767.P3440398397470111019

namespace A146767

/-- `A004525(A028326(n))*A154221(n)` -/
def P3440398397470111019.Spec : Prop :=
  ∀ n, P3440398397470111019.a n = A146767 n

end A146767

/-!
# A146768: a(n) is the number k such that 2^(2k+1)-1 = A000668(n+1).

The programs for A146768, there is no canonical definition to state claims against.
-/

/-! ## A146768.P16460204750503026895

`(A000043(n+2)-1)/2`
-/

namespace A146768.P16460204750503026895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000043 (n + 2) - 1 : ℚ) / 2

end

end A146768.P16460204750503026895

/-! ## A146768.P11649052125548702616

`A138576(1+n)-1`
-/

namespace A146768.P11649052125548702616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138576 (1 + n) - 1

end

end A146768.P11649052125548702616

/-! ## A146768.P11905292054841191153

`1+A139481(n+2)`
-/

namespace A146768.P11905292054841191153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A139481 (n + 2)

end

end A146768.P11905292054841191153

/-! ## A146768.P10562704196733987314

`A090748(2+n)/2`
-/

namespace A146768.P10562704196733987314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090748 (2 + n) : ℚ) / 2

end

end A146768.P10562704196733987314

/-! ## A146768.P2567955405384671046

`floor(A174265(n+1)/2)`
-/

namespace A146768.P2567955405384671046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A174265 (n + 1) : ℚ) / 2⌋

end

end A146768.P2567955405384671046

/-! ## A146768.P15732332313292802532

`A139480(n+2)/2+1`
-/

namespace A146768.P15732332313292802532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139480 (n + 2) : ℚ) / 2 + 1

end

end A146768.P15732332313292802532

/-! ## A146768.P13919146786807527638

`A139116(n+2)/A000043(n+2)`
-/

namespace A146768.P13919146786807527638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139116 (n + 2) : ℚ) / (A000043 (n + 2) : ℚ)

end

end A146768.P13919146786807527638

/-! ## A146768.P3605721740279356287

`A174265(n+1)%A138576(n+1)`
-/

namespace A146768.P3605721740279356287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A174265 (n + 1)) (A138576 (n + 1))

end

end A146768.P3605721740279356287

/-!
# A146769: Coefficients of polynomial P(n) by rows, with P(n) = (x+1)^n + 2^(n-3)*((x+1)^n - x^n - 1) for n > 0 and P(0) = 1.

The programs for A146769, the canonical program `A146769.P6734467019178264910` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146769 has offset 0).

The definition of A146769 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146769.P6734467019178264910

`(A146767(n)+A007318(n))/2`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A146769

/-- `(A146767(n)+A007318(n))/2` -/
def P6734467019178264910.Spec : Prop :=
  ∀ n, P6734467019178264910.a n = (A146769 n : ℚ)

end A146769

/-! ## A146769.P15296653937646563988

`(A146767(n)+sqrt(A008459(n)))/2`
-/

namespace A146769.P15296653937646563988
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A146767 n : ℝ) + Real.sqrt (A008459 n : ℝ)) / 2

end

end A146769.P15296653937646563988

namespace A146769

/-- `(A146767(n)+sqrt(A008459(n)))/2` -/
def P15296653937646563988.Spec : Prop :=
  ∀ n, P15296653937646563988.a n = (A146769 n : ℝ)

end A146769

/-! ## A146769.P14744643144508981143

`(A146767(n)+Δ[A102363(n)])/2`
-/

namespace A146769.P14744643144508981143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146767 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A146769.P14744643144508981143

namespace A146769

/-- `(A146767(n)+Δ[A102363(n)])/2` -/
def P14744643144508981143.Spec : Prop :=
  ∀ n, P14744643144508981143.a n = (A146769 n : ℚ)

end A146769

/-! ## A146769.P13912191978617737910

`(A146767(n)+A004526(A028326(n)))/2`
-/

namespace A146769.P13912191978617737910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146767 n + A004526 (A028326 n).toNat : ℚ) / 2

end

end A146769.P13912191978617737910

namespace A146769

/-- `(A146767(n)+A004526(A028326(n)))/2` -/
def P13912191978617737910.Spec : Prop :=
  ∀ n, P13912191978617737910.a n = (A146769 n : ℚ)

end A146769

/-! ## A146769.P14589867586964060090

`A014682(A146767(n)+A007318(n))`
-/

namespace A146769.P14589867586964060090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A146767 n + A007318 n).toNat

end

end A146769.P14589867586964060090

namespace A146769

/-- `A014682(A146767(n)+A007318(n))` -/
def P14589867586964060090.Spec : Prop :=
  ∀ n, P14589867586964060090.a n = A146769 n

end A146769

/-! ## A146769.P12398539097713966027

`A273943(A146767(n)+A007318(n))`
-/

namespace A146769.P12398539097713966027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A146767 n + A007318 n).toNat

end

end A146769.P12398539097713966027

namespace A146769

/-- `A273943(A146767(n)+A007318(n))` -/
def P12398539097713966027.Spec : Prop :=
  ∀ n, P12398539097713966027.a n = A146769 n

end A146769

/-!
# A146770: Triangle read by rows: expansion of p(x,n)=If[n == 0, 1, (x + 1)^n + Sum[Binomial[n-m, m]*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146770, there is no canonical definition to state claims against.
-/

/-! ## A146770.P16923348979205536667

`A137813(xor(3, A022167(n)))`
-/

namespace A146770.P16923348979205536667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137813 (Int.xor 3 (A022167 n)).toNat

end

end A146770.P16923348979205536667

/-! ## A146770.P7435455882314389461

`A049108(floor((A277945(n+1)+1)*sqrt(2)))`
-/

namespace A146770.P7435455882314389461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049108 ⌊(A277945 (n + 1) + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋.toNat

end

end A146770.P7435455882314389461

/-! ## A146770.P16153817714926048756

`A214868(n)+A001221(A158116(n))`
-/

namespace A146770.P16153817714926048756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214868 n + A001221 (A158116 n).toNat

end

end A146770.P16153817714926048756

/-! ## A146770.P8019637994975628745

`A221671(A099594(n))+A057526(A106314(n+1))`
-/

namespace A146770.P8019637994975628745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221671 (A099594 n).toNat + A057526 (A106314 (n + 1)).toNat

end

end A146770.P8019637994975628745

/-! ## A146770.P3463879797311122116

`A054725(A157274(n))`
-/

namespace A146770.P3463879797311122116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054725 (A157274 n).toNat

end

end A146770.P3463879797311122116

/-!
# A146771: Triangle read by rows: expansion of p(x,n)=If[n == 0, 1, (x + 1)^n + 2^(n-2)*Sum[Binomial[n-m, m]*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146771, there is no canonical definition to state claims against.
-/

/-! ## A146771.P9886655595669662533

`(A146772(n)+A007318(n))/2`
-/

namespace A146771.P9886655595669662533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146772 n + A007318 n : ℚ) / 2

end

end A146771.P9886655595669662533

/-! ## A146771.P8635115662477823707

`(A146772(n)+abs(A130595(n)))/2`
-/

namespace A146771.P8635115662477823707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146772 n + |A130595 n| : ℚ) / 2

end

end A146771.P8635115662477823707

/-! ## A146771.P10071422098097516646

`(A146772(n)+sqrt(A008459(n)))/2`
-/

namespace A146771.P10071422098097516646
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A146772 n : ℝ) + Real.sqrt (A008459 n : ℝ)) / 2

end

end A146771.P10071422098097516646

/-! ## A146771.P11577256086478222777

`floor((A146772(n)+A132749(n))/2)`
-/

namespace A146771.P11577256086478222777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A146772 n + A132749 n : ℚ) / 2⌋

end

end A146771.P11577256086478222777

/-! ## A146771.P11013188904414412996

`ceil((A146772(n)+A014473(n))/2)`
-/

namespace A146771.P11013188904414412996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A146772 n + A014473 n : ℚ) / 2⌉

end

end A146771.P11013188904414412996

/-! ## A146771.P9091770754007058188

`(A146772(n)+Δ[A102363(n)])/2`
-/

namespace A146771.P9091770754007058188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146772 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A146771.P9091770754007058188

/-! ## A146771.P15396074926562109422

`A014682(A146772(n)+A007318(n))`
-/

namespace A146771.P15396074926562109422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A146772 n + A007318 n).toNat

end

end A146771.P15396074926562109422

/-! ## A146771.P13176677230485909185

`A302042(A146772(n)+A132749(n))`
-/

namespace A146771.P13176677230485909185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (A146772 n + A132749 n).toNat

end

end A146771.P13176677230485909185

/-! ## A146771.P6142209632160673418

`A302032(A146772(n)+A007318(n))`
-/

namespace A146771.P6142209632160673418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302032 (A146772 n + A007318 n).toNat

end

end A146771.P6142209632160673418

/-!
# A146772: Triangle read by rows: expansion of p(x,n)=If[n == 0, 1, (x + 1)^n + 2^(n-1)*Sum[Binomial[n-m, m]*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146772, there is no canonical definition to state claims against.
-/

/-! ## A146772.P18359905610164845942

`2*A146771(n)-A007318(n)`
-/

namespace A146772.P18359905610164845942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146771 n - A007318 n

end

end A146772.P18359905610164845942

/-! ## A146772.P16874318828810455895

`(A146773(n)+A007318(n))/2`
-/

namespace A146772.P16874318828810455895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146773 n + A007318 n : ℚ) / 2

end

end A146772.P16874318828810455895

/-! ## A146772.P17556110860697744560

`2*A146771(n)-abs(A117440(n))`
-/

namespace A146772.P17556110860697744560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146771 n - |A117440 n|

end

end A146772.P17556110860697744560

/-! ## A146772.P927492713707863857

`2*A146771(n)-abs(A130595(n))`
-/

namespace A146772.P927492713707863857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146771 n - |A130595 n|

end

end A146772.P927492713707863857

/-! ## A146772.P4207739203040582516

`2*A146771(n)-Δ[A102363(n)]`
-/

namespace A146772.P4207739203040582516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146771 n - (f1 (n + 1) - f1 n)

end

end A146772.P4207739203040582516

/-! ## A146772.P8144889795815853138

`2*A146771(n)-(A014473(n)+1)`
-/

namespace A146772.P8144889795815853138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146771 n - (A014473 n + 1)

end

end A146772.P8144889795815853138

/-! ## A146772.P12548698514609287458

`A001057(A028326(n))+2*A146771(n)`
-/

namespace A146772.P12548698514609287458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A028326 n).toNat + 2 * A146771 n

end

end A146772.P12548698514609287458

/-! ## A146772.P9621423528986376398

`A005843(A146771(n))-A007318(n)`
-/

namespace A146772.P9621423528986376398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A146771 n).toNat - A007318 n

end

end A146772.P9621423528986376398

/-! ## A146772.P6410495997224034351

`A004273(A146771(n))-A014473(n)`
-/

namespace A146772.P6410495997224034351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A146771 n).toNat - A014473 n

end

end A146772.P6410495997224034351

/-! ## A146772.P17541534753931674965

`A005843(A146771(n))-abs(A117440(n))`
-/

namespace A146772.P17541534753931674965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A146771 n).toNat - |A117440 n|

end

end A146772.P17541534753931674965

/-!
# A146773: Triangle read by rows: expansion of p(x,n)=If[n == 0, 1, (x + 1)^n + 2^(n)*Sum[Binomial[n-m, m]*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146773, there is no canonical definition to state claims against.
-/

/-! ## A146773.P14919664066337315046

`2*A146772(n)-A007318(n)`
-/

namespace A146773.P14919664066337315046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146772 n - A007318 n

end

end A146773.P14919664066337315046

/-! ## A146773.P4384328855144605505

`(A146774(n)+A007318(n))/2`
-/

namespace A146773.P4384328855144605505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146774 n + A007318 n : ℚ) / 2

end

end A146773.P4384328855144605505

/-! ## A146773.P9564399383047494128

`2*A146772(n)-abs(A130595(n))`
-/

namespace A146773.P9564399383047494128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146772 n - |A130595 n|

end

end A146773.P9564399383047494128

/-! ## A146773.P1414032474568147724

`2*A146772(n)-sqrt(A008459(n))`
-/

namespace A146773.P1414032474568147724
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * A146772 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A146773.P1414032474568147724

/-! ## A146773.P13582648652886793204

`2*A146772(n)-Δ[A102363(n)]`
-/

namespace A146773.P13582648652886793204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146772 n - (f1 (n + 1) - f1 n)

end

end A146773.P13582648652886793204

/-! ## A146773.P16078205964536090182

`2*A146772(n)-A001057(A109128(n))`
-/

namespace A146773.P16078205964536090182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146772 n - A001057 (A109128 n).toNat

end

end A146773.P16078205964536090182

/-! ## A146773.P14645726381634172485

`A302042(A146774(n)+A132749(n))`
-/

namespace A146773.P14645726381634172485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (A146774 n + A132749 n).toNat

end

end A146773.P14645726381634172485

/-! ## A146773.P12519285595943506020

`A005843(A146772(n))-A007318(n)`
-/

namespace A146773.P12519285595943506020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A146772 n).toNat - A007318 n

end

end A146773.P12519285595943506020

/-! ## A146773.P288868963225939254

`A004273(A146772(n))-A014473(n)`
-/

namespace A146773.P288868963225939254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A146772 n).toNat - A014473 n

end

end A146773.P288868963225939254

/-!
# A146774: Triangle read by rows: expansion of p(x,n)=If[n == 0, 1, (x + 1)^n + 2^(n+1)*Sum[Binomial[n-m, m]*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146774, there is no canonical definition to state claims against.
-/

/-! ## A146774.P6711679078119508678

`2*A146773(n)-A007318(n)`
-/

namespace A146774.P6711679078119508678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146773 n - A007318 n

end

end A146774.P6711679078119508678

/-! ## A146774.P16323404018159670270

`2*A146773(n)-abs(A130595(n))`
-/

namespace A146774.P16323404018159670270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146773 n - |A130595 n|

end

end A146774.P16323404018159670270

/-! ## A146774.P15820267555311135799

`2*A146773(n)-sqrt(A008459(n))`
-/

namespace A146774.P15820267555311135799
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * A146773 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A146774.P15820267555311135799

/-! ## A146774.P1915514269114543612

`2*A146773(n)-Δ[A102363(n)]`
-/

namespace A146774.P1915514269114543612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146773 n - (f1 (n + 1) - f1 n)

end

end A146774.P1915514269114543612

/-! ## A146774.P3871552648344927059

`A096879(A171147(n+1))`
-/

namespace A146774.P3871552648344927059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096879 (A171147 (n + 1)).toNat

end

end A146774.P3871552648344927059

/-!
# A146775: Number of n X n binary arrays with all ones connected only in a 0010-1010-1111 pattern in any orientation.

The programs for A146775, there is no canonical definition to state claims against.
-/

/-! ## A146775.P5662996456996736729

`A146777(2*n+3)`
-/

namespace A146775.P5662996456996736729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146777 (2 * n + 3)

end

end A146775.P5662996456996736729

/-! ## A146775.P7434598885067289835

`A136406(A140189(A005117(n+1))²)`
-/

namespace A146775.P7434598885067289835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136406 (A140189 (A005117 (n + 1)).toNat ^ 2).toNat

end

end A146775.P7434598885067289835

/-!
# A146776: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 0010-1010-1111 pattern in any orientation.

The programs for A146776, there is no canonical definition to state claims against.
-/

/-! ## A146776.P18221657318011703489

`A152889(A152880(n+1))+A147202(n+1)`
-/

namespace A146776.P18221657318011703489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152889 (A152880 (n + 1)).toNat + A147202 (n + 1)

end

end A146776.P18221657318011703489

/-!
# A146777: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 0010-1010-1111 pattern in any orientation.

The programs for A146777, there is no canonical definition to state claims against.
-/

/-! ## A146777.P6328004839469047446

`A147203(A077168(n))`
-/

namespace A146777.P6328004839469047446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147203 (A077168 n).toNat

end

end A146777.P6328004839469047446

/-!
# A146778: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 0010-1010-1111 pattern in any orientation.

The programs for A146778, there is no canonical definition to state claims against.
-/

/-! ## A146778.P293472031949540636

`A146780(2*n+3)`
-/

namespace A146778.P293472031949540636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146780 (2 * n + 3)

end

end A146778.P293472031949540636

/-!
# A146779: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 0010-1010-1111 pattern in any orientation.

The programs for A146779, there is no canonical definition to state claims against.
-/

/-! ## A146779.P15221504425914261432

`A294748(A147417(n+1))+A045829(A270061(n))`
-/

namespace A146779.P15221504425914261432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294748 (A147417 (n + 1)).toNat + A045829 (A270061 n).toNat

end

end A146779.P15221504425914261432

/-! ## A146779.P1202519367441659384

`A146795(A043317(n+1))`
-/

namespace A146779.P1202519367441659384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146795 (A043317 (n + 1)).toNat

end

end A146779.P1202519367441659384

/-! ## A146779.P10064974964355400583

`A146835(A055648(n+1))`
-/

namespace A146779.P10064974964355400583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146835 (A055648 (n + 1)).toNat

end

end A146779.P10064974964355400583

/-! ## A146779.P2214529598122127669

`A089867(A146859(n+1))`
-/

namespace A146779.P2214529598122127669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (A146859 (n + 1)).toNat

end

end A146779.P2214529598122127669

/-! ## A146779.P10711212659177452781

`A146859(A132378(n+1))`
-/

namespace A146779.P10711212659177452781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146859 (A132378 (n + 1)).toNat

end

end A146779.P10711212659177452781

/-!
# A146780: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 0010-1010-1111 pattern in any orientation.

The programs for A146780, there is no canonical definition to state claims against.
-/

/-! ## A146780.P3858151163301354627

`A004438(A146796(n+1))`
-/

namespace A146780.P3858151163301354627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004438 (A146796 (n + 1)).toNat

end

end A146780.P3858151163301354627

/-! ## A146780.P8903045613932576284

`A038124(A147128(n+1))`
-/

namespace A146780.P8903045613932576284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038124 (A147128 (n + 1)).toNat

end

end A146780.P8903045613932576284

/-! ## A146780.P17966617644394200986

`A146860(A067033(n+1))`
-/

namespace A146780.P17966617644394200986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146860 (A067033 (n + 1)).toNat

end

end A146780.P17966617644394200986

/-! ## A146780.P12215175881525142303

`A101435(A146442(n+1))`
-/

namespace A146780.P12215175881525142303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101435 (A146442 (n + 1)).toNat

end

end A146780.P12215175881525142303

/-! ## A146780.P6535939187289590294

`A102510(A146402(n+1))`
-/

namespace A146780.P6535939187289590294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102510 (A146402 (n + 1)).toNat

end

end A146780.P6535939187289590294

/-!
# A146781: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 0010-1010-1111 pattern in any orientation.

The programs for A146781, there is no canonical definition to state claims against.
-/

/-! ## A146781.P15944445026895510728

`A117924(A147259(n+1))`
-/

namespace A146781.P15944445026895510728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117924 (A147259 (n + 1)).toNat

end

end A146781.P15944445026895510728

/-! ## A146781.P1892848094792908863

`A130011(A146904(n+1))`
-/

namespace A146781.P1892848094792908863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130011 (A146904 (n + 1)).toNat

end

end A146781.P1892848094792908863

/-! ## A146781.P7096960793235728838

`A333811(A146813(n+1))`
-/

namespace A146781.P7096960793235728838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333811 (A146813 (n + 1)).toNat

end

end A146781.P7096960793235728838

/-! ## A146781.P14954748595272632034

`and(A010362(n+1), A116091(n))+1`
-/

namespace A146781.P14954748595272632034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010362 (n + 1)) (A116091 n) + 1

end

end A146781.P14954748595272632034

/-! ## A146781.P1246173489978066144

`∑[and(A004043(n+8), A141416(2*n))]`
-/

namespace A146781.P1246173489978066144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004043 (n + 8)) (A141416 (2 * n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146781.P1246173489978066144

/-!
# A146782: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 0010-1010-1111 pattern in any orientation.

The programs for A146782, there is no canonical definition to state claims against.
-/

/-! ## A146782.P17029303453934211294

`A175505(A064989(n!))`
-/

namespace A146782.P17029303453934211294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175505 (A064989 (Nat.factorial n)).toNat

end

end A146782.P17029303453934211294

/-! ## A146782.P14040317752233814347

`A071766(A215327(2*n)%A207386(n))`
-/

namespace A146782.P14040317752233814347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071766 (Int.tmod (A215327 (2 * n)) (A207386 n)).toNat

end

end A146782.P14040317752233814347

/-!
# A146783: Number of n X n binary arrays with all ones connected only in a 0100-1100-1111 pattern in any orientation.

The programs for A146783, there is no canonical definition to state claims against.
-/

/-! ## A146783.P12385792972511737888

`A146785(2*n+3)`
-/

namespace A146783.P12385792972511737888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146785 (2 * n + 3)

end

end A146783.P12385792972511737888

/-!
# A146784: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 0100-1100-1111 pattern in any orientation.

The programs for A146784, there is no canonical definition to state claims against.
-/

/-! ## A146784.P781070673162163265

`or(A025460(A177547(n)), A146776(n+1))`
-/

namespace A146784.P781070673162163265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025460 (A177547 n).toNat) (A146776 (n + 1))

end

end A146784.P781070673162163265

/-! ## A146784.P3010678717908520452

`or(A025460(A177547(n)), A147202(n+1))`
-/

namespace A146784.P3010678717908520452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025460 (A177547 n).toNat) (A147202 (n + 1))

end

end A146784.P3010678717908520452

/-! ## A146784.P7051368742640255835

`or(A078882(A212385(n)), A146808(n+1))`
-/

namespace A146784.P7051368742640255835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A078882 (A212385 n).toNat) (A146808 (n + 1))

end

end A146784.P7051368742640255835

/-! ## A146784.P5369439315720575841

`or(A146808(n+1), A187794(A291242(n)))`
-/

namespace A146784.P5369439315720575841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146808 (n + 1)) (A187794 (A291242 n).toNat)

end

end A146784.P5369439315720575841

/-! ## A146784.P10059071114405441942

`A020397(n+1)%A141256(A146151(n+1))`
-/

namespace A146784.P10059071114405441942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020397 (n + 1)) (A141256 (A146151 (n + 1)).toNat)

end

end A146784.P10059071114405441942

/-!
# A146786: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 0100-1100-1111 pattern in any orientation.

The programs for A146786, there is no canonical definition to state claims against.
-/

/-! ## A146786.P2714592915063794129

`A146788(2*n+3)`
-/

namespace A146786.P2714592915063794129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146788 (2 * n + 3)

end

end A146786.P2714592915063794129

/-!
# A146787: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 0100-1100-1111 pattern in any orientation.

The programs for A146787, there is no canonical definition to state claims against.
-/

/-! ## A146787.P3555474440160696502

`A147243(n+1)-A348341(A147156(n+1))`
-/

namespace A146787.P3555474440160696502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147243 (n + 1) - A348341 (A147156 (n + 1)).toNat

end

end A146787.P3555474440160696502

/-! ## A146787.P15626734056326026633

`A321405(n)-round(n²/12)`
-/

namespace A146787.P15626734056326026633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321405 n - SequenceMachineLib.roundAway ((n ^ 2 : ℚ) / 12)

end

end A146787.P15626734056326026633

/-! ## A146787.P9682052591635276510

`A147243(∏{p}[n+1, #]^∏{e}[n+1, #])`
-/

namespace A146787.P9682052591635276510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147243 ((∏ p ∈ Nat.primeFactors (f1 n), p) ^ (∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p))

end

end A146787.P9682052591635276510

/-! ## A146787.P4603126311143374808

`A239931(A068041(n))`
-/

namespace A146787.P4603126311143374808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239931 (A068041 n).toNat

end

end A146787.P4603126311143374808

/-! ## A146787.P17246371999604816826

`A373461(A192812(n))`
-/

namespace A146787.P17246371999604816826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373461 (A192812 n).toNat

end

end A146787.P17246371999604816826

/-!
# A146788: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 0100-1100-1111 pattern in any orientation.

The programs for A146788, there is no canonical definition to state claims against.
-/

/-! ## A146788.P18088826322214622686

`A132075(A147244(n+1))`
-/

namespace A146788.P18088826322214622686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132075 (A147244 (n + 1)).toNat

end

end A146788.P18088826322214622686

/-! ## A146788.P15160427612119126277

`A289791(A146068(n+1))`
-/

namespace A146788.P15160427612119126277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289791 (A146068 (n + 1)).toNat

end

end A146788.P15160427612119126277

/-!
# A146789: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 0100-1100-1111 pattern in any orientation.

The programs for A146789, there is no canonical definition to state claims against.
-/

/-! ## A146789.P1536715755112375945

`A092629(A146475(n+1))`
-/

namespace A146789.P1536715755112375945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092629 (A146475 (n + 1)).toNat

end

end A146789.P1536715755112375945

/-! ## A146789.P1550173761544143387

`A267508(A146584(n+1))`
-/

namespace A146789.P1550173761544143387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267508 (A146584 (n + 1)).toNat

end

end A146789.P1550173761544143387

/-! ## A146789.P4461772310877937631

`xor(A103956(A218627(n)), A218627(n))`
-/

namespace A146789.P4461772310877937631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A103956 (A218627 n).toNat) (A218627 n)

end

end A146789.P4461772310877937631

/-! ## A146789.P12386953392968899632

`A227737(floor(n/3)^floor((n/3)²))`
-/

namespace A146789.P12386953392968899632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227737 (SequenceMachineLib.roundAway ((⌊(n : ℚ) / 3⌋ : ℚ) ^ (⌊((n : ℚ) / 3) ^ 2⌋ : ℤ))).toNat

end

end A146789.P12386953392968899632

/-! ## A146789.P2429683417020751575

`A357990(A298404(n))`
-/

namespace A146789.P2429683417020751575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357990 (A298404 n).toNat

end

end A146789.P2429683417020751575

/-!
# A146790: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 0100-1100-1111 pattern in any orientation.

The programs for A146790, there is no canonical definition to state claims against.
-/

/-! ## A146790.P15099222018236547110

`or(1, A026921((12*n+11)²))`
-/

namespace A146790.P15099222018236547110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A026921 ((12 * n + 11) ^ 2))

end

end A146790.P15099222018236547110

/-! ## A146790.P13680087056447853279

`A007306(abs(∑[A242652(n)]))`
-/

namespace A146790.P13680087056447853279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242652 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 |∑ j ∈ Finset.range (n + 1), f1 j|.toNat

end

end A146790.P13680087056447853279

/-! ## A146790.P16743394644548210058

`or(1, A070106(A227937(n+3)))`
-/

namespace A146790.P16743394644548210058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A070106 (A227937 (n + 3)).toNat)

end

end A146790.P16743394644548210058

/-!
# A146791: Number of n X n binary arrays with all ones connected only in a 0110-0100-1111 pattern in any orientation.

The programs for A146791, there is no canonical definition to state claims against.
-/

/-! ## A146791.P4505970656499923901

`A146793(2*n+3)`
-/

namespace A146791.P4505970656499923901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146793 (2 * n + 3)

end

end A146791.P4505970656499923901

/-! ## A146791.P35082308805587806

`A162797(A002537(n))`
-/

namespace A146791.P35082308805587806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162797 (A002537 n).toNat

end

end A146791.P35082308805587806

/-!
# A146792: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 0110-0100-1111 pattern in any orientation.

The programs for A146792, there is no canonical definition to state claims against.
-/

/-! ## A146792.P3207378171860121960

`or(A146872(n+1), A146877(A146927(n+1)))`
-/

namespace A146792.P3207378171860121960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146872 (n + 1)) (A146877 (A146927 (n + 1)).toNat)

end

end A146792.P3207378171860121960

/-! ## A146792.P15945121386768559743

`or(A146872(n+1), A151509(A146865(n+1)))`
-/

namespace A146792.P15945121386768559743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146872 (n + 1)) (A151509 (A146865 (n + 1)).toNat)

end

end A146792.P15945121386768559743

/-! ## A146792.P10929647813509846507

`or(A146815(A146852(n+5)), A146872(n+1))`
-/

namespace A146792.P10929647813509846507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146815 (A146852 (n + 5)).toNat) (A146872 (n + 1))

end

end A146792.P10929647813509846507

/-!
# A146793: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 0110-0100-1111 pattern in any orientation.

The programs for A146793, there is no canonical definition to state claims against.
-/

/-! ## A146793.P1340965702813253762

`A146791(gcd(A004526(n), A081123(n)))`
-/

namespace A146793.P1340965702813253762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146791 (Int.gcd (A004526 n) (A081123 n))

end

end A146793.P1340965702813253762

/-! ## A146793.P12066673359687672320

`A146873(A077168(n))`
-/

namespace A146793.P12066673359687672320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146873 (A077168 n).toNat

end

end A146793.P12066673359687672320

/-! ## A146793.P17608131278653426386

`A033862(A146873(n+1))`
-/

namespace A146793.P17608131278653426386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033862 (A146873 (n + 1)).toNat

end

end A146793.P17608131278653426386

/-!
# A146794: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 0110-0100-1111 pattern in any orientation.

The programs for A146794, there is no canonical definition to state claims against.
-/

/-! ## A146794.P10667136032078760764

`A146796(2*n+3)`
-/

namespace A146794.P10667136032078760764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146796 (2 * n + 3)

end

end A146794.P10667136032078760764

/-!
# A146796: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 0110-0100-1111 pattern in any orientation.

The programs for A146796, there is no canonical definition to state claims against.
-/

/-! ## A146796.P2232147312757901709

`A146794(∑[1-a(n-1)])` with `a(0)=2, a(1)=0, a(2)=-1, a(3)=0`
-/

namespace A146796.P2232147312757901709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0, -1, 0] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146794 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146796.P2232147312757901709

/-! ## A146796.P9945659974488604124

`A004438(A146647(n+1))`
-/

namespace A146796.P9945659974488604124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004438 (A146647 (n + 1)).toNat

end

end A146796.P9945659974488604124

/-! ## A146796.P3915893415652274579

`A146836(A067033(n+1))`
-/

namespace A146796.P3915893415652274579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146836 (A067033 (n + 1)).toNat

end

end A146796.P3915893415652274579

/-! ## A146796.P2462365801384928797

`A088725(A147152(n+1))`
-/

namespace A146796.P2462365801384928797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088725 (A147152 (n + 1)).toNat

end

end A146796.P2462365801384928797

/-! ## A146796.P12017163099901127364

`A101435(A146695(n+1))`
-/

namespace A146796.P12017163099901127364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101435 (A146695 (n + 1)).toNat

end

end A146796.P12017163099901127364

/-!
# A146797: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 0110-0100-1111 pattern in any orientation.

The programs for A146797, there is no canonical definition to state claims against.
-/

/-! ## A146797.P6522695828551634885

`A101435(A393247(n))`
-/

namespace A146797.P6522695828551634885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101435 (A393247 n).toNat

end

end A146797.P6522695828551634885

/-! ## A146797.P15519010629481890084

`A352950(A068043(n+1))`
-/

namespace A146797.P15519010629481890084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352950 (A068043 (n + 1)).toNat

end

end A146797.P15519010629481890084

/-! ## A146797.P2409724157112337506

`A294748(A146184(n+1))-A328599(A131361(2*n+1))`
-/

namespace A146797.P2409724157112337506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294748 (A146184 (n + 1)).toNat - A328599 (A131361 (2 * n + 1)).toNat

end

end A146797.P2409724157112337506

/-! ## A146797.P7324282531369953767

`A169786(A024493(n))`
-/

namespace A146797.P7324282531369953767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169786 (A024493 n).toNat

end

end A146797.P7324282531369953767

/-! ## A146797.P9508926107580435812

`A391592(A019500(n))`
-/

namespace A146797.P9508926107580435812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391592 (A019500 n).toNat

end

end A146797.P9508926107580435812

/-!
# A146798: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 0110-0100-1111 pattern in any orientation.

The programs for A146798, there is no canonical definition to state claims against.
-/

/-! ## A146798.P6127694522863201418

`A159786(A168049(n))+1`
-/

namespace A146798.P6127694522863201418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159786 (A168049 n).toNat + 1

end

end A146798.P6127694522863201418

/-! ## A146798.P9440933652451981731

`A178334(A064898(n)+42)`
-/

namespace A146798.P9440933652451981731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 (A064898 n + 42).toNat

end

end A146798.P9440933652451981731

/-!
# A146799: Number of n X n binary arrays with all 1's connected only in a 0110-1100-0111 pattern in any orientation.

The programs for A146799, there is no canonical definition to state claims against.
-/

/-! ## A146799.P14781395688799178457

`A146801(2*n+3)`
-/

namespace A146799.P14781395688799178457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146801 (2 * n + 3)

end

end A146799.P14781395688799178457

