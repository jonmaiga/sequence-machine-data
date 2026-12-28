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
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C038
import Seq.B000.C043
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B008.C000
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
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A146800: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 0110-1100-0111 pattern in any orientation.

The programs for A146800, there is no canonical definition to state claims against.
-/

/-! ## A146800.P3401055205279652224

`or(A146776(n+1), A316897(A123289(n)))`
-/

namespace A146800.P3401055205279652224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146776 (n + 1)) (A316897 (A123289 (n + 32)).toNat)

end

end A146800.P3401055205279652224

/-! ## A146800.P2081629970920728932

`or(A147202(n+1), A316897(A123289(n)))`
-/

namespace A146800.P2081629970920728932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147202 (n + 1)) (A316897 (A123289 (n + 32)).toNat)

end

end A146800.P2081629970920728932

/-!
# A146801: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 0110-1100-0111 pattern in any orientation.

The programs for A146801, there is no canonical definition to state claims against.
-/

/-! ## A146801.P16822876014853951898

`and(A146732(n+3), A146857(A077168(n)))`
-/

namespace A146801.P16822876014853951898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A146732 (n + 3)) (A146857 (A077168 n).toNat)

end

end A146801.P16822876014853951898

/-!
# A146802: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 0110-1100-0111 pattern in any orientation.

The programs for A146802, there is no canonical definition to state claims against.
-/

/-! ## A146802.P1433807855316279797

`A146804(2*n+3)`
-/

namespace A146802.P1433807855316279797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146804 (2 * n + 3)

end

end A146802.P1433807855316279797

/-!
# A146803: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 0110-1100-0111 pattern in any orientation.

The programs for A146803, there is no canonical definition to state claims against.
-/

/-! ## A146803.P12574241153203823717

`A089867(A147135(n+2))`
-/

namespace A146803.P12574241153203823717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (A147135 (n + 2)).toNat

end

end A146803.P12574241153203823717

/-! ## A146803.P17247686860983610066

`or(A131361(n)!!, A146630(n+1))`
-/

namespace A146803.P17247686860983610066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.factorial (Nat.factorial (A131361 n).toNat) : ℤ) (A146630 (n + 1))

end

end A146803.P17247686860983610066

/-! ## A146803.P9899934457179151262

`or(A270061(n)!!, A146630(n+1))`
-/

namespace A146803.P9899934457179151262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.factorial (Nat.factorial (A270061 n).toNat) : ℤ) (A146630 (n + 1))

end

end A146803.P9899934457179151262

/-! ## A146803.P6997942082010379083

`or(A067168(A068044(n)), A146638(n+1))`
-/

namespace A146803.P6997942082010379083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A067168 ((A068044 n).toNat + 10)) (A146638 (n + 1))

end

end A146803.P6997942082010379083

/-! ## A146803.P15003883768834513802

`or(A001221(A146691(n+1)), A146710(n+1))`
-/

namespace A146803.P15003883768834513802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001221 (A146691 (n + 1)).toNat) (A146710 (n + 1))

end

end A146803.P15003883768834513802

/-!
# A146804: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 0110-1100-0111 pattern in any orientation.

The programs for A146804, there is no canonical definition to state claims against.
-/

/-! ## A146804.P3292893082913751500

`A146802(A028310(floor(n/2)))`
-/

namespace A146804.P3292893082913751500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146802 (A028310 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A146804.P3292893082913751500

/-!
# A146805: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 0110-1100-0111 pattern in any orientation.

The programs for A146805, there is no canonical definition to state claims against.
-/

/-! ## A146805.P9207567834605684725

`A147057(A081408(n))`
-/

namespace A146805.P9207567834605684725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147057 (A081408 n).toNat

end

end A146805.P9207567834605684725

/-! ## A146805.P14300077899085178837

`A284565(A292080(n))`
-/

namespace A146805.P14300077899085178837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284565 (A292080 n).toNat

end

end A146805.P14300077899085178837

/-! ## A146805.P939588952709065574

`A074212(A010750(n))`
-/

namespace A146805.P939588952709065574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074212 (A010750 n).toNat

end

end A146805.P939588952709065574

/-! ## A146805.P1820335677568402234

`A114278(A036635(n))`
-/

namespace A146805.P1820335677568402234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114278 (A036635 n).toNat

end

end A146805.P1820335677568402234

/-! ## A146805.P11594956614261661528

`A096995(A173597(n))`
-/

namespace A146805.P11594956614261661528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096995 (A173597 n).toNat

end

end A146805.P11594956614261661528

/-!
# A146806: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 0110-1100-0111 pattern in any orientation.

The programs for A146806, there is no canonical definition to state claims against.
-/

/-! ## A146806.P4091004823551421869

`A114513(C(n, 4)-A114511(n))`
-/

namespace A146806.P4091004823551421869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114513 ((Nat.choose n 4 : ℤ) - A114511 n).toNat

end

end A146806.P4091004823551421869

/-! ## A146806.P18052593686352868277

`A360179(13*A268220(n+1)+1)`
-/

namespace A146806.P18052593686352868277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360179 (13 * A268220 (n + 1) + 1).toNat

end

end A146806.P18052593686352868277

/-! ## A146806.P7189176016716552485

`A285486(A001384(n)^floor(2*n/5))`
-/

namespace A146806.P7189176016716552485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285486 (SequenceMachineLib.roundAway ((A001384 n : ℚ) ^ (⌊2 * ((n : ℚ) / 5)⌋ : ℤ))).toNat

end

end A146806.P7189176016716552485

/-!
# A146807: Number of n X n binary arrays with all ones connected only in a 1000-1010-1111 pattern in any orientation.

The programs for A146807, there is no canonical definition to state claims against.
-/

/-! ## A146807.P1876465288613039403

`A146809(2*(n+2))`
-/

namespace A146807.P1876465288613039403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146809 (2 * (n + 2))

end

end A146807.P1876465288613039403

/-!
# A146808: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1000-1010-1111 pattern in any orientation.

The programs for A146808, there is no canonical definition to state claims against.
-/

/-! ## A146808.P8534314940327951542

`and(A147232(n+1), A147250(A168204(n+1)))`
-/

namespace A146808.P8534314940327951542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A147232 (n + 1)) (A147250 (A168204 (n + 1)).toNat)

end

end A146808.P8534314940327951542

/-!
# A146809: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1000-1010-1111 pattern in any orientation.

The programs for A146809, there is no canonical definition to state claims against.
-/

/-! ## A146809.P5133035743125517359

`A127285(A147233(n+1))`
-/

namespace A146809.P5133035743125517359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127285 (A147233 (n + 1)).toNat

end

end A146809.P5133035743125517359

/-! ## A146809.P11473244013957972381

`A007967(A146817(n+1))`
-/

namespace A146809.P11473244013957972381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007967 (A146817 (n + 1)).toNat

end

end A146809.P11473244013957972381

/-! ## A146809.P17744487095017365503

`A146817(A043317(n+1))`
-/

namespace A146809.P17744487095017365503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146817 (A043317 (n + 1)).toNat

end

end A146809.P17744487095017365503

/-! ## A146809.P4738160509395232597

`A147233(A055648(n+1))`
-/

namespace A146809.P4738160509395232597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147233 (A055648 (n + 1)).toNat

end

end A146809.P4738160509395232597

/-! ## A146809.P17749639125117516887

`A092629(A146399(n+1))`
-/

namespace A146809.P17749639125117516887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092629 (A146399 (n + 1)).toNat

end

end A146809.P17749639125117516887

/-!
# A146810: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1000-1010-1111 pattern in any orientation.

The programs for A146810, there is no canonical definition to state claims against.
-/

/-! ## A146810.P2219923763022269703

`A146812(2*n+3)`
-/

namespace A146810.P2219923763022269703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146812 (2 * n + 3)

end

end A146810.P2219923763022269703

/-!
# A146811: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1000-1010-1111 pattern in any orientation.

The programs for A146811, there is no canonical definition to state claims against.
-/

/-! ## A146811.P117634840977201056

`A347520(a(n-1))+a(n-1)+1` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1, a(6)=1`
-/

namespace A146811.P117634840977201056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 1, 1] fun n a =>
  A347520 (a (n - 1)).toNat + a (n - 1) + 1

end

end A146811.P117634840977201056

/-! ## A146811.P13891367579946426335

`A147235(A043317(n+1))`
-/

namespace A146811.P13891367579946426335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147235 (A043317 (n + 1)).toNat

end

end A146811.P13891367579946426335

/-! ## A146811.P5590828333094763214

`A359077(A147127(n+2))`
-/

namespace A146811.P5590828333094763214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359077 (A147127 (n + 2)).toNat

end

end A146811.P5590828333094763214

/-! ## A146811.P6938421524828741729

`A160014(C(A336010(n), 2))`
-/

namespace A146811.P6938421524828741729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160014 (Nat.choose (A336010 n).toNat 2)

end

end A146811.P6938421524828741729

/-!
# A146812: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1000-1010-1111 pattern in any orientation.

The programs for A146812, there is no canonical definition to state claims against.
-/

/-! ## A146812.P1705653342464181808

`A146810(A028310(floor(n/2)))`
-/

namespace A146812.P1705653342464181808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146810 (A028310 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A146812.P1705653342464181808

/-! ## A146812.P14957226739950760665

`A094802(A146599(n+1))`
-/

namespace A146812.P14957226739950760665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094802 (A146599 (n + 1)).toNat

end

end A146812.P14957226739950760665

/-! ## A146812.P18279577166611316768

`A167662(A146655(n+1))`
-/

namespace A146812.P18279577166611316768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167662 (A146655 (n + 1)).toNat

end

end A146812.P18279577166611316768

/-! ## A146812.P13925085450356145727

`A372826(A146820(n+1))`
-/

namespace A146812.P13925085450356145727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372826 (A146820 (n + 1)).toNat

end

end A146812.P13925085450356145727

/-! ## A146812.P2869519123682400744

`A375417(A146442(n+1))`
-/

namespace A146812.P2869519123682400744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375417 (A146442 (n + 1)).toNat

end

end A146812.P2869519123682400744

/-!
# A146813: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1010-1111 pattern in any orientation.

The programs for A146813, there is no canonical definition to state claims against.
-/

/-! ## A146813.P12137028450456622990

`A095274(A146371(n+1))`
-/

namespace A146813.P12137028450456622990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095274 (A146371 (n + 1)).toNat

end

end A146813.P12137028450456622990

/-! ## A146813.P15963591240115417133

`A114033(A307856(n+1))`
-/

namespace A146813.P15963591240115417133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114033 (A307856 (n + 1)).toNat

end

end A146813.P15963591240115417133

/-! ## A146813.P7485002751620336415

`A256537(A010750(n))`
-/

namespace A146813.P7485002751620336415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256537 (A010750 n).toNat

end

end A146813.P7485002751620336415

/-! ## A146813.P6792258006670831063

`A293682(A038503(n))`
-/

namespace A146813.P6792258006670831063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293682 (A038503 n).toNat

end

end A146813.P6792258006670831063

/-! ## A146813.P6023001280973548437

`A171968(A190159(n))`
-/

namespace A146813.P6023001280973548437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171968 (A190159 n).toNat

end

end A146813.P6023001280973548437

/-!
# A146814: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1000-1010-1111 pattern in any orientation.

The programs for A146814, there is no canonical definition to state claims against.
-/

/-! ## A146814.P13864851079028424489

`or(1, A008617(A340598(n+2)))`
-/

namespace A146814.P13864851079028424489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A008617 (A340598 (n + 2)).toNat)

end

end A146814.P13864851079028424489

/-! ## A146814.P6498301222554806348

`A247282(A055879(n+1)+A000142(n))`
-/

namespace A146814.P6498301222554806348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247282 (A055879 (n + 1) + A000142 n).toNat

end

end A146814.P6498301222554806348

/-! ## A146814.P4062390879790713567

`A197818(A035620(n+1)*A232475(n))`
-/

namespace A146814.P4062390879790713567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197818 (A035620 (n + 1) * A232475 n).toNat

end

end A146814.P4062390879790713567

/-!
# A146815: Number of n X n binary arrays with all ones connected only in a 1000-1110-0111 pattern in any orientation.

The programs for A146815, there is no canonical definition to state claims against.
-/

/-! ## A146815.P10153388775949882169

`A146817(2*n+3)`
-/

namespace A146815.P10153388775949882169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146817 (2 * n + 3)

end

end A146815.P10153388775949882169

/-!
# A146817: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1000-1110-0111 pattern in any orientation.

The programs for A146817, there is no canonical definition to state claims against.
-/

/-! ## A146817.P1191971511785311618

`A146815(∏{e}[A038754(n), #])`
-/

namespace A146817.P1191971511785311618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146815 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A146817.P1191971511785311618

/-!
# A146818: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1000-1110-0111 pattern in any orientation.

The programs for A146818, there is no canonical definition to state claims against.
-/

/-! ## A146818.P7391382955548294690

`A146820(2*n+3)`
-/

namespace A146818.P7391382955548294690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146820 (2 * n + 3)

end

end A146818.P7391382955548294690

/-!
# A146819: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1000-1110-0111 pattern in any orientation.

The programs for A146819, there is no canonical definition to state claims against.
-/

/-! ## A146819.P4011344050601484326

`A033862(A147213(n+1))`
-/

namespace A146819.P4011344050601484326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033862 (A147213 (n + 1)).toNat

end

end A146819.P4011344050601484326

/-! ## A146819.P6144661218819676016

`A147213(A043317(n+1))`
-/

namespace A146819.P6144661218819676016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147213 (A043317 (n + 1)).toNat

end

end A146819.P6144661218819676016

/-! ## A146819.P532108786420216779

`A147213(n+1)+A101637(A058313(n+1))`
-/

namespace A146819.P532108786420216779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147213 (n + 1) + A101637 (A058313 (n + 1)).toNat

end

end A146819.P532108786420216779

/-!
# A146820: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1000-1110-0111 pattern in any orientation.

The programs for A146820, there is no canonical definition to state claims against.
-/

/-! ## A146820.P14009514681162233727

`A004438(A146442(n+1))`
-/

namespace A146820.P14009514681162233727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004438 (A146442 (n + 1)).toNat

end

end A146820.P14009514681162233727

/-! ## A146820.P9635537627139428221

`A166937(A147236(n+1))`
-/

namespace A146820.P9635537627139428221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166937 (A147236 (n + 1)).toNat

end

end A146820.P9635537627139428221

/-! ## A146820.P2109851855813238504

`A285054(A146695(n+1))`
-/

namespace A146820.P2109851855813238504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285054 (A146695 (n + 1)).toNat

end

end A146820.P2109851855813238504

/-! ## A146820.P4333906654457509327

`or(1, A003005(A147244(n+1)))`
-/

namespace A146820.P4333906654457509327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A003005 (A147244 (n + 1)).toNat)

end

end A146820.P4333906654457509327

/-! ## A146820.P8656744003412087930

`or(1, A088725(A146812(n+1)))`
-/

namespace A146820.P8656744003412087930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A088725 (A146812 (n + 1)).toNat)

end

end A146820.P8656744003412087930

/-!
# A146821: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1110-0111 pattern in any orientation.

The programs for A146821, there is no canonical definition to state claims against.
-/

/-! ## A146821.P1683582095129951532

`A118765(A146672(n+1))`
-/

namespace A146821.P1683582095129951532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118765 (A146672 (n + 1)).toNat

end

end A146821.P1683582095129951532

/-! ## A146821.P9032831703093740371

`A238256(A068043(n+1))`
-/

namespace A146821.P9032831703093740371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238256 (A068043 (n + 1)).toNat

end

end A146821.P9032831703093740371

/-! ## A146821.P10950918623852530743

`A096530(A146393(n+2))`
-/

namespace A146821.P10950918623852530743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096530 (A146393 (n + 2)).toNat

end

end A146821.P10950918623852530743

/-! ## A146821.P1916517171486604238

`A365078(A365079(n)+A365067(n+3))`
-/

namespace A146821.P1916517171486604238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365078 (A365079 n + A365067 (n + 3)).toNat

end

end A146821.P1916517171486604238

/-! ## A146821.P5475538420619695885

`A095274(or(A146371(n+1), A279519(n)))`
-/

namespace A146821.P5475538420619695885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095274 (Int.lor (A146371 (n + 1)) (A279519 n)).toNat

end

end A146821.P5475538420619695885

/-!
# A146822: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1000-1110-0111 pattern in any orientation.

The programs for A146822, there is no canonical definition to state claims against.
-/

/-! ## A146822.P2568622334292094579

`A326546(A147240(n+1))+A147216(n+1)`
-/

namespace A146822.P2568622334292094579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326546 (A147240 (n + 1)).toNat + A147216 (n + 1)

end

end A146822.P2568622334292094579

/-!
# A146823: Number of n X n binary arrays with all ones connected only in a 1000-1111-0100-0100 pattern in any orientation.

The programs for A146823, there is no canonical definition to state claims against.
-/

/-! ## A146823.P14471246575705155468

`A146825(2*n+3)`
-/

namespace A146823.P14471246575705155468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146825 (2 * n + 3)

end

end A146823.P14471246575705155468

/-! ## A146823.P8777178530822904104

`A147172(A175817(n+1))`
-/

namespace A146823.P8777178530822904104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147172 (A175817 (n + 1)).toNat

end

end A146823.P8777178530822904104

/-!
# A146824: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1000-1111-0100-0100 pattern in any orientation.

The programs for A146824, there is no canonical definition to state claims against.
-/

/-! ## A146824.P8061204797406224861

`A256138(A147393(n+1))`
-/

namespace A146824.P8061204797406224861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256138 (A147393 (n + 1)).toNat

end

end A146824.P8061204797406224861

/-! ## A146824.P15523179535227424573

`A185392(A147171(n+1))/2`
-/

namespace A146824.P15523179535227424573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185392 (A147171 (n + 1)).toNat : ℚ) / 2

end

end A146824.P15523179535227424573

/-!
# A146825: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1000-1111-0100-0100 pattern in any orientation.

The programs for A146825, there is no canonical definition to state claims against.
-/

/-! ## A146825.P3688673545093712275

`A147172(A032951(n+1))`
-/

namespace A146825.P3688673545093712275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147172 (A032951 (n + 1)).toNat

end

end A146825.P3688673545093712275

/-! ## A146825.P7510158225547680885

`A075054(A147172(n+1))`
-/

namespace A146825.P7510158225547680885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075054 (A147172 (n + 1)).toNat

end

end A146825.P7510158225547680885

/-! ## A146825.P14018550210314766296

`A147029(A077168(n))`
-/

namespace A146825.P14018550210314766296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147029 (A077168 n).toNat

end

end A146825.P14018550210314766296

/-! ## A146825.P17292354909658805290

`A034704(A147029(n+1))`
-/

namespace A146825.P17292354909658805290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034704 (A147029 (n + 1)).toNat

end

end A146825.P17292354909658805290

/-! ## A146825.P2658068284103954238

`A241263(A146911(n+1))`
-/

namespace A146825.P2658068284103954238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241263 (A146911 (n + 1)).toNat

end

end A146825.P2658068284103954238

/-!
# A146826: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1000-1111-0100-0100 pattern in any orientation.

The programs for A146826, there is no canonical definition to state claims against.
-/

/-! ## A146826.P5242620300271429457

`A146828(2*n+3)`
-/

namespace A146826.P5242620300271429457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146828 (2 * n + 3)

end

end A146826.P5242620300271429457

/-! ## A146826.P6918051956975990338

`A325415(A335472(n+1))`
-/

namespace A146826.P6918051956975990338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325415 (A335472 (n + 1)).toNat

end

end A146826.P6918051956975990338

/-! ## A146826.P4115562312305142390

`A104214(A147321(n+2))`
-/

namespace A146826.P4115562312305142390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104214 (A147321 (n + 2)).toNat

end

end A146826.P4115562312305142390

/-!
# A146827: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1000-1111-0100-0100 pattern in any orientation.

The programs for A146827, there is no canonical definition to state claims against.
-/

/-! ## A146827.P7789066183283394613

`A146867(A051053(n))`
-/

namespace A146827.P7789066183283394613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146867 (A051053 n).toNat

end

end A146827.P7789066183283394613

/-! ## A146827.P16299026315815261282

`A112649(A147189(n+1))`
-/

namespace A146827.P16299026315815261282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112649 (A147189 (n + 1)).toNat

end

end A146827.P16299026315815261282

/-! ## A146827.P2024197694945314465

`A194057(A147401(n+2))`
-/

namespace A146827.P2024197694945314465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194057 (A147401 (n + 2)).toNat

end

end A146827.P2024197694945314465

/-! ## A146827.P14384085339643744046

`filter[A133847(n+2), A145099(#)]`
-/

namespace A146827.P14384085339643744046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133847 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145099 (f1 j).toNat = 1) n)

end

end A146827.P14384085339643744046

/-! ## A146827.P17281479138518586059

`A161700(∏{d}[A309438(n+3), #])`
-/

namespace A146827.P17281479138518586059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309438 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161700 (∏ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A146827.P17281479138518586059

/-!
# A146828: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1000-1111-0100-0100 pattern in any orientation.

The programs for A146828, there is no canonical definition to state claims against.
-/

/-! ## A146828.P6115377083506806688

`A004438(A147175(n+1))`
-/

namespace A146828.P6115377083506806688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004438 (A147175 (n + 1)).toNat

end

end A146828.P6115377083506806688

/-! ## A146828.P4467159560836264935

`A105362(A146607(n+1))`
-/

namespace A146828.P4467159560836264935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105362 (A146607 (n + 1)).toNat

end

end A146828.P4467159560836264935

/-! ## A146828.P1015059622010535777

`A131319(A147190(n+1))`
-/

namespace A146828.P1015059622010535777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131319 (A147190 (n + 1)).toNat

end

end A146828.P1015059622010535777

/-! ## A146828.P12091756368048551685

`A101435(A147433(n+1)+A147402(n+1))`
-/

namespace A146828.P12091756368048551685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101435 (A147433 (n + 1) + A147402 (n + 1)).toNat

end

end A146828.P12091756368048551685

/-! ## A146828.P5802076675729409674

`A368729(A147252(n+1))-A077600(A147190(n+1))`
-/

namespace A146828.P5802076675729409674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368729 (A147252 (n + 1)).toNat - A077600 (A147190 (n + 1)).toNat

end

end A146828.P5802076675729409674

/-!
# A146829: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1111-0100-0100 pattern in any orientation.

The programs for A146829, there is no canonical definition to state claims against.
-/

/-! ## A146829.P2935939135271378879

`A249620(A218629(n))`
-/

namespace A146829.P2935939135271378879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249620 (A218629 n).toNat

end

end A146829.P2935939135271378879

/-! ## A146829.P7548711267554840183

`A308629(A147033(n+1))`
-/

namespace A146829.P7548711267554840183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308629 (A147033 (n + 1)).toNat

end

end A146829.P7548711267554840183

/-! ## A146829.P284247363176828389

`A353591(A147176(n+1))`
-/

namespace A146829.P284247363176828389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353591 (A147176 (n + 1)).toNat

end

end A146829.P284247363176828389

/-! ## A146829.P7274579220248541369

`A323495(2*A060455(n))`
-/

namespace A146829.P7274579220248541369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323495 (2 * A060455 n).toNat

end

end A146829.P7274579220248541369

/-! ## A146829.P2803580440191402255

`and(63, A320800(A001678(n)))`
-/

namespace A146829.P2803580440191402255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 63 (A320800 (A001678 n).toNat)

end

end A146829.P2803580440191402255

/-!
# A146831: Number of n X n binary arrays with all ones connected only in a 1001-1111-0100 pattern in any orientation.

The programs for A146831, there is no canonical definition to state claims against.
-/

/-! ## A146831.P7940593873947093764

`A146833(2*n+3)`
-/

namespace A146831.P7940593873947093764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146833 (2 * n + 3)

end

end A146831.P7940593873947093764

/-!
# A146832: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1001-1111-0100 pattern in any orientation.

The programs for A146832, there is no canonical definition to state claims against.
-/

/-! ## A146832.P17632060652303808566

`and(p?[A077851(n)], A146611(n+1))`
-/

namespace A146832.P17632060652303808566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A146611 (n + 1))

end

end A146832.P17632060652303808566

/-! ## A146832.P10446910469291220273

`and(p?[A077851(n)], A146643(n+1))`
-/

namespace A146832.P10446910469291220273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A146643 (n + 1))

end

end A146832.P10446910469291220273

/-! ## A146832.P13992952529426170316

`and(p?[A077851(n)], A146848(n+1))`
-/

namespace A146832.P13992952529426170316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A146848 (n + 1))

end

end A146832.P13992952529426170316

/-! ## A146832.P15582323181835649421

`and(A007810(n+1), A146643(n+1))`
-/

namespace A146832.P15582323181835649421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007810 (n + 1)) (A146643 (n + 1))

end

end A146832.P15582323181835649421

/-! ## A146832.P13583984953370221510

`and(A007810(n+1), A146848(n+1))`
-/

namespace A146832.P13583984953370221510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007810 (n + 1)) (A146848 (n + 1))

end

end A146832.P13583984953370221510

/-!
# A146833: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1001-1111-0100 pattern in any orientation.

The programs for A146833, there is no canonical definition to state claims against.
-/

/-! ## A146833.P10261675536981594464

`A119816(A147164(n+1))`
-/

namespace A146833.P10261675536981594464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119816 (A147164 (n + 1)).toNat

end

end A146833.P10261675536981594464

/-! ## A146833.P10235580330763556380

`or(A122675(A146647(n+1)), A146588(n+1))`
-/

namespace A146833.P10235580330763556380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122675 (A146647 (n + 1)).toNat) (A146588 (n + 1))

end

end A146833.P10235580330763556380

/-! ## A146833.P11524350974858366215

`or(A122675(A146647(n+1)), A146628(n+1))`
-/

namespace A146833.P11524350974858366215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122675 (A146647 (n + 1)).toNat) (A146628 (n + 1))

end

end A146833.P11524350974858366215

/-! ## A146833.P9671710554548175789

`or(A122675(A146647(n+1)), A146636(n+1))`
-/

namespace A146833.P9671710554548175789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122675 (A146647 (n + 1)).toNat) (A146636 (n + 1))

end

end A146833.P9671710554548175789

/-! ## A146833.P205934706828315711

`or(A146020(A146020(n+1)), A146628(n+1))`
-/

namespace A146833.P205934706828315711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146020 (A146020 (n + 1)).toNat) (A146628 (n + 1))

end

end A146833.P205934706828315711

/-!
# A146834: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1001-1111-0100 pattern in any orientation.

The programs for A146834, there is no canonical definition to state claims against.
-/

/-! ## A146834.P16294190298289308171

`A146836(2*n+3)`
-/

namespace A146834.P16294190298289308171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146836 (2 * n + 3)

end

end A146834.P16294190298289308171

/-! ## A146834.P9608665417654684134

`A162226(A056365(n))`
-/

namespace A146834.P9608665417654684134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162226 (A056365 n).toNat

end

end A146834.P9608665417654684134

/-!
# A146836: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1001-1111-0100 pattern in any orientation.

The programs for A146836, there is no canonical definition to state claims against.
-/

/-! ## A146836.P9630268210668322822

`A146834(A028310(floor(n/2)))`
-/

namespace A146836.P9630268210668322822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146834 (A028310 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A146836.P9630268210668322822

/-!
# A146837: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1001-1111-0100 pattern in any orientation.

The programs for A146837, there is no canonical definition to state claims against.
-/

/-! ## A146837.P1248055497244632700

`∏{d}[n, A146044(A051022(#))]`
-/

namespace A146837.P1248055497244632700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A146044 (A051022 d).toNat

end

end A146837.P1248055497244632700

/-! ## A146837.P12294850812869831060

`∏{d}[n, A146044(A338831(#))]`
-/

namespace A146837.P12294850812869831060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A146044 (A338831 d).toNat

end

end A146837.P12294850812869831060

/-! ## A146837.P11290926526917901236

`∏{d}[A276697(n+1), A146044(#)]`
-/

namespace A146837.P11290926526917901236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276697 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A146044 d

end

end A146837.P11290926526917901236

/-! ## A146837.P14377806779679528327

`A146044(round(A146020(n+1)/acot(n)))`
-/

namespace A146837.P14377806779679528327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146044 (SequenceMachineLib.roundAway ((A146020 (n + 1) : ℝ) / SequenceMachineLib.acot (n : ℝ))).toNat

end

end A146837.P14377806779679528327

/-! ## A146837.P11884313414081344933

`A092479(A192237(n))`
-/

namespace A146837.P11884313414081344933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092479 (A192237 n).toNat

end

end A146837.P11884313414081344933

/-!
# A146838: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1001-1111-0100 pattern in any orientation.

The programs for A146838, there is no canonical definition to state claims against.
-/

/-! ## A146838.P18035011811814015728

`A327415(A001629(n)^A002266(n))`
-/

namespace A146838.P18035011811814015728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327415 (SequenceMachineLib.roundAway ((A001629 n : ℚ) ^ (A002266 n : ℤ))).toNat

end

end A146838.P18035011811814015728

/-! ## A146838.P14617380848008460284

`A005041(A005029(3*n)%A005035(n+1))`
-/

namespace A146838.P14617380848008460284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (Int.tmod (A005029 (3 * n)) (A005035 (n + 1))).toNat

end

end A146838.P14617380848008460284

/-!
# A146839: Number of n X n binary arrays with all ones connected only in a 1001-1111-1000 pattern in any orientation.

The programs for A146839, there is no canonical definition to state claims against.
-/

/-! ## A146839.P10358201985075381626

`A146841(2*n+3)`
-/

namespace A146839.P10358201985075381626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146841 (2 * n + 3)

end

end A146839.P10358201985075381626

/-!
# A146840: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1001-1111-1000 pattern in any orientation.

The programs for A146840, there is no canonical definition to state claims against.
-/

/-! ## A146840.P9758037177399632591

`and(A117949(3^n), A146398(n+1))`
-/

namespace A146840.P9758037177399632591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A117949 (3 ^ n)) (A146398 (n + 1))

end

end A146840.P9758037177399632591

/-! ## A146840.P2559654723304486487

`and(A002061(A335634(n)), A147210(n+1))`
-/

namespace A146840.P2559654723304486487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002061 (A335634 n).toNat) (A147210 (n + 1))

end

end A146840.P2559654723304486487

/-! ## A146840.P8811420237063889562

`A146611(n+1)-A202704(A146845(n+1))`
-/

namespace A146840.P8811420237063889562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146611 (n + 1) - A202704 (A146845 (n + 1)).toNat

end

end A146840.P8811420237063889562

/-! ## A146840.P2203741264505376742

`and(A007810(A005940(n+1)), A146643(n+1))`
-/

namespace A146840.P2203741264505376742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007810 (A005940 (n + 1)).toNat) (A146643 (n + 1))

end

end A146840.P2203741264505376742

/-!
# A146842: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1001-1111-1000 pattern in any orientation.

The programs for A146842, there is no canonical definition to state claims against.
-/

/-! ## A146842.P17445180919127362924

`A146844(2*n+3)`
-/

namespace A146842.P17445180919127362924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146844 (2 * n + 3)

end

end A146842.P17445180919127362924

/-! ## A146842.P2072808507585737196

`A146193(A100800(n+1))`
-/

namespace A146842.P2072808507585737196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146193 (A100800 (n + 1)).toNat

end

end A146842.P2072808507585737196

/-!
# A146843: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all 1's connected only in a 1001-1111-1000 pattern in any orientation.

The programs for A146843, there is no canonical definition to state claims against.
-/

/-! ## A146843.P2509162039039095296

`A147135(n+1)+A146718(n+1)-A294748(A146417(n+1))`
-/

namespace A146843.P2509162039039095296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147135 (n + 1) + A146718 (n + 1) - A294748 (A146417 (n + 1)).toNat

end

end A146843.P2509162039039095296

/-! ## A146843.P5551451361214072146

`A058058(A051053(n))`
-/

namespace A146843.P5551451361214072146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058058 (A051053 n).toNat

end

end A146843.P5551451361214072146

/-! ## A146843.P9395901591691074760

`A167743(A068044(n))`
-/

namespace A146843.P9395901591691074760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167743 (A068044 n).toNat

end

end A146843.P9395901591691074760

/-! ## A146843.P13934865327579535524

`A146184(A250266(n))`
-/

namespace A146843.P13934865327579535524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146184 (A250266 n).toNat

end

end A146843.P13934865327579535524

/-! ## A146843.P17727510506961157392

`A147111(A043317(n+1))`
-/

namespace A146843.P17727510506961157392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147111 (A043317 (n + 1)).toNat

end

end A146843.P17727510506961157392

/-!
# A146844: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1001-1111-1000 pattern in any orientation.

The programs for A146844, there is no canonical definition to state claims against.
-/

/-! ## A146844.P14030694265790200278

`A146842(A028310(floor(n/2)))`
-/

namespace A146844.P14030694265790200278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146842 (A028310 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A146844.P14030694265790200278

/-! ## A146844.P8341665134367840593

`A172152(A146828(n+1))`
-/

namespace A146844.P8341665134367840593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172152 (A146828 (n + 1)).toNat

end

end A146844.P8341665134367840593

/-! ## A146844.P4060164893381032877

`A147032(A067033(n+1))`
-/

namespace A146844.P4060164893381032877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147032 (A067033 (n + 1)).toNat

end

end A146844.P4060164893381032877

/-! ## A146844.P854832169462567709

`A147136(A076084(n+1))`
-/

namespace A146844.P854832169462567709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147136 (A076084 (n + 1)).toNat

end

end A146844.P854832169462567709

/-! ## A146844.P7994169645185449797

`A097467(A146852(n+1))`
-/

namespace A146844.P7994169645185449797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097467 (A146852 (n + 1)).toNat

end

end A146844.P7994169645185449797

/-!
# A146845: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1001-1111-1000 pattern in any orientation.

The programs for A146845, there is no canonical definition to state claims against.
-/

/-! ## A146845.P4342053006093779900

`A304681(A005676(n))`
-/

namespace A146845.P4342053006093779900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304681 (A005676 n).toNat

end

end A146845.P4342053006093779900

/-! ## A146845.P3391570733286946485

`A366186(A146286(n+1))`
-/

namespace A146845.P3391570733286946485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366186 (A146286 (n + 1)).toNat

end

end A146845.P3391570733286946485

/-! ## A146845.P16250939219834242672

`A167595(A147081(n+2))`
-/

namespace A146845.P16250939219834242672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167595 (A147081 (n + 2)).toNat

end

end A146845.P16250939219834242672

/-! ## A146845.P17501920616464787559

`A071854(A121690(n))`
-/

namespace A146845.P17501920616464787559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071854 (A121690 n).toNat

end

end A146845.P17501920616464787559

/-! ## A146845.P13260070060835755566

`A196386(A019500(n))`
-/

namespace A146845.P13260070060835755566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196386 (A019500 n).toNat

end

end A146845.P13260070060835755566

/-!
# A146846: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1001-1111-1000 pattern in any orientation.

The programs for A146846, there is no canonical definition to state claims against.
-/

/-! ## A146846.P6921544439345797066

`A099375(A149487(n)+A112492(n))`
-/

namespace A146846.P6921544439345797066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 (A149487 n + A112492 n).toNat

end

end A146846.P6921544439345797066

/-! ## A146846.P13041246537704375863

`A212321(A025479(n+1)+A000111(n))`
-/

namespace A146846.P13041246537704375863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212321 (A025479 (n + 1) + A000111 n).toNat

end

end A146846.P13041246537704375863

/-! ## A146846.P15561246421596411004

`A106950(n+1)%A129739(A325325(n))`
-/

namespace A146846.P15561246421596411004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106950 (n + 1)) (A129739 (A325325 n).toNat)

end

end A146846.P15561246421596411004

/-! ## A146846.P15911645386466401978

`and(A143567(n), A143577(A135255(n+1)))`
-/

namespace A146846.P15911645386466401978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A143567 n) (A143577 (A135255 (n + 1)).toNat)

end

end A146846.P15911645386466401978

/-!
# A146847: Number of n X n binary arrays with all ones connected only in a 1100-1111-0001 pattern in any orientation.

The programs for A146847, there is no canonical definition to state claims against.
-/

/-! ## A146847.P1636190449977008145

`A146849(2*n+3)`
-/

namespace A146847.P1636190449977008145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146849 (2 * n + 3)

end

end A146847.P1636190449977008145

/-!
# A146848: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-1111-0001 pattern in any orientation.

The programs for A146848, there is no canonical definition to state claims against.
-/

/-! ## A146848.P9005488370856424132

`or(A146643(n+1), A211111(A000111(n)))`
-/

namespace A146848.P9005488370856424132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146643 (n + 1)) (A211111 (A000111 n).toNat)

end

end A146848.P9005488370856424132

/-! ## A146848.P11114887996737399391

`or(A146715(n+1), A211111(A000111(n)))`
-/

namespace A146848.P11114887996737399391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146715 (n + 1)) (A211111 (A000111 n).toNat)

end

end A146848.P11114887996737399391

/-! ## A146848.P14311628288086225279

`or(A056974(A151451(n))², A146715(n+1))`
-/

namespace A146848.P14311628288086225279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A056974 (A151451 n).toNat ^ 2) (A146715 (n + 1))

end

end A146848.P14311628288086225279

/-!
# A146850: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-1111-0001 pattern in any orientation.

The programs for A146850, there is no canonical definition to state claims against.
-/

/-! ## A146850.P18088260859359224613

`A146852(2*n+3)`
-/

namespace A146850.P18088260859359224613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146852 (2 * n + 3)

end

end A146850.P18088260859359224613

/-!
# A146851: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-1111-0001 pattern in any orientation.

The programs for A146851, there is no canonical definition to state claims against.
-/

/-! ## A146851.P15234814246194084836

`A147182(n+1)+A146646(n+1)-A294748(A146417(n+1))`
-/

namespace A146851.P15234814246194084836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147182 (n + 1) + A146646 (n + 1) - A294748 (A146417 (n + 1)).toNat

end

end A146851.P15234814246194084836

/-! ## A146851.P12039540956155750015

`A146175(A051053(n))`
-/

namespace A146851.P12039540956155750015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146175 (A051053 n).toNat

end

end A146851.P12039540956155750015

/-! ## A146851.P6573323530347695441

`A004438(A147031(n+1))`
-/

namespace A146851.P6573323530347695441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004438 (A147031 (n + 1)).toNat

end

end A146851.P6573323530347695441

/-! ## A146851.P8354804467741397147

`A147182(A043317(n+1))`
-/

namespace A146851.P8354804467741397147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147182 (A043317 (n + 1)).toNat

end

end A146851.P8354804467741397147

/-! ## A146851.P1836261719608822315

`A072088(A147182(n+1))`
-/

namespace A146851.P1836261719608822315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A147182 (n + 1)).toNat

end

end A146851.P1836261719608822315

/-!
# A146852: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-1111-0001 pattern in any orientation.

The programs for A146852, there is no canonical definition to state claims against.
-/

/-! ## A146852.P6876527175446856955

`A146850(A028310(floor(n/2)))`
-/

namespace A146852.P6876527175446856955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146850 (A028310 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A146852.P6876527175446856955

/-! ## A146852.P17017026759832681629

`A146836(n+1)+A125157(A147433(n+1))-A147510(n+1)`
-/

namespace A146852.P17017026759832681629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146836 (n + 1) + A125157 (A147433 (n + 1)).toNat - A147510 (n + 1)

end

end A146852.P17017026759832681629

/-! ## A146852.P12179026743710809211

`A056670(A147093(n+1))`
-/

namespace A146852.P12179026743710809211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056670 (A147093 (n + 1)).toNat

end

end A146852.P12179026743710809211

/-! ## A146852.P5636001454081614479

`A146876(A067033(n+1))`
-/

namespace A146852.P5636001454081614479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146876 (A067033 (n + 1)).toNat

end

end A146852.P5636001454081614479

/-! ## A146852.P5937883611684973233

`A073050(A146410(n+1))`
-/

namespace A146852.P5937883611684973233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073050 (A146410 (n + 1)).toNat

end

end A146852.P5937883611684973233

/-!
# A146853: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-1111-0001 pattern in any orientation.

The programs for A146853, there is no canonical definition to state claims against.
-/

/-! ## A146853.P1726062734405068099

`A183106(A100135(n))`
-/

namespace A146853.P1726062734405068099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183106 (A100135 n).toNat

end

end A146853.P1726062734405068099

/-! ## A146853.P2580016310887528433

`A356378(A099132(n))`
-/

namespace A146853.P2580016310887528433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356378 (A099132 n).toNat

end

end A146853.P2580016310887528433

/-! ## A146853.P14022399022435337589

`A162343(A146672(n+1))`
-/

namespace A146853.P14022399022435337589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162343 (A146672 (n + 1)).toNat

end

end A146853.P14022399022435337589

/-! ## A146853.P2464309149184321446

`A213257(A147137(n+1))`
-/

namespace A146853.P2464309149184321446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213257 (A147137 (n + 1)).toNat

end

end A146853.P2464309149184321446

/-! ## A146853.P1243157343220642272

`A136218(A023425(n))`
-/

namespace A146853.P1243157343220642272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136218 (A023425 n).toNat

end

end A146853.P1243157343220642272

/-!
# A146854: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-1111-0001 pattern in any orientation.

The programs for A146854, there is no canonical definition to state claims against.
-/

/-! ## A146854.P2891390965710624234

`A265384(A251176(n))`
-/

namespace A146854.P2891390965710624234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265384 (A251176 n).toNat

end

end A146854.P2891390965710624234

/-! ## A146854.P14045029151619308365

`or(A108142(n+1), A141099(A027994(n)))`
-/

namespace A146854.P14045029151619308365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A108142 (n + 1)) (A141099 (A027994 n).toNat)

end

end A146854.P14045029151619308365

/-! ## A146854.P13760923747152998292

`or(A134332(A147281(n+4)), A147260(n+1))`
-/

namespace A146854.P13760923747152998292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A134332 (A147281 (n + 4)).toNat) (A147260 (n + 1))

end

end A146854.P13760923747152998292

/-!
# A146855: Number of n X n binary arrays with all ones connected only in a 1101-0111-0100 pattern in any orientation.

The programs for A146855, there is no canonical definition to state claims against.
-/

/-! ## A146855.P10722316790017097762

`A146857(2*(n+2))`
-/

namespace A146855.P10722316790017097762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146857 (2 * (n + 2))

end

end A146855.P10722316790017097762

/-!
# A146856: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1101-0111-0100 pattern in any orientation.

The programs for A146856, there is no canonical definition to state claims against.
-/

/-! ## A146856.P16453984832474299249

`A187794(A291242(n))+A146832(n+1)`
-/

namespace A146856.P16453984832474299249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187794 (A291242 n).toNat + A146832 (n + 1)

end

end A146856.P16453984832474299249

/-! ## A146856.P5080589251915702066

`A335784(A309861(n))+A146776(n+1)`
-/

namespace A146856.P5080589251915702066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335784 (A309861 n).toNat + A146776 (n + 1)

end

end A146856.P5080589251915702066

/-! ## A146856.P16776223131031686160

`A335784(A309861(n))+A147202(n+1)`
-/

namespace A146856.P16776223131031686160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335784 (A309861 n).toNat + A147202 (n + 1)

end

end A146856.P16776223131031686160

/-! ## A146856.P16549802185239763855

`A314397(A000001(n+2)*A165655(n))`
-/

namespace A146856.P16549802185239763855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314397 (A000001 (n + 2) * A165655 n).toNat

end

end A146856.P16549802185239763855

/-! ## A146856.P8145681894836357588

`A007599(xor(A050048(n+1), A353999(n)))`
-/

namespace A146856.P8145681894836357588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007599 (Int.xor (A050048 (n + 1)) (A353999 n)).toNat

end

end A146856.P8145681894836357588

/-!
# A146857: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1101-0111-0100 pattern in any orientation.

The programs for A146857, there is no canonical definition to state claims against.
-/

/-! ## A146857.P3216490271187297671

`A146855(∏{e}[A038754(n), #])`
-/

namespace A146857.P3216490271187297671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146855 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A146857.P3216490271187297671

/-! ## A146857.P11092834519917494739

`A219931(A146367(n+1))`
-/

namespace A146857.P11092834519917494739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219931 (A146367 (n + 1)).toNat

end

end A146857.P11092834519917494739

/-!
# A146858: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1101-0111-0100 pattern in any orientation.

The programs for A146858, there is no canonical definition to state claims against.
-/

/-! ## A146858.P17616905276114338635

`A146860(2*n+3)`
-/

namespace A146858.P17616905276114338635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146860 (2 * n + 3)

end

end A146858.P17616905276114338635

/-!
# A146859: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1101-0111-0100 pattern in any orientation.

The programs for A146859, there is no canonical definition to state claims against.
-/

/-! ## A146859.P4368817737632938753

`or(A146779(n+1), A184964(A165110(n)))`
-/

namespace A146859.P4368817737632938753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146779 (n + 1)) (A184964 (A165110 n).toNat)

end

end A146859.P4368817737632938753

/-!
# A146860: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1101-0111-0100 pattern in any orientation.

The programs for A146860, there is no canonical definition to state claims against.
-/

/-! ## A146860.P5760849836853750304

`A147510(n+1)+A147167(n+1)-A125157(A147433(n+1))`
-/

namespace A146860.P5760849836853750304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147510 (n + 1) + A147167 (n + 1) - A125157 (A147433 (n + 1)).toNat

end

end A146860.P5760849836853750304

/-!
# A146861: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1101-0111-0100 pattern in any orientation.

The programs for A146861, there is no canonical definition to state claims against.
-/

/-! ## A146861.P7195623057477115252

`A145265(A146904(n+1))`
-/

namespace A146861.P7195623057477115252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145265 (A146904 (n + 1)).toNat

end

end A146861.P7195623057477115252

/-! ## A146861.P11638329301468194624

`A194974(A146781(n+1))`
-/

namespace A146861.P11638329301468194624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194974 (A146781 (n + 1)).toNat

end

end A146861.P11638329301468194624

/-! ## A146861.P15995549338913713095

`A347689(A229885(n))+A229885(n)`
-/

namespace A146861.P15995549338913713095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347689 (A229885 n).toNat + A229885 n

end

end A146861.P15995549338913713095

/-! ## A146861.P7322602890613472400

`A193592(A053156(n+1)%A173253(n))`
-/

namespace A146861.P7322602890613472400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (Int.tmod (A053156 (n + 1)) (A173253 n)).toNat

end

end A146861.P7322602890613472400

/-! ## A146861.P192389284885472699

`or(A022307(A146850(n+1)), A146781(n+1))`
-/

namespace A146861.P192389284885472699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A022307 (A146850 (n + 1)).toNat) (A146781 (n + 1))

end

end A146861.P192389284885472699

/-!
# A146862: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1101-0111-0100 pattern in any orientation.

The programs for A146862, there is no canonical definition to state claims against.
-/

/-! ## A146862.P4091473416508816415

`A007306(C(A000900(n), 2))`
-/

namespace A146862.P4091473416508816415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (Nat.choose (A000900 n).toNat 2)

end

end A146862.P4091473416508816415

/-! ## A146862.P16668864342417591433

`8*A289120(A326341(n))+1`
-/

namespace A146862.P16668864342417591433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A289120 (A326341 n).toNat + 1

end

end A146862.P16668864342417591433

/-! ## A146862.P16352707577155917658

`and(A186935(n+1), A323358(2*n+3))+1`
-/

namespace A146862.P16352707577155917658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A186935 (n + 1)) (A323358 (2 * n + 3)) + 1

end

end A146862.P16352707577155917658

/-! ## A146862.P2633310516485698094

`A114512(A341576(3*n)%A351935(n))`
-/

namespace A146862.P2633310516485698094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114512 (Int.tmod (A341576 (3 * n)) (A351935 n)).toNat

end

end A146862.P2633310516485698094

/-!
# A146863: Number of n X n binary arrays with all ones connected only in a 1101-1111 pattern in any orientation.

The programs for A146863, there is no canonical definition to state claims against.
-/

/-! ## A146863.P11882254514832380679

`A146865(2*n+3)`
-/

namespace A146863.P11882254514832380679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146865 (2 * n + 3)

end

end A146863.P11882254514832380679

/-!
# A146865: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1101-1111 pattern in any orientation.

The programs for A146865, there is no canonical definition to state claims against.
-/

/-! ## A146865.P825143909277181102

`A146863(ceil((A030173(2*(n+1))-A210436(n))/4))`
-/

namespace A146865.P825143909277181102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146863 ⌈(A030173 (2 * (n + 1)) - A210436 n : ℚ) / 4⌉.toNat

end

end A146865.P825143909277181102

/-! ## A146865.P3424491937102255593

`A113005(A146367(n+1))`
-/

namespace A146865.P3424491937102255593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113005 (A146367 (n + 1)).toNat

end

end A146865.P3424491937102255593

/-! ## A146865.P10442112311996069767

`A200922(A146471(n+1))`
-/

namespace A146865.P10442112311996069767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200922 (A146471 (n + 1)).toNat

end

end A146865.P10442112311996069767

/-! ## A146865.P4163870819838035234

`A215824(A147045(n+1))`
-/

namespace A146865.P4163870819838035234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215824 (A147045 (n + 1)).toNat

end

end A146865.P4163870819838035234

/-!
# A146866: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1101-1111 pattern in any orientation.

The programs for A146866, there is no canonical definition to state claims against.
-/

/-! ## A146866.P11046027023552316639

`A146868(2*n+3)`
-/

namespace A146866.P11046027023552316639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146868 (2 * n + 3)

end

end A146866.P11046027023552316639

/-!
# A146867: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1101-1111 pattern in any orientation.

The programs for A146867, there is no canonical definition to state claims against.
-/

/-! ## A146867.P14275754248227501086

`A366568(A274142(n)+A000196(n))`
-/

namespace A146867.P14275754248227501086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366568 (A274142 n + A000196 n).toNat

end

end A146867.P14275754248227501086

/-! ## A146867.P781725200619608705

`A277604(A067953(n+1))`
-/

namespace A146867.P781725200619608705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277604 (A067953 (n + 1)).toNat

end

end A146867.P781725200619608705

/-! ## A146867.P7650206297895615273

`A146827(A043317(n+2))`
-/

namespace A146867.P7650206297895615273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146827 (A043317 (n + 2)).toNat

end

end A146867.P7650206297895615273

/-! ## A146867.P15696900061119652300

`A096894(A146827(n+2))`
-/

namespace A146867.P15696900061119652300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096894 (A146827 (n + 2)).toNat

end

end A146867.P15696900061119652300

/-! ## A146867.P3352840170606150577

`A112649(A147189(n+2))`
-/

namespace A146867.P3352840170606150577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112649 (A147189 (n + 2)).toNat

end

end A146867.P3352840170606150577

/-!
# A146869: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1101-1111 pattern in any orientation.

The programs for A146869, there is no canonical definition to state claims against.
-/

/-! ## A146869.P16156832087584515323

`A095289(A146236(n+2))`
-/

namespace A146869.P16156832087584515323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095289 (A146236 (n + 2)).toNat

end

end A146869.P16156832087584515323

/-! ## A146869.P17107206582888880805

`or(1, A292373(A336616(n)))`
-/

namespace A146869.P17107206582888880805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A292373 (A336616 n).toNat)

end

end A146869.P17107206582888880805

/-! ## A146869.P7548700540726807054

`A287730(5*A023425(n)²)`
-/

namespace A146869.P7548700540726807054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287730 (5 * A023425 n ^ 2).toNat

end

end A146869.P7548700540726807054

/-! ## A146869.P13038155217923078580

`or(1, A067032(A153678(n+1)))`
-/

namespace A146869.P13038155217923078580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A067032 (A153678 (n + 1)).toNat)

end

end A146869.P13038155217923078580

/-!
# A146871: Number of n X n binary arrays with all ones connected only in a 1110-0100-0111 pattern in any orientation.

The programs for A146871, there is no canonical definition to state claims against.
-/

/-! ## A146871.P1924781448546382226

`A146873(2*n+3)`
-/

namespace A146871.P1924781448546382226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146873 (2 * n + 3)

end

end A146871.P1924781448546382226

/-!
# A146872: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1110-0100-0111 pattern in any orientation.

The programs for A146872, there is no canonical definition to state claims against.
-/

/-! ## A146872.P3960979951870986742

`and(-A146789(A146787(n+1)), A146792(n+1))`
-/

namespace A146872.P3960979951870986742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A146789 (A146787 (n + 1)).toNat) (A146792 (n + 1))

end

end A146872.P3960979951870986742

/-!
# A146874: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1110-0100-0111 pattern in any orientation.

The programs for A146874, there is no canonical definition to state claims against.
-/

/-! ## A146874.P553819545301561534

`A146876(2*n+3)`
-/

namespace A146874.P553819545301561534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146876 (2 * n + 3)

end

end A146874.P553819545301561534

/-! ## A146874.P1596321416619671854

`A129260(A146928(n+2))`
-/

namespace A146874.P1596321416619671854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129260 (A146928 (n + 2)).toNat

end

end A146874.P1596321416619671854

/-! ## A146874.P16854190940623801329

`filter[A027353(3*n+1), A324964(#)]`
-/

namespace A146874.P16854190940623801329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027353 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324964 (f1 j).toNat = 1) n)

end

end A146874.P16854190940623801329

/-! ## A146874.P8938305378103354220

`A118113(A212278(A000045(A000045(n))))`
-/

namespace A146874.P8938305378103354220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118113 (A212278 (A000045 (A000045 n).toNat).toNat).toNat

end

end A146874.P8938305378103354220

/-!
# A146875: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1110-0100-0111 pattern in any orientation.

The programs for A146875, there is no canonical definition to state claims against.
-/

/-! ## A146875.P12898330642009454464

`A146590(A051053(n))`
-/

namespace A146875.P12898330642009454464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146590 (A051053 n).toNat

end

end A146875.P12898330642009454464

/-! ## A146875.P1017053431566684448

`A147205(A043317(n+1))`
-/

namespace A146875.P1017053431566684448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147205 (A043317 (n + 1)).toNat

end

end A146875.P1017053431566684448

/-! ## A146875.P10773841107162739526

`A249298(A147473(n+1))`
-/

namespace A146875.P10773841107162739526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249298 (A147473 (n + 1)).toNat

end

end A146875.P10773841107162739526

/-!
# A146876: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1110-0100-0111 pattern in any orientation.

The programs for A146876, there is no canonical definition to state claims against.
-/

/-! ## A146876.P12347537956431446308

`A146874(A130779(n)+A004526(n))`
-/

namespace A146876.P12347537956431446308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146874 (A130779 n + A004526 n).toNat

end

end A146876.P12347537956431446308

/-!
# A146877: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1110-0100-0111 pattern in any orientation.

The programs for A146877, there is no canonical definition to state claims against.
-/

/-! ## A146877.P1455898614111234027

`A147207(A081408(n))`
-/

namespace A146877.P1455898614111234027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147207 (A081408 n).toNat

end

end A146877.P1455898614111234027

/-! ## A146877.P12326874590842696603

`A355072(A229885(n))`
-/

namespace A146877.P12326874590842696603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355072 (A229885 n).toNat

end

end A146877.P12326874590842696603

/-! ## A146877.P16774594260994221992

`A072088(A147207(n+1))`
-/

namespace A146877.P16774594260994221992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A147207 (n + 1)).toNat

end

end A146877.P16774594260994221992

/-! ## A146877.P5320191180203522540

`A391187(A307397(n+1))`
-/

namespace A146877.P5320191180203522540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391187 (A307397 (n + 1)).toNat

end

end A146877.P5320191180203522540

/-! ## A146877.P4453756013404817231

`A053534(A000322(n))`
-/

namespace A146877.P4453756013404817231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053534 (A000322 n).toNat

end

end A146877.P4453756013404817231

/-!
# A146878: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1110-0100-0111 pattern in any orientation.

The programs for A146878, there is no canonical definition to state claims against.
-/

/-! ## A146878.P7952356326296442982

`A283977(abs(∑[9*a(n-1)]))` with `a(0)=2, a(1)=-4, a(2)=0, a(3)=1`
-/

namespace A146878.P7952356326296442982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, -4, 0, 1] fun n f1 =>
  9 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283977 |∑ j ∈ Finset.range (n + 1), f1 j|.toNat

end

end A146878.P7952356326296442982

/-! ## A146878.P7800461731793354682

`A005707(A052947(n)!)`
-/

namespace A146878.P7800461731793354682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005707 (Nat.factorial (A052947 n).toNat)

end

end A146878.P7800461731793354682

/-! ## A146878.P18321538328836238741

`A078898(or(5, A267385(n)))`
-/

namespace A146878.P18321538328836238741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (Int.lor 5 (A267385 n)).toNat

end

end A146878.P18321538328836238741

/-! ## A146878.P9222259893641875494

`∑[and(A010563(n), A130915(n))]`
-/

namespace A146878.P9222259893641875494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010563 n) (A130915 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146878.P9222259893641875494

/-!
# A146880: A symmetrical triangle sequence of coefficients : p(x,n)=If[n == 0, 1, (x + 1)^n + Sum[(1 + Mod[Binomial[n, m], 2])*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146880, the canonical program `A146880.P13675301368691987639` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146880 has offset 0).

The definition of A146880 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146880.P13675301368691987639

`xor(-A173741(n), -2)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A146880

/-- `xor(-A173741(n), -2)` -/
def P13675301368691987639.Spec : Prop :=
  ∀ n, P13675301368691987639.a n = A146880 n

theorem P13675301368691987639.correct : P13675301368691987639.Spec := by
  intro n
  simp only [A146880]

end A146880

/-! ## A146880.P4717795949668152962

`xor(1, abs(2-A173742(n))-1)`
-/

namespace A146880.P4717795949668152962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (|2 - A173742 n| - 1)

end

end A146880.P4717795949668152962

namespace A146880

/-- `xor(1, abs(2-A173742(n))-1)` -/
def P4717795949668152962.Spec : Prop :=
  ∀ n, P4717795949668152962.a n = A146880 n

end A146880

/-! ## A146880.P16320177304687633770

`A173740(n)+and(2, A132046(n))`
-/

namespace A146880.P16320177304687633770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173740 n + Int.land 2 (A132046 n)

end

end A146880.P16320177304687633770

namespace A146880

/-- `A173740(n)+and(2, A132046(n))` -/
def P16320177304687633770.Spec : Prop :=
  ∀ n, P16320177304687633770.a n = A146880 n

end A146880

/-! ## A146880.P14667383424383450425

`A173740(n)+and(2, A132729(n))`
-/

namespace A146880.P14667383424383450425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173740 n + Int.land 2 (A132729 n)

end

end A146880.P14667383424383450425

namespace A146880

/-- `A173740(n)+and(2, A132729(n))` -/
def P14667383424383450425.Spec : Prop :=
  ∀ n, P14667383424383450425.a n = A146880 n

end A146880

/-! ## A146880.P2710087283620715930

`A173740(n)+and(2, A132737(n))`
-/

namespace A146880.P2710087283620715930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173740 n + Int.land 2 (A132737 n)

end

end A146880.P2710087283620715930

namespace A146880

/-- `A173740(n)+and(2, A132737(n))` -/
def P2710087283620715930.Spec : Prop :=
  ∀ n, P2710087283620715930.a n = A146880 n

end A146880

/-! ## A146880.P8162818773997906607

`A173741(n)-and(2, A132731(n))`
-/

namespace A146880.P8162818773997906607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173741 n - Int.land 2 (A132731 n)

end

end A146880.P8162818773997906607

namespace A146880

/-- `A173741(n)-and(2, A132731(n))` -/
def P8162818773997906607.Spec : Prop :=
  ∀ n, P8162818773997906607.a n = A146880 n

end A146880

/-! ## A146880.P15546950252489881614

`A004442(A173741(n)-1)`
-/

namespace A146880.P15546950252489881614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A173741 n - 1).toNat

end

end A146880.P15546950252489881614

namespace A146880

/-- `A004442(A173741(n)-1)` -/
def P15546950252489881614.Spec : Prop :=
  ∀ n, P15546950252489881614.a n = A146880 n

end A146880

/-! ## A146880.P813652334576447297

`xor(1, A114637(A173740(n)))`
-/

namespace A146880.P813652334576447297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A114637 (A173740 n).toNat)

end

end A146880.P813652334576447297

namespace A146880

/-- `xor(1, A114637(A173740(n)))` -/
def P813652334576447297.Spec : Prop :=
  ∀ n, P813652334576447297.a n = A146880 n

end A146880

/-! ## A146880.P3437839037788030181

`xor(1, A074764(A132735(n))-1)`
-/

namespace A146880.P3437839037788030181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A074764 (A132735 n).toNat - 1)

end

end A146880.P3437839037788030181

namespace A146880

/-- `xor(1, A074764(A132735(n))-1)` -/
def P3437839037788030181.Spec : Prop :=
  ∀ n, P3437839037788030181.a n = A146880 n

end A146880

/-! ## A146880.P9380439623328933385

`A173740(n)+and(2, A152236(n))`
-/

namespace A146880.P9380439623328933385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173740 n + Int.land 2 (A152236 n)

end

end A146880.P9380439623328933385

namespace A146880

/-- `A173740(n)+and(2, A152236(n))` -/
def P9380439623328933385.Spec : Prop :=
  ∀ n, P9380439623328933385.a n = A146880 n

end A146880

/-!
# A146881: A symmetrical triangle sequence of coefficients : p(x,n)=If[n == 0, 1, (x + 1)^n + Sum[(1 + Mod[Binomial[n, m], 4])*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146881, the canonical program `A146881.P4339585944518944258` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146881 has offset 0).

The definition of A146881 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146881.P4339585944518944258

`xor(2, A146880(n)+1)+1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A146881

/-- `xor(2, A146880(n)+1)+1` -/
def P4339585944518944258.Spec : Prop :=
  ∀ n, P4339585944518944258.a n = A146881 n

theorem P4339585944518944258.correct : P4339585944518944258.Spec := by
  intro n
  simp only [A146881]

end A146881

/-! ## A146881.P2394073369480394082

`A146880(n)+and(4, A132046(n))`
-/

namespace A146881.P2394073369480394082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146880 n + Int.land 4 (A132046 n)

end

end A146881.P2394073369480394082

namespace A146881

/-- `A146880(n)+and(4, A132046(n))` -/
def P2394073369480394082.Spec : Prop :=
  ∀ n, P2394073369480394082.a n = A146881 n

end A146881

/-! ## A146881.P15513226656318627466

`A173740(n)+and(6, A132046(n))`
-/

namespace A146881.P15513226656318627466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173740 n + Int.land 6 (A132046 n)

end

end A146881.P15513226656318627466

namespace A146881

/-- `A173740(n)+and(6, A132046(n))` -/
def P15513226656318627466.Spec : Prop :=
  ∀ n, P15513226656318627466.a n = A146881 n

end A146881

/-! ## A146881.P13341022365935919590

`A173740(n)+and(6, A132737(n))`
-/

namespace A146881.P13341022365935919590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173740 n + Int.land 6 (A132737 n)

end

end A146881.P13341022365935919590

namespace A146881

/-- `A173740(n)+and(6, A132737(n))` -/
def P13341022365935919590.Spec : Prop :=
  ∀ n, P13341022365935919590.a n = A146881 n

end A146881

/-! ## A146881.P2217036837002772680

`xor(2, A014681(A173741(n)))+1`
-/

namespace A146881.P2217036837002772680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A014681 (A173741 n).toNat) + 1

end

end A146881.P2217036837002772680

namespace A146881

/-- `xor(2, A014681(A173741(n)))+1` -/
def P2217036837002772680.Spec : Prop :=
  ∀ n, P2217036837002772680.a n = A146881 n

end A146881

/-! ## A146881.P16160197018742065749

`A146880(n)+and(4, A152236(n))`
-/

namespace A146881.P16160197018742065749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146880 n + Int.land 4 (A152236 n)

end

end A146881.P16160197018742065749

namespace A146881

/-- `A146880(n)+and(4, A152236(n))` -/
def P16160197018742065749.Spec : Prop :=
  ∀ n, P16160197018742065749.a n = A146881 n

end A146881

/-! ## A146881.P6833356643098422690

`A173740(n)+and(6, A152236(n))`
-/

namespace A146881.P6833356643098422690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173740 n + Int.land 6 (A152236 n)

end

end A146881.P6833356643098422690

namespace A146881

/-- `A173740(n)+and(6, A152236(n))` -/
def P6833356643098422690.Spec : Prop :=
  ∀ n, P6833356643098422690.a n = A146881 n

end A146881

/-!
# A146882: a(n) = 5*(4^(n+1) - 1)/3.

The programs for A146882, the canonical program `A146882.P13489786538087814931` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146882 has offset 0).

The definition of A146882 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A146882.anchor (n : ℕ) : (A146882 n : ℚ) = (5 * ((4 ^ (n + 1) : ℤ) - 1) : ℚ) / 3` in `Proof.A146.A146882`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146882.P351714264188884449

`ogf(5/(1-5x+4x^2))`
-/

namespace A146882.P351714264188884449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5] [1, -5, 4] n

end

end A146882.P351714264188884449

namespace A146882

/-- `ogf(5/(1-5x+4x^2))` -/
def P351714264188884449.Spec : Prop :=
  ∀ n, P351714264188884449.a n = A146882 n

end A146882

/-! ## A146882.P3893661356404191241

`5/3*(2^(2*n+2)-1)`
-/

namespace A146882.P3893661356404191241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 3 * ((2 ^ (2 * n + 2) : ℤ) - 1 : ℚ)

end

end A146882.P3893661356404191241

namespace A146882

/-- `5/3*(2^(2*n+2)-1)` -/
def P3893661356404191241.Spec : Prop :=
  ∀ n, P3893661356404191241.a n = (A146882 n : ℚ)

end A146882

/-! ## A146882.P13489786538087814931

`5*(4^(n+1)-1)/3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146882

/-- `5*(4^(n+1)-1)/3` -/
def P13489786538087814931.Spec : Prop :=
  ∀ n, P13489786538087814931.a n = (A146882 n : ℚ)

end A146882

/-! ## A146882.P6027008975181151435

`∑[lcm(4^n, 5)]`
-/

namespace A146882.P6027008975181151435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (4 ^ n) 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146882.P6027008975181151435

namespace A146882

/-- `∑[lcm(4^n, 5)]` -/
def P6027008975181151435.Spec : Prop :=
  ∀ n, (P6027008975181151435.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P9432374060727844508

`∑[record[4*T(n-1,k)]]` with `a(0)=5`
-/

namespace A146882.P9432374060727844508
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [5] fun n f2 =>
  4 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146882.P9432374060727844508

namespace A146882

/-- `∑[record[4*T(n-1,k)]]` -/
def P9432374060727844508.Spec : Prop :=
  ∀ n, (P9432374060727844508.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P5231627523118091239

`∑[record[4*T(n-1,k-1)]]` with `a(0)=5`
-/

namespace A146882.P5231627523118091239
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [5] fun n f2 =>
  4 * SequenceMachineLib.triUpLeft f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146882.P5231627523118091239

namespace A146882

/-- `∑[record[4*T(n-1,k-1)]]` -/
def P5231627523118091239.Spec : Prop :=
  ∀ n, (P5231627523118091239.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P11268847569335424328

`∑[4*a(n-1)]` with `a(0)=5`
-/

namespace A146882.P11268847569335424328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146882.P11268847569335424328

namespace A146882

/-- `∑[4*a(n-1)]` -/
def P11268847569335424328.Spec : Prop :=
  ∀ n, (P11268847569335424328.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P9452501734187416696

`or(1, ∑[5*4^n])`
-/

namespace A146882.P9452501734187416696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * 4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A146882.P9452501734187416696

namespace A146882

/-- `or(1, ∑[5*4^n])` -/
def P9452501734187416696.Spec : Prop :=
  ∀ n, (P9452501734187416696.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P17704038575119106027

`∑[record[5*(-2)^n]]`
-/

namespace A146882.P17704038575119106027
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (-2) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146882.P17704038575119106027

namespace A146882

/-- `∑[record[5*(-2)^n]]` -/
def P17704038575119106027.Spec : Prop :=
  ∀ n, P17704038575119106027.a n = A146882 n

end A146882

/-! ## A146882.P18373282645956752293

`4*a(n-1)+5` with `a(0)=5`
-/

namespace A146882.P18373282645956752293
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  4 * a (n - 1) + 5

end

end A146882.P18373282645956752293

namespace A146882

/-- `4*a(n-1)+5` -/
def P18373282645956752293.Spec : Prop :=
  ∀ n, (P18373282645956752293.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P12218231590155010351

`lcm(4, a(n-1))+5` with `a(0)=5`
-/

namespace A146882.P12218231590155010351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  Nat.lcm 4 (a (n - 1)) + 5

end

end A146882.P12218231590155010351

namespace A146882

/-- `lcm(4, a(n-1))+5` -/
def P12218231590155010351.Spec : Prop :=
  ∀ n, (P12218231590155010351.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P7397991226240495805

`xor(13, 4*a(n-1))` with `a(0)=5`
-/

namespace A146882.P7397991226240495805
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  Nat.xor 13 (4 * a (n - 1))

end

end A146882.P7397991226240495805

namespace A146882

/-- `xor(13, 4*a(n-1))` -/
def P7397991226240495805.Spec : Prop :=
  ∀ n, (P7397991226240495805.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P17227314234032776111

`∑[or(4^n, 4^(n+1))]`
-/

namespace A146882.P17227314234032776111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (4 ^ n) (4 ^ (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146882.P17227314234032776111

namespace A146882

/-- `∑[or(4^n, 4^(n+1))]` -/
def P17227314234032776111.Spec : Prop :=
  ∀ n, (P17227314234032776111.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P11086080160470283289

`∑[xor(4^n, 4^(n+1))]`
-/

namespace A146882.P11086080160470283289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (4 ^ n) (4 ^ (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146882.P11086080160470283289

namespace A146882

/-- `∑[xor(4^n, 4^(n+1))]` -/
def P11086080160470283289.Spec : Prop :=
  ∀ n, (P11086080160470283289.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P9686486767324575858

`9-4*(1-a(n-1))` with `a(0)=5`
-/

namespace A146882.P9686486767324575858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  9 - 4 * (1 - a (n - 1))

end

end A146882.P9686486767324575858

namespace A146882

/-- `9-4*(1-a(n-1))` -/
def P9686486767324575858.Spec : Prop :=
  ∀ n, P9686486767324575858.a n = A146882 n

end A146882

/-! ## A146882.P13523899736050764321

`∑[a(n-1)/(1/2)²]` with `a(0)=5`
-/

namespace A146882.P13523899736050764321
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) / ((1 : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146882.P13523899736050764321

namespace A146882

/-- `∑[a(n-1)/(1/2)²]` -/
def P13523899736050764321.Spec : Prop :=
  ∀ n, P13523899736050764321.a n = (A146882 n : ℚ)

end A146882

/-! ## A146882.P15509697063597593381

`a(n-1)/(1/2)²+5` with `a(0)=5`
-/

namespace A146882.P15509697063597593381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 + 5

end

end A146882.P15509697063597593381

namespace A146882

/-- `a(n-1)/(1/2)²+5` -/
def P15509697063597593381.Spec : Prop :=
  ∀ n, P15509697063597593381.a n = (A146882 n : ℚ)

end A146882

/-! ## A146882.P4979094315163469196

`5-a(n-1)/(3/4-1)` with `a(0)=5`
-/

namespace A146882.P4979094315163469196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  5 - a (n - 1) / ((3 : ℚ) / 4 - 1)

end

end A146882.P4979094315163469196

namespace A146882

/-- `5-a(n-1)/(3/4-1)` -/
def P4979094315163469196.Spec : Prop :=
  ∀ n, P4979094315163469196.a n = (A146882 n : ℚ)

end A146882

/-! ## A146882.P15500143620439515073

`4^(n+1)+a(n-1)+4^n` with `a(0)=5`
-/

namespace A146882.P15500143620439515073
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  4 ^ (n + 1) + (a (n - 1) + 4 ^ n)

end

end A146882.P15500143620439515073

namespace A146882

/-- `4^(n+1)+a(n-1)+4^n` -/
def P15500143620439515073.Spec : Prop :=
  ∀ n, (P15500143620439515073.a n : ℤ) = A146882 n

end A146882

/-! ## A146882.P15627277377770822111

`A159290(Δ[n²])`
-/

namespace A146882.P15627277377770822111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159290 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A146882.P15627277377770822111

namespace A146882

/-- `A159290(Δ[n²])` -/
def P15627277377770822111.Spec : Prop :=
  ∀ n, P15627277377770822111.a n = A146882 n

end A146882

/-!
# A146883: a(n) = 6 * Sum_{m=0..n} 5^m.

The programs for A146883, the canonical program `A146883.P14978134997887096401` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146883 has offset 0).

The definition of A146883 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146883.P10162103576770054322

`3*(5^(n+1)-1)/2`
-/

namespace A146883.P10162103576770054322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * ((5 ^ (n + 1) : ℤ) - 1) : ℚ) / 2

end

end A146883.P10162103576770054322

namespace A146883

/-- `3*(5^(n+1)-1)/2` -/
def P10162103576770054322.Spec : Prop :=
  ∀ n, P10162103576770054322.a n = (A146883 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10162103576770054322.correct : P10162103576770054322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P10162103576770054322.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a]

end A146883

/-! ## A146883.P14978134997887096401

`6*A003463(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146883

/-- `6*A003463(n+1)` -/
def P14978134997887096401.Spec : Prop :=
  ∀ n, P14978134997887096401.a n = A146883 n

theorem P14978134997887096401.correct : P14978134997887096401.Spec := by
  intro n
  simp only [A146883]

end A146883

/-! ## A146883.P11661635578543273129

`∑[lcm(6, 5^n)]`
-/

namespace A146883.P11661635578543273129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 6 (5 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146883.P11661635578543273129

namespace A146883

/-- `∑[lcm(6, 5^n)]` -/
def P11661635578543273129.Spec : Prop :=
  ∀ n, (P11661635578543273129.a n : ℤ) = A146883 n

end A146883

/-! ## A146883.P12957066162439743620

`∑[record[5*T(n-1,k)]]` with `a(0)=6`
-/

namespace A146883.P12957066162439743620
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f2 =>
  5 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146883.P12957066162439743620

namespace A146883

/-- `∑[record[5*T(n-1,k)]]` -/
def P12957066162439743620.Spec : Prop :=
  ∀ n, (P12957066162439743620.a n : ℤ) = A146883 n

end A146883

/-! ## A146883.P12595045867402639060

`∑[record[5*T(n-1,k-1)]]` with `a(0)=6`
-/

namespace A146883.P12595045867402639060
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f2 =>
  5 * SequenceMachineLib.triUpLeft f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146883.P12595045867402639060

namespace A146883

/-- `∑[record[5*T(n-1,k-1)]]` -/
def P12595045867402639060.Spec : Prop :=
  ∀ n, (P12595045867402639060.a n : ℤ) = A146883 n

end A146883

/-! ## A146883.P13784333371401515938

`ogf(6/(1-6x+5x^2))`
-/

namespace A146883.P13784333371401515938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6] [1, -6, 5] n

end

end A146883.P13784333371401515938

namespace A146883

/-- `ogf(6/(1-6x+5x^2))` -/
def P13784333371401515938.Spec : Prop :=
  ∀ n, P13784333371401515938.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13784333371401515938.correct : P13784333371401515938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P13784333371401515938.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a]

end A146883

/-! ## A146883.P15276152810824410346

`∑[5*a(n-1)]` with `a(0)=6`
-/

namespace A146883.P15276152810824410346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146883.P15276152810824410346

namespace A146883

/-- `∑[5*a(n-1)]` -/
def P15276152810824410346.Spec : Prop :=
  ∀ n, (P15276152810824410346.a n : ℤ) = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15276152810824410346.correct : P15276152810824410346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P15276152810824410346.f1, A146883.P15276152810824410346.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a]

end A146883

/-! ## A146883.P16135922558279530202

`5*a(n-1)+6` with `a(0)=6`
-/

namespace A146883.P16135922558279530202
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  5 * a (n - 1) + 6

end

end A146883.P16135922558279530202

namespace A146883

/-- `5*a(n-1)+6` -/
def P16135922558279530202.Spec : Prop :=
  ∀ n, (P16135922558279530202.a n : ℤ) = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16135922558279530202.correct : P16135922558279530202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P16135922558279530202.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a]

end A146883

/-! ## A146883.P14493558156238035609

`lcm(5, a(n-1))+6` with `a(0)=6`
-/

namespace A146883.P14493558156238035609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  Nat.lcm 5 (a (n - 1)) + 6

end

end A146883.P14493558156238035609

namespace A146883

/-- `lcm(5, a(n-1))+6` -/
def P14493558156238035609.Spec : Prop :=
  ∀ n, (P14493558156238035609.a n : ℤ) = A146883 n

end A146883

/-! ## A146883.P11234267103471097479

`6-(a(n-1)-6*a(n-1))` with `a(0)=6`
-/

namespace A146883.P11234267103471097479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  6 - (a (n - 1) - 6 * a (n - 1))

end

end A146883.P11234267103471097479

namespace A146883

/-- `6-(a(n-1)-6*a(n-1))` -/
def P11234267103471097479.Spec : Prop :=
  ∀ n, P11234267103471097479.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11234267103471097479.correct : P11234267103471097479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P11234267103471097479.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a]

end A146883

/-! ## A146883.P5831747163318938377

`∑[A003948(n+1)]`
-/

namespace A146883.P5831747163318938377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003948 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146883.P5831747163318938377

namespace A146883

/-- `∑[A003948(n+1)]` -/
def P5831747163318938377.Spec : Prop :=
  ∀ n, P5831747163318938377.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5831747163318938377.correct : P5831747163318938377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P5831747163318938377.f1, A146883.P5831747163318938377.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A003948, A003948.P15387316857930907099.a]

end A146883

/-! ## A146883.P13542204365290894373

`A057651(n+1)-1`
-/

namespace A146883.P13542204365290894373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057651 (n + 1) - 1

end

end A146883.P13542204365290894373

namespace A146883

/-- `A057651(n+1)-1` -/
def P13542204365290894373.Spec : Prop :=
  ∀ n, P13542204365290894373.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13542204365290894373.correct : P13542204365290894373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P13542204365290894373.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A057651, A057651.P11740344156154487793.a]

end A146883

/-! ## A146883.P317536936090553952

`1-A165755(n+1)`
-/

namespace A146883.P317536936090553952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A165755 (n + 1)

end

end A146883.P317536936090553952

namespace A146883

/-- `1-A165755(n+1)` -/
def P317536936090553952.Spec : Prop :=
  ∀ n, P317536936090553952.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P317536936090553952.correct : P317536936090553952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P317536936090553952.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A165755, A165755.P2695702003617750033.a]

end A146883

/-! ## A146883.P1326843403149882524

`A199213(n+1)-2`
-/

namespace A146883.P1326843403149882524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199213 (n + 1) - 2

end

end A146883.P1326843403149882524

namespace A146883

/-- `A199213(n+1)-2` -/
def P1326843403149882524.Spec : Prop :=
  ∀ n, P1326843403149882524.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1326843403149882524.correct : P1326843403149882524.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P1326843403149882524.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A199213, A199213.P2741960896931320341.a]

end A146883

/-! ## A146883.P13435381862621465353

`2*A125833(n+1)`
-/

namespace A146883.P13435381862621465353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A125833 (n + 1)

end

end A146883.P13435381862621465353

namespace A146883

/-- `2*A125833(n+1)` -/
def P13435381862621465353.Spec : Prop :=
  ∀ n, P13435381862621465353.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13435381862621465353.correct : P13435381862621465353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P13435381862621465353.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A125833, A125833.P5165128951543181077.a]

end A146883

/-! ## A146883.P15814186924124528849

`3*A121177(n+2)`
-/

namespace A146883.P15814186924124528849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A121177 (n + 2)

end

end A146883.P15814186924124528849

namespace A146883

/-- `3*A121177(n+2)` -/
def P15814186924124528849.Spec : Prop :=
  ∀ n, P15814186924124528849.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15814186924124528849.correct : P15814186924124528849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P15814186924124528849.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A121177, A121177.P17894372759092932238.a]

end A146883

/-! ## A146883.P208418444622957307

`5*A057651(n)+1`
-/

namespace A146883.P208418444622957307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A057651 n + 1

end

end A146883.P208418444622957307

namespace A146883

/-- `5*A057651(n)+1` -/
def P208418444622957307.Spec : Prop :=
  ∀ n, P208418444622957307.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P208418444622957307.correct : P208418444622957307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P208418444622957307.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A057651, A057651.P11740344156154487793.a]

end A146883

/-! ## A146883.P3757864702630349942

`5*A199213(n)-4`
-/

namespace A146883.P3757864702630349942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A199213 n - 4

end

end A146883.P3757864702630349942

namespace A146883

/-- `5*A199213(n)-4` -/
def P3757864702630349942.Spec : Prop :=
  ∀ n, P3757864702630349942.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3757864702630349942.correct : P3757864702630349942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P3757864702630349942.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A199213, A199213.P2741960896931320341.a]

end A146883

/-! ## A146883.P4948977022512813151

`A026396(Δ[n²])-1`
-/

namespace A146883.P4948977022512813151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026396 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A146883.P4948977022512813151

namespace A146883

/-- `A026396(Δ[n²])-1` -/
def P4948977022512813151.Spec : Prop :=
  ∀ n, P4948977022512813151.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4948977022512813151.correct : P4948977022512813151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P4948977022512813151.f1, A146883.P4948977022512813151.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A026396, A026396.P1991859066648839927.a]

end A146883

/-! ## A146883.P11583894596715182522

`2*A026384(Δ[n²])`
-/

namespace A146883.P11583894596715182522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026384 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A146883.P11583894596715182522

namespace A146883

/-- `2*A026384(Δ[n²])` -/
def P11583894596715182522.Spec : Prop :=
  ∀ n, P11583894596715182522.a n = A146883 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11583894596715182522.correct : P11583894596715182522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146883] [A146883.P11583894596715182522.f1, A146883.P11583894596715182522.a, A146883.P14978134997887096401.a] [A003463, A003463.P9179413395597355560.a, A026384, A026384.P2266593069133610081.a]

end A146883

/-!
# A146884: a(n) = 7*Sum_{k=0..n} 6^k.

The programs for A146884, the canonical program `A146884.P12799212425996541917` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146884 has offset 0).

The definition of A146884 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146884.P14169900683908704361

`ogf(7/(1-7x+6x^2))`
-/

namespace A146884.P14169900683908704361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7] [1, -7, 6] n

end

end A146884.P14169900683908704361

namespace A146884

/-- `ogf(7/(1-7x+6x^2))` -/
def P14169900683908704361.Spec : Prop :=
  ∀ n, P14169900683908704361.a n = A146884 n

/-- Found by the tactic `generating_function`. -/
theorem P14169900683908704361.correct : P14169900683908704361.Spec := by
  sequence_tactic Tactics.generating_function [A146884] [A146884.P14169900683908704361.a, A146884.P12799212425996541917.a] [] {numerator := [7], denominator := [1, -7, 6], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A146884

/-! ## A146884.P6162300820593619448

`7/5*(6^(n+1)-1)`
-/

namespace A146884.P6162300820593619448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 : ℚ) / 5 * ((6 ^ (n + 1) : ℤ) - 1 : ℚ)

end

end A146884.P6162300820593619448

namespace A146884

/-- `7/5*(6^(n+1)-1)` -/
def P6162300820593619448.Spec : Prop :=
  ∀ n, P6162300820593619448.a n = (A146884 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6162300820593619448.correct : P6162300820593619448.Spec := by
  sequence_tactic Tactics.recursion_induction [A146884] [A146884.P6162300820593619448.a, A146884.P12799212425996541917.a] [] {seeds := 2, shifts := [1, 2], recursive := "canonical"}

end A146884

/-! ## A146884.P12799212425996541917

`7*a(n-1)-6*a(n-2)` with `a(0)=7, a(1)=49`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146884

/-- `7*a(n-1)-6*a(n-2)` -/
def P12799212425996541917.Spec : Prop :=
  ∀ n, P12799212425996541917.a n = A146884 n

theorem P12799212425996541917.correct : P12799212425996541917.Spec := by
  intro n
  simp only [A146884]

end A146884

/-! ## A146884.P8404628849166550719

`∑[lcm(7, 6^n)]`
-/

namespace A146884.P8404628849166550719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 7 (6 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146884.P8404628849166550719

namespace A146884

/-- `∑[lcm(7, 6^n)]` -/
def P8404628849166550719.Spec : Prop :=
  ∀ n, (P8404628849166550719.a n : ℤ) = A146884 n

end A146884

/-! ## A146884.P13637637530999437067

`∑[record[6*T(n-1,k-1)]]` with `a(0)=7`
-/

namespace A146884.P13637637530999437067
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f2 =>
  6 * SequenceMachineLib.triUpLeft f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146884.P13637637530999437067

namespace A146884

/-- `∑[record[6*T(n-1,k-1)]]` -/
def P13637637530999437067.Spec : Prop :=
  ∀ n, (P13637637530999437067.a n : ℤ) = A146884 n

end A146884

/-! ## A146884.P2338822263355467179

`∑[6*a(n-1)]` with `a(0)=7`
-/

namespace A146884.P2338822263355467179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146884.P2338822263355467179

namespace A146884

/-- `∑[6*a(n-1)]` -/
def P2338822263355467179.Spec : Prop :=
  ∀ n, (P2338822263355467179.a n : ℤ) = A146884 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2338822263355467179.correct : P2338822263355467179.Spec := by
  sequence_tactic Tactics.keepers_merged [A146884] [A146884.P2338822263355467179.f1, A146884.P2338822263355467179.a, A146884.P12799212425996541917.a] []

end A146884

/-! ## A146884.P2101167764856066956

`6*a(n-1)+7` with `a(0)=7`
-/

namespace A146884.P2101167764856066956
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  6 * a (n - 1) + 7

end

end A146884.P2101167764856066956

namespace A146884

/-- `6*a(n-1)+7` -/
def P2101167764856066956.Spec : Prop :=
  ∀ n, (P2101167764856066956.a n : ℤ) = A146884 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2101167764856066956.correct : P2101167764856066956.Spec := by
  sequence_tactic Tactics.keepers_merged [A146884] [A146884.P2101167764856066956.a, A146884.P12799212425996541917.a] []

end A146884

/-! ## A146884.P8175874948842106733

`lcm(6, a(n-1))+7` with `a(0)=7`
-/

namespace A146884.P8175874948842106733
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  Nat.lcm 6 (a (n - 1)) + 7

end

end A146884.P8175874948842106733

namespace A146884

/-- `lcm(6, a(n-1))+7` -/
def P8175874948842106733.Spec : Prop :=
  ∀ n, (P8175874948842106733.a n : ℤ) = A146884 n

end A146884

/-! ## A146884.P9691216015332242744

`7-(a(n-1)-7*a(n-1))` with `a(0)=7`
-/

namespace A146884.P9691216015332242744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  7 - (a (n - 1) - 7 * a (n - 1))

end

end A146884.P9691216015332242744

namespace A146884

/-- `7-(a(n-1)-7*a(n-1))` -/
def P9691216015332242744.Spec : Prop :=
  ∀ n, P9691216015332242744.a n = A146884 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9691216015332242744.correct : P9691216015332242744.Spec := by
  sequence_tactic Tactics.keepers_merged [A146884] [A146884.P9691216015332242744.a, A146884.P12799212425996541917.a] []

end A146884

/-! ## A146884.P9493894479959240191

`∑[A003949(n+1)]`
-/

namespace A146884.P9493894479959240191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003949 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146884.P9493894479959240191

namespace A146884

/-- `∑[A003949(n+1)]` -/
def P9493894479959240191.Spec : Prop :=
  ∀ n, P9493894479959240191.a n = A146884 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9493894479959240191.correct : P9493894479959240191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146884] [A146884.P9493894479959240191.f1, A146884.P9493894479959240191.a, A146884.P12799212425996541917.a] [A003949, A003949.P12922273811599293497.a]

end A146884

/-! ## A146884.P13671287456382556719

`A061801(n+1)-1`
-/

namespace A146884.P13671287456382556719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061801 (n + 1) - 1

end

end A146884.P13671287456382556719

namespace A146884

/-- `A061801(n+1)-1` -/
def P13671287456382556719.Spec : Prop :=
  ∀ n, P13671287456382556719.a n = A146884 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13671287456382556719.correct : P13671287456382556719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146884] [A146884.P13671287456382556719.a, A146884.P12799212425996541917.a] [A061801, A061801.P15507146405222681766.a]

end A146884

/-! ## A146884.P10989197657927510008

`1-A165758(n+1)`
-/

namespace A146884.P10989197657927510008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A165758 (n + 1)

end

end A146884.P10989197657927510008

namespace A146884

/-- `1-A165758(n+1)` -/
def P10989197657927510008.Spec : Prop :=
  ∀ n, P10989197657927510008.a n = A146884 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10989197657927510008.correct : P10989197657927510008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146884] [A146884.P10989197657927510008.a, A146884.P12799212425996541917.a] [A165758, A165758.P16311305120767342695.a]

end A146884

/-! ## A146884.P4645377217466251486

`∑[A038478(∑[n+1])]`
-/

namespace A146884.P4645377217466251486
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038478 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146884.P4645377217466251486

namespace A146884

/-- `∑[A038478(∑[n+1])]` -/
def P4645377217466251486.Spec : Prop :=
  ∀ n, P4645377217466251486.a n = A146884 n

end A146884

/-! ## A146884.P16868430704176876096

`A198307(2*n+3)-1`
-/

namespace A146884.P16868430704176876096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198307 (2 * n + 3) - 1

end

end A146884.P16868430704176876096

namespace A146884

/-- `A198307(2*n+3)-1` -/
def P16868430704176876096.Spec : Prop :=
  ∀ n, P16868430704176876096.a n = A146884 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16868430704176876096.correct : P16868430704176876096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146884] [A146884.P16868430704176876096.a, A146884.P12799212425996541917.a] [A198307, A198307.P11741700235700797774.a]

end A146884

/-! ## A146884.P9061351688592100041

`A125687(n+1)+A125682(n+1)`
-/

namespace A146884.P9061351688592100041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125687 (n + 1) + A125682 (n + 1)

end

end A146884.P9061351688592100041

namespace A146884

/-- `A125687(n+1)+A125682(n+1)` -/
def P9061351688592100041.Spec : Prop :=
  ∀ n, P9061351688592100041.a n = A146884 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9061351688592100041.correct : P9061351688592100041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146884] [A146884.P9061351688592100041.a, A146884.P12799212425996541917.a] [A125682, A125682.P13226643786375127572.a, A125687, A125687.P7919054525944205012.a]

end A146884

/-! ## A146884.P17671896949821848964

`A026551(2*n)+A026534(2*(n+1))`
-/

namespace A146884.P17671896949821848964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026551 (2 * n) + A026534 (2 * (n + 1))

end

end A146884.P17671896949821848964

namespace A146884

/-- `A026551(2*n)+A026534(2*(n+1))` -/
def P17671896949821848964.Spec : Prop :=
  ∀ n, P17671896949821848964.a n = A146884 n

end A146884

/-! ## A146884.P5766051311694188593

`A026567(2*n+1)+A026532(2*(n+1))`
-/

namespace A146884.P5766051311694188593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026567 (2 * n + 1) + A026532 (2 * (n + 1))

end

end A146884.P5766051311694188593

namespace A146884

/-- `A026567(2*n+1)+A026532(2*(n+1))` -/
def P5766051311694188593.Spec : Prop :=
  ∀ n, P5766051311694188593.a n = A146884 n

end A146884

/-! ## A146884.P4068160565230629330

`A026567(2*n+1)+A026565(2*n+1)`
-/

namespace A146884.P4068160565230629330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026567 (2 * n + 1) + A026565 (2 * n + 1)

end

end A146884.P4068160565230629330

namespace A146884

/-- `A026567(2*n+1)+A026565(2*n+1)` -/
def P4068160565230629330.Spec : Prop :=
  ∀ n, P4068160565230629330.a n = A146884 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4068160565230629330.correct : P4068160565230629330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146884] [A146884.P4068160565230629330.a, A146884.P12799212425996541917.a] [A026565, A026565.P9861676584698251468.a, A026567, A026567.P12840231256313437065.a]

end A146884

/-! ## A146884.P6953699420503319907

`2*A026567(2*n+1)-A026567(2*n)`
-/

namespace A146884.P6953699420503319907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026567 (2 * n + 1) - A026567 (2 * n)

end

end A146884.P6953699420503319907

namespace A146884

/-- `2*A026567(2*n+1)-A026567(2*n)` -/
def P6953699420503319907.Spec : Prop :=
  ∀ n, P6953699420503319907.a n = A146884 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6953699420503319907.correct : P6953699420503319907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146884] [A146884.P6953699420503319907.a, A146884.P12799212425996541917.a] [A026567, A026567.P12840231256313437065.a]

end A146884

/-!
# A146885: a(n) = 8*Sum_{k=0..n} 7^k.

The programs for A146885, the canonical program `A146885.P13554045488808289029` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146885 has offset 0).

The definition of A146885 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146885.P1764034090541466084

`ogf(8/(1-8x+7x^2))`
-/

namespace A146885.P1764034090541466084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8] [1, -8, 7] n

end

end A146885.P1764034090541466084

namespace A146885

/-- `ogf(8/(1-8x+7x^2))` -/
def P1764034090541466084.Spec : Prop :=
  ∀ n, P1764034090541466084.a n = A146885 n

/-- Found by the tactic `generating_function`. -/
theorem P1764034090541466084.correct : P1764034090541466084.Spec := by
  sequence_tactic Tactics.generating_function [A146885] [A146885.P1764034090541466084.a, A146885.P13554045488808289029.a] [] {numerator := [8], denominator := [1, -8, 7], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A146885

/-! ## A146885.P17303777887346245592

`4/3*(7^(n+1)-1)`
-/

namespace A146885.P17303777887346245592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 3 * ((7 ^ (n + 1) : ℤ) - 1 : ℚ)

end

end A146885.P17303777887346245592

namespace A146885

/-- `4/3*(7^(n+1)-1)` -/
def P17303777887346245592.Spec : Prop :=
  ∀ n, P17303777887346245592.a n = (A146885 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17303777887346245592.correct : P17303777887346245592.Spec := by
  sequence_tactic Tactics.recursion_induction [A146885] [A146885.P17303777887346245592.a, A146885.P13554045488808289029.a] [] {seeds := 2, shifts := [1, 2], recursive := "canonical"}

end A146885

/-! ## A146885.P13554045488808289029

`8*a(n-1)-7*a(n-2)` with `a(0)=8, a(1)=64`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146885

/-- `8*a(n-1)-7*a(n-2)` -/
def P13554045488808289029.Spec : Prop :=
  ∀ n, P13554045488808289029.a n = A146885 n

theorem P13554045488808289029.correct : P13554045488808289029.Spec := by
  intro n
  simp only [A146885]

end A146885

/-! ## A146885.P12107426971369226719

`∑[lcm(8, 7^n)]`
-/

namespace A146885.P12107426971369226719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 8 (7 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146885.P12107426971369226719

namespace A146885

/-- `∑[lcm(8, 7^n)]` -/
def P12107426971369226719.Spec : Prop :=
  ∀ n, (P12107426971369226719.a n : ℤ) = A146885 n

end A146885

/-! ## A146885.P9383437108669605458

`∑[record[7*T(n-1,k)]]` with `a(0)=8`
-/

namespace A146885.P9383437108669605458
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [8] fun n f2 =>
  7 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146885.P9383437108669605458

namespace A146885

/-- `∑[record[7*T(n-1,k)]]` -/
def P9383437108669605458.Spec : Prop :=
  ∀ n, (P9383437108669605458.a n : ℤ) = A146885 n

end A146885

/-! ## A146885.P15168111634633321892

`∑[record[7*T(n-1,k-1)]]` with `a(0)=8, a(1)=2`
-/

namespace A146885.P15168111634633321892
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [8, 2] fun n f2 =>
  7 * SequenceMachineLib.triUpLeft f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146885.P15168111634633321892

namespace A146885

/-- `∑[record[7*T(n-1,k-1)]]` -/
def P15168111634633321892.Spec : Prop :=
  ∀ n, (P15168111634633321892.a n : ℤ) = A146885 n

end A146885

/-! ## A146885.P4219769633621513206

`∑[7*a(n-1)]` with `a(0)=8`
-/

namespace A146885.P4219769633621513206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8] fun n f1 =>
  7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146885.P4219769633621513206

namespace A146885

/-- `∑[7*a(n-1)]` -/
def P4219769633621513206.Spec : Prop :=
  ∀ n, (P4219769633621513206.a n : ℤ) = A146885 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4219769633621513206.correct : P4219769633621513206.Spec := by
  sequence_tactic Tactics.keepers_merged [A146885] [A146885.P4219769633621513206.f1, A146885.P4219769633621513206.a, A146885.P13554045488808289029.a] []

end A146885

/-! ## A146885.P14933716042095058236

`7*a(n-1)+8` with `a(0)=8`
-/

namespace A146885.P14933716042095058236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8] fun n a =>
  7 * a (n - 1) + 8

end

end A146885.P14933716042095058236

namespace A146885

/-- `7*a(n-1)+8` -/
def P14933716042095058236.Spec : Prop :=
  ∀ n, (P14933716042095058236.a n : ℤ) = A146885 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14933716042095058236.correct : P14933716042095058236.Spec := by
  sequence_tactic Tactics.keepers_merged [A146885] [A146885.P14933716042095058236.a, A146885.P13554045488808289029.a] []

end A146885

/-! ## A146885.P12179987683307940980

`lcm(7, a(n-1))+8` with `a(0)=8`
-/

namespace A146885.P12179987683307940980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8] fun n a =>
  Nat.lcm 7 (a (n - 1)) + 8

end

end A146885.P12179987683307940980

namespace A146885

/-- `lcm(7, a(n-1))+8` -/
def P12179987683307940980.Spec : Prop :=
  ∀ n, (P12179987683307940980.a n : ℤ) = A146885 n

end A146885

/-! ## A146885.P4701918131016024397

`8-(a(n-1)-8*a(n-1))` with `a(0)=8`
-/

namespace A146885.P4701918131016024397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  8 - (a (n - 1) - 8 * a (n - 1))

end

end A146885.P4701918131016024397

namespace A146885

/-- `8-(a(n-1)-8*a(n-1))` -/
def P4701918131016024397.Spec : Prop :=
  ∀ n, P4701918131016024397.a n = A146885 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4701918131016024397.correct : P4701918131016024397.Spec := by
  sequence_tactic Tactics.keepers_merged [A146885] [A146885.P4701918131016024397.a, A146885.P13554045488808289029.a] []

end A146885

/-! ## A146885.P14577927102398434273

`∑[A003950(n+1)]`
-/

namespace A146885.P14577927102398434273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146885.P14577927102398434273

namespace A146885

/-- `∑[A003950(n+1)]` -/
def P14577927102398434273.Spec : Prop :=
  ∀ n, P14577927102398434273.a n = A146885 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14577927102398434273.correct : P14577927102398434273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146885] [A146885.P14577927102398434273.f1, A146885.P14577927102398434273.a, A146885.P13554045488808289029.a] [A003950, A003950.P13067891081820521271.a]

end A146885

/-! ## A146885.P17939247843211759905

`1-A165759(n+1)`
-/

namespace A146885.P17939247843211759905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A165759 (n + 1)

end

end A146885.P17939247843211759905

namespace A146885

/-- `1-A165759(n+1)` -/
def P17939247843211759905.Spec : Prop :=
  ∀ n, P17939247843211759905.a n = A146885 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17939247843211759905.correct : P17939247843211759905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146885] [A146885.P17939247843211759905.a, A146885.P13554045488808289029.a] [A165759, A165759.P16346398038910171855.a]

end A146885

/-! ## A146885.P12661417218246353482

`A238275(n+1)-1`
-/

namespace A146885.P12661417218246353482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238275 (n + 1) - 1

end

end A146885.P12661417218246353482

namespace A146885

/-- `A238275(n+1)-1` -/
def P12661417218246353482.Spec : Prop :=
  ∀ n, P12661417218246353482.a n = A146885 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12661417218246353482.correct : P12661417218246353482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146885] [A146885.P12661417218246353482.a, A146885.P13554045488808289029.a] [A238275, A238275.P6328807643074952866.a]

end A146885

/-! ## A146885.P7830367934410822054

`A198308(2*n+3)-1`
-/

namespace A146885.P7830367934410822054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198308 (2 * n + 3) - 1

end

end A146885.P7830367934410822054

namespace A146885

/-- `A198308(2*n+3)-1` -/
def P7830367934410822054.Spec : Prop :=
  ∀ n, P7830367934410822054.a n = A146885 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7830367934410822054.correct : P7830367934410822054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146885] [A146885.P7830367934410822054.a, A146885.P13554045488808289029.a] [A198308, A198308.P3787114976258292296.a]

end A146885

/-! ## A146885.P8649835915124653721

`A034494(n+1)+A083067(n+1)-2`
-/

namespace A146885.P8649835915124653721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034494 (n + 1) + (A083067 (n + 1) - 2)

end

end A146885.P8649835915124653721

namespace A146885

/-- `A034494(n+1)+A083067(n+1)-2` -/
def P8649835915124653721.Spec : Prop :=
  ∀ n, P8649835915124653721.a n = A146885 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8649835915124653721.correct : P8649835915124653721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146885] [A146885.P8649835915124653721.a, A146885.P13554045488808289029.a] [A034494, A034494.P6152540667453221608.a, A083067, A083067.P5740607754180906809.a]

end A146885

/-! ## A146885.P18073423473767520580

`A199417(n+1)-(A023000(n+1)+2)`
-/

namespace A146885.P18073423473767520580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199417 (n + 1) - (A023000 (n + 1) + 2)

end

end A146885.P18073423473767520580

namespace A146885

/-- `A199417(n+1)-(A023000(n+1)+2)` -/
def P18073423473767520580.Spec : Prop :=
  ∀ n, P18073423473767520580.a n = A146885 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18073423473767520580.correct : P18073423473767520580.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146885] [A146885.P18073423473767520580.a, A146885.P13554045488808289029.a] [A023000, A023000.P211291010459174643.a, A199417, A199417.P4796294185682153727.a]

end A146885

/-!
# A146887: a(n) = prime(n)*a(n-1) - a(n-2).

The programs for A146887, the canonical program `A146887.P4615594062428850616` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146887 has offset 0).

The definition of A146887 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n)*a(n-1)-a(n-2)` (program `A146887.P4615594062428850616`, by `A146887.P4615594062428850616.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146887.P4615594062428850616

`A000040(n)*a(n-1)-a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146887

/-- `A000040(n)*a(n-1)-a(n-2)` -/
def P4615594062428850616.Spec : Prop :=
  ∀ n, P4615594062428850616.a n = A146887 n

theorem P4615594062428850616.correct : P4615594062428850616.Spec := by
  intro n
  simp only [A146887]

end A146887

/-! ## A146887.P7857132267255511430

`a(n-1)*record[∑{p}[n, #]]-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A146887.P7857132267255511430
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - a (n - 2)

end

end A146887.P7857132267255511430

namespace A146887

/-- `a(n-1)*record[∑{p}[n, #]]-a(n-2)` -/
def P7857132267255511430.Spec : Prop :=
  ∀ n, P7857132267255511430.a n = A146887 n

end A146887

/-! ## A146887.P10171451103622788620

`∏[A015919(n+1)-1/a(n-1)]` with `a(0)=1`
-/

namespace A146887.P10171451103622788620
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (A015919 (n + 1) : ℚ) - 1 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A146887.P10171451103622788620

namespace A146887

/-- `∏[A015919(n+1)-1/a(n-1)]` -/
def P10171451103622788620.Spec : Prop :=
  ∀ n, P10171451103622788620.a n = (A146887 n : ℚ)

end A146887

/-! ## A146887.P4672490186080700816

`∏[record[A020639(n+1)]-1/a(n-1)]` with `a(0)=1`
-/

namespace A146887.P4672490186080700816
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℚ) - 1 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A146887.P4672490186080700816

namespace A146887

/-- `∏[record[A020639(n+1)]-1/a(n-1)]` -/
def P4672490186080700816.Spec : Prop :=
  ∀ n, P4672490186080700816.a n = (A146887 n : ℚ)

end A146887

/-! ## A146887.P7555389285194433427

`(A006093(n)+1)*a(n-1)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A146887.P7555389285194433427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (A006093 n + 1) * a (n - 1) - a (n - 2)

end

end A146887.P7555389285194433427

namespace A146887

/-- `(A006093(n)+1)*a(n-1)-a(n-2)` -/
def P7555389285194433427.Spec : Prop :=
  ∀ n, P7555389285194433427.a n = A146887 n

/-- Found by the tactic `unfold_references`. -/
theorem P7555389285194433427.correct : P7555389285194433427.Spec := by
  sequence_tactic Tactics.unfold_references [A146887] [A146887.P7555389285194433427.a, A146887.P4615594062428850616.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a] {features := []}

end A146887

/-! ## A146887.P38291331382114296

`A008578(n+1)*a(n-1)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A146887.P38291331382114296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A008578 (n + 1) * a (n - 1) - a (n - 2)

end

end A146887.P38291331382114296

namespace A146887

/-- `A008578(n+1)*a(n-1)-a(n-2)` -/
def P38291331382114296.Spec : Prop :=
  ∀ n, P38291331382114296.a n = A146887 n

end A146887

/-!
# A146892: For definition see comments lines.

The programs for A146892, there is no canonical definition to state claims against.
-/

/-! ## A146892.P12174473457408492432

`A036038(A146891(n))`
-/

namespace A146892.P12174473457408492432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036038 (A146891 n).toNat

end

end A146892.P12174473457408492432

/-! ## A146892.P2355852028565809306

`A002322(A146891(n)+1)`
-/

namespace A146892.P2355852028565809306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (A146891 n + 1).toNat

end

end A146892.P2355852028565809306

/-! ## A146892.P2664220622364042823

`A054706(A146891(n)+1)`
-/

namespace A146892.P2664220622364042823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054706 (A146891 n + 1).toNat

end

end A146892.P2664220622364042823

/-! ## A146892.P15464154135585870407

`A344969(or(1, A146891(n)))`
-/

namespace A146892.P15464154135585870407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344969 (Int.lor 1 (A146891 n)).toNat

end

end A146892.P15464154135585870407

/-! ## A146892.P15575813815837866995

`A122416(A146891(n)+1)-2`
-/

namespace A146892.P15575813815837866995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122416 (A146891 n + 1).toNat - 2

end

end A146892.P15575813815837866995

/-!
# A146894: Weight distribution of [60,30,12] double circulant code.

The programs for A146894, there is no canonical definition to state claims against.
-/

/-! ## A146894.P13177010351840534671

`C(5*n, 3^(a(n-1)+3))` with `a(0)=1`
-/

namespace A146894.P13177010351840534671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (5 * n) (3 ^ (a (n - 1) + 3))

end

end A146894.P13177010351840534671

/-! ## A146894.P1212228168774785391

`C(5*n, A120126(10*n))`
-/

namespace A146894.P1212228168774785391
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (5 * n) (A120126 (10 * n)).toNat

end

end A146894.P1212228168774785391

/-! ## A146894.P3304634431996944593

`C(3*∑{e}[A262776(n), #], row(n))`
-/

namespace A146894.P3304634431996944593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262776 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)) (SequenceMachineLib.triRow n)

end

end A146894.P3304634431996944593

/-!
# A146895: Weight distribution of [76,38,12] double circulant code.

The programs for A146895, there is no canonical definition to state claims against.
-/

/-! ## A146895.P2605262653663903689

`A346421(A212995(n)²)`
-/

namespace A146895.P2605262653663903689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346421 (A212995 n ^ 2).toNat

end

end A146895.P2605262653663903689

/-! ## A146895.P9665085228757528893

`A286385(A146894(n)+2)`
-/

namespace A146895.P9665085228757528893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286385 (A146894 n + 2).toNat

end

end A146895.P9665085228757528893

/-!
# A146896: Weight distribution of [88,44,16] double circulant code.

The programs for A146896, there is no canonical definition to state claims against.
-/

/-! ## A146896.P11201780580202879508

`A029224(A264147(n)^4)`
-/

namespace A146896.P11201780580202879508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029224 (A264147 n ^ 4).toNat

end

end A146896.P11201780580202879508

/-!
# A146898: Lower polynomial approximation of Eulerian numbers: t0(n,m)=If[Mod[2*Binomial[n, m], 2] - Mod[Binomial[n, m], 2] == 0, Binomial[n, m]/2, Binomial[n, m] + 1]; p(x,n)=If[n == 0, 1, (x + 1)^n + Sum[t0(n,m)*x^m*(1 + x^(n - 2*m)), {m, 1, n - 1}]].

The programs for A146898, the canonical program `A146898.P12012425599587359609` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146898 has offset 0).

The definition of A146898 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146898.P8713704144745012581

`2*A146900(n)-A007318(n)`
-/

namespace A146898.P8713704144745012581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146900 n - A007318 n

end

end A146898.P8713704144745012581

namespace A146898

/-- `2*A146900(n)-A007318(n)` -/
def P8713704144745012581.Spec : Prop :=
  ∀ n, P8713704144745012581.a n = A146898 n

end A146898

/-! ## A146898.P5265727097140697075

`2*A146900(n)-(A014473(n)+1)`
-/

namespace A146898.P5265727097140697075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A146900 n - (A014473 n + 1)

end

end A146898.P5265727097140697075

namespace A146898

/-- `2*A146900(n)-(A014473(n)+1)` -/
def P5265727097140697075.Spec : Prop :=
  ∀ n, P5265727097140697075.a n = A146898 n

end A146898

/-! ## A146898.P12012425599587359609

`A132046(n)+A173740(n)%A146880(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A146898

/-- `A132046(n)+A173740(n)%A146880(n)` -/
def P12012425599587359609.Spec : Prop :=
  ∀ n, P12012425599587359609.a n = A146898 n

theorem P12012425599587359609.correct : P12012425599587359609.Spec := by
  intro n
  simp only [A146898]

end A146898

/-! ## A146898.P5555516768780667480

`A005843(A146900(n))-A007318(n)`
-/

namespace A146898.P5555516768780667480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A146900 n).toNat - A007318 n

end

end A146898.P5555516768780667480

namespace A146898

/-- `A005843(A146900(n))-A007318(n)` -/
def P5555516768780667480.Spec : Prop :=
  ∀ n, P5555516768780667480.a n = A146898 n

end A146898

/-! ## A146898.P10657377367530137663

`A004273(A146900(n))-A014473(n)`
-/

namespace A146898.P10657377367530137663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A146900 n).toNat - A014473 n

end

end A146898.P10657377367530137663

namespace A146898

/-- `A004273(A146900(n))-A014473(n)` -/
def P10657377367530137663.Spec : Prop :=
  ∀ n, P10657377367530137663.a n = A146898 n

end A146898

/-! ## A146898.P4266013264660907513

`A152237(n)+and(2, A132046(n))`
-/

namespace A146898.P4266013264660907513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152237 n + Int.land 2 (A132046 n)

end

end A146898.P4266013264660907513

namespace A146898

/-- `A152237(n)+and(2, A132046(n))` -/
def P4266013264660907513.Spec : Prop :=
  ∀ n, P4266013264660907513.a n = A146898 n

end A146898

/-! ## A146898.P12567743422119544715

`A152237(n)+and(2, A132729(n))`
-/

namespace A146898.P12567743422119544715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152237 n + Int.land 2 (A132729 n)

end

end A146898.P12567743422119544715

namespace A146898

/-- `A152237(n)+and(2, A132729(n))` -/
def P12567743422119544715.Spec : Prop :=
  ∀ n, P12567743422119544715.a n = A146898 n

end A146898

/-! ## A146898.P11287033389779993037

`A152237(n)+and(2, A143200(n))`
-/

namespace A146898.P11287033389779993037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152237 n + Int.land 2 (A143200 n)

end

end A146898.P11287033389779993037

namespace A146898

/-- `A152237(n)+and(2, A143200(n))` -/
def P11287033389779993037.Spec : Prop :=
  ∀ n, P11287033389779993037.a n = A146898 n

end A146898

/-! ## A146898.P13970972981619356704

`A152237(n)+and(2, A152236(n))`
-/

namespace A146898.P13970972981619356704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152237 n + Int.land 2 (A152236 n)

end

end A146898.P13970972981619356704

namespace A146898

/-- `A152237(n)+and(2, A152236(n))` -/
def P13970972981619356704.Spec : Prop :=
  ∀ n, P13970972981619356704.a n = A146898 n

end A146898

/-! ## A146898.P7238337319356771681

`A146880(n)+A152237(n)-A173740(n)`
-/

namespace A146898.P7238337319356771681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146880 n + (A152237 n - A173740 n)

end

end A146898.P7238337319356771681

namespace A146898

/-- `A146880(n)+A152237(n)-A173740(n)` -/
def P7238337319356771681.Spec : Prop :=
  ∀ n, P7238337319356771681.a n = A146898 n

end A146898

/-!
# A146899: An additive term polynomial as a stand-alone polynomial: t(n,m) = binomial(n, m)/2 if binomial(n, m) is even, binomial(n, m) + 1 otherwise; p(x,n) = (Sum_{m=1..n-1} t(n, m)*x^m*(1 + x^(n - 2*m)))/(2*x).

The programs for A146899, the canonical program `A146899.P14251708762538433272` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146899 has offset 2).

The definition of A146899 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A146899.P14251708762538433272

`lcm(2, A014430(n)+3)/2-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146899

/-- `lcm(2, A014430(n)+3)/2-1` -/
def P14251708762538433272.Spec : Prop :=
  ∀ n, P14251708762538433272.a n = (A146899 (n + 2) : ℚ)

end A146899

/-! ## A146899.P9084952531848402726

`A097362(A014430(n))`
-/

namespace A146899.P9084952531848402726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097362 (A014430 n).toNat

end

end A146899.P9084952531848402726

namespace A146899

/-- `A097362(A014430(n))` -/
def P9084952531848402726.Spec : Prop :=
  ∀ n, P9084952531848402726.a n = A146899 (n + 2)

end A146899

/-! ## A146899.P17412589553628215494

`A065423(A014430(n)+3)`
-/

namespace A146899.P17412589553628215494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065423 (A014430 n + 3).toNat

end

end A146899.P17412589553628215494

namespace A146899

/-- `A065423(A014430(n)+3)` -/
def P17412589553628215494.Spec : Prop :=
  ∀ n, P17412589553628215494.a n = A146899 (n + 2)

end A146899

/-! ## A146899.P12628446568359651629

`A066104(A014430(n)+1)/2`
-/

namespace A146899.P12628446568359651629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066104 (A014430 n + 1).toNat : ℚ) / 2

end

end A146899.P12628446568359651629

namespace A146899

/-- `A066104(A014430(n)+1)/2` -/
def P12628446568359651629.Spec : Prop :=
  ∀ n, P12628446568359651629.a n = (A146899 (n + 2) : ℚ)

end A146899

/-! ## A146899.P12918938529724639103

`A131508(A028327(n)+1)`
-/

namespace A146899.P12918938529724639103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131508 (A028327 n + 1).toNat

end

end A146899.P12918938529724639103

namespace A146899

/-- `A131508(A028327(n)+1)` -/
def P12918938529724639103.Spec : Prop :=
  ∀ n, P12918938529724639103.a n = A146899 (n + 2)

end A146899

