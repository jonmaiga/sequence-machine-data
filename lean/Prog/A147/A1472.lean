import SequenceMachineLib.Basic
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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C049
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C002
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
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A147200: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-0100-0111-0001 pattern in any orientation.

The programs for A147200, there is no canonical definition to state claims against.
-/

/-! ## A147200.P2695184403948359124

`or(1, A169708(A241704(n+1)))`
-/

namespace A147200.P2695184403948359124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A169708 (A241704 (n + 1)).toNat)

end

end A147200.P2695184403948359124

/-! ## A147200.P9736429420889713426

`∑[and(A119169(n+1), A282741(n))]`
-/

namespace A147200.P9736429420889713426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A119169 (n + 1)) (A282741 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147200.P9736429420889713426

/-! ## A147200.P10439472958410830395

`∑[∑[A033676(A003422(n)+1)]-n]-n`
-/

namespace A147200.P10439472958410830395
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A003422 n + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A147200.P10439472958410830395

/-! ## A147200.P6434807250152635008

`A052899(A004495(n)%A282741(n))`
-/

namespace A147200.P6434807250152635008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052899 (Int.tmod (A004495 n) (A282741 n)).toNat

end

end A147200.P6434807250152635008

/-! ## A147200.P6280971808278139441

`A320643(n+1)+A185305(A156364(n))`
-/

namespace A147200.P6280971808278139441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320643 (n + 1) + A185305 (A156364 n).toNat

end

end A147200.P6280971808278139441

/-!
# A147201: Number of n X n binary arrays with all ones connected only in a 1100-0101-0111 pattern in any orientation.

The programs for A147201, there is no canonical definition to state claims against.
-/

/-! ## A147201.P2342376253174639070

`A147203(2*n+3)`
-/

namespace A147201.P2342376253174639070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147203 (2 * n + 3)

end

end A147201.P2342376253174639070

/-!
# A147202: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-0101-0111 pattern in any orientation.

The programs for A147202, there is no canonical definition to state claims against.
-/

/-! ## A147202.P16979259764992111704

`A146776(n+1)-A152889(A152880(n+1))`
-/

namespace A147202.P16979259764992111704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146776 (n + 1) - A152889 (A152880 (n + 1)).toNat

end

end A147202.P16979259764992111704

/-!
# A147204: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-0101-0111 pattern in any orientation.

The programs for A147204, there is no canonical definition to state claims against.
-/

/-! ## A147204.P14159211759539902809

`A147206(2*n+3)`
-/

namespace A147204.P14159211759539902809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147206 (2 * n + 3)

end

end A147204.P14159211759539902809

/-! ## A147204.P15712943568169694484

`A354928(A146060(n+1))`
-/

namespace A147204.P15712943568169694484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354928 (A146060 (n + 1)).toNat

end

end A147204.P15712943568169694484

/-!
# A147205: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-0101-0111 pattern in any orientation.

The programs for A147205, there is no canonical definition to state claims against.
-/

/-! ## A147205.P3697037625966304005

`A131319(A146284(n+1))`
-/

namespace A147205.P3697037625966304005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131319 (A146284 (n + 1)).toNat

end

end A147205.P3697037625966304005

/-!
# A147206: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-0101-0111 pattern in any orientation.

The programs for A147206, there is no canonical definition to state claims against.
-/

/-! ## A147206.P8562530748143275649

`A147266(n+1)+A147032(n+1)-A089868(A147112(n+1))`
-/

namespace A147206.P8562530748143275649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147266 (n + 1) + A147032 (n + 1) - A089868 (A147112 (n + 1)).toNat

end

end A147206.P8562530748143275649

/-! ## A147206.P9823354547022045908

`A147266(n+1)+A147136(n+1)-A089868(A147175(n+1))`
-/

namespace A147206.P9823354547022045908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147266 (n + 1) + A147136 (n + 1) - A089868 (A147175 (n + 1)).toNat

end

end A147206.P9823354547022045908

/-! ## A147206.P15419639680091408830

`A147266(n+1)+A147136(n+1)-A115985(A147402(n+1))`
-/

namespace A147206.P15419639680091408830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147266 (n + 1) + A147136 (n + 1) - A115985 (A147402 (n + 1)).toNat

end

end A147206.P15419639680091408830

/-! ## A147206.P1542117871655614378

`A147266(n+1)+A147032(n+1)-A189143(A147402(n+1))`
-/

namespace A147206.P1542117871655614378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147266 (n + 1) + A147032 (n + 1) - A189143 (A147402 (n + 1)).toNat

end

end A147206.P1542117871655614378

/-!
# A147208: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-0101-0111 pattern in any orientation.

The programs for A147208, there is no canonical definition to state claims against.
-/

/-! ## A147208.P7858044333744959766

`or(1, A065719(A039919(n+1)))`
-/

namespace A147208.P7858044333744959766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A065719 (A039919 (n + 1)).toNat)

end

end A147208.P7858044333744959766

/-! ## A147208.P3771750845283824783

`or(1, A065719(∑[A128743(n+1)]/(n+1)))`
-/

namespace A147208.P3771750845283824783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128743 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A065719 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ))).toNat)

end

end A147208.P3771750845283824783

/-! ## A147208.P16107577940263823102

`A328612(A000255(n))+A056490(n+1)`
-/

namespace A147208.P16107577940263823102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328612 (A000255 n).toNat + A056490 (n + 1)

end

end A147208.P16107577940263823102

/-! ## A147208.P13886467595115916951

`A175374(A062162(n)-A056898(n+1))`
-/

namespace A147208.P13886467595115916951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175374 (A062162 n - A056898 (n + 1)).toNat

end

end A147208.P13886467595115916951

/-!
# A147209: Number of n X n binary arrays with all ones connected only in a 1100-0111-0011 pattern in any orientation.

The programs for A147209, there is no canonical definition to state claims against.
-/

/-! ## A147209.P4770465057291550606

`A147211(2*n+3)`
-/

namespace A147209.P4770465057291550606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147211 (2 * n + 3)

end

end A147209.P4770465057291550606

/-!
# A147210: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-0111-0011 pattern in any orientation.

The programs for A147210, there is no canonical definition to state claims against.
-/

/-! ## A147210.P11433836773967180812

`or(A000041(A309861(n)), A147240(n+1))`
-/

namespace A147210.P11433836773967180812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000041 (A309861 n).toNat) (A147240 (n + 1))

end

end A147210.P11433836773967180812

/-! ## A147210.P570364501623143147

`A146438(n+1)-A048831(A146450(n+4))`
-/

namespace A147210.P570364501623143147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146438 (n + 1) - A048831 (A146450 (n + 4)).toNat

end

end A147210.P570364501623143147

/-!
# A147211: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1100-0111-0011 pattern in any orientation.

The programs for A147211, there is no canonical definition to state claims against.
-/

/-! ## A147211.P14813343808747726573

`A147241(n+1)-A056654(A147266(n+1))`
-/

namespace A147211.P14813343808747726573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147241 (n + 1) - A056654 (A147266 (n + 1)).toNat

end

end A147211.P14813343808747726573

/-!
# A147212: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-0111-0011 pattern in any orientation.

The programs for A147212, there is no canonical definition to state claims against.
-/

/-! ## A147212.P2450222003853812943

`A147214(2*n+3)`
-/

namespace A147212.P2450222003853812943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147214 (2 * n + 3)

end

end A147212.P2450222003853812943

/-! ## A147212.P9168657593450106649

`A127108(A283660(n+1))`
-/

namespace A147212.P9168657593450106649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127108 (A283660 (n + 1)).toNat

end

end A147212.P9168657593450106649

/-!
# A147214: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1100-0111-0011 pattern in any orientation.

The programs for A147214, there is no canonical definition to state claims against.
-/

/-! ## A147214.P12703933663975996727

`A096894(A146663(n+1))`
-/

namespace A147214.P12703933663975996727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096894 (A146663 (n + 1)).toNat

end

end A147214.P12703933663975996727

/-! ## A147214.P3682005496440600438

`A338466(A146442(n+1))`
-/

namespace A147214.P3682005496440600438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338466 (A146442 (n + 1)).toNat

end

end A147214.P3682005496440600438

/-! ## A147214.P11729431774083293842

`A147128(A167619(n+2))`
-/

namespace A147214.P11729431774083293842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147128 (A167619 (n + 2)).toNat

end

end A147214.P11729431774083293842

/-!
# A147215: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-0111-0011 pattern in any orientation.

The programs for A147215, there is no canonical definition to state claims against.
-/

/-! ## A147215.P8927739706845912091

`A101435(A146592(n+1))`
-/

namespace A147215.P8927739706845912091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101435 (A146592 (n + 1)).toNat

end

end A147215.P8927739706845912091

/-! ## A147215.P7012651191580165904

`A110029(A146696(n+1))`
-/

namespace A147215.P7012651191580165904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110029 (A146696 (n + 1)).toNat

end

end A147215.P7012651191580165904

/-! ## A147215.P6746754250047383922

`A387853(A147221(n+1))`
-/

namespace A147215.P6746754250047383922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387853 (A147221 (n + 1)).toNat

end

end A147215.P6746754250047383922

/-! ## A147215.P11202634202699608734

`A007775(∏{d}[A288112(n), #])`
-/

namespace A147215.P11202634202699608734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288112 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007775 (∏ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A147215.P11202634202699608734

/-! ## A147215.P4432818986196867797

`A099375(A000225(n)*A185163(n))`
-/

namespace A147215.P4432818986196867797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 (A000225 n * A185163 n).toNat

end

end A147215.P4432818986196867797

/-!
# A147216: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-0111-0011 pattern in any orientation.

The programs for A147216, there is no canonical definition to state claims against.
-/

/-! ## A147216.P16236015967216944627

`A351934(n)+A279418(A293493(n))`
-/

namespace A147216.P16236015967216944627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351934 n + A279418 (A293493 n).toNat

end

end A147216.P16236015967216944627

/-! ## A147216.P6475771048993547529

`A007306(A303871(n)-A006498(n))`
-/

namespace A147216.P6475771048993547529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (A303871 n - A006498 n).toNat

end

end A147216.P6475771048993547529

/-! ## A147216.P12519969290352952846

`A171181(A351936(n))+∏{p}[A356328(n)², #]`
-/

namespace A147216.P12519969290352952846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356328 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171181 (A351936 n).toNat + ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ)

end

end A147216.P12519969290352952846

/-!
# A147218: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1100-0111-0101 pattern in any orientation.

The programs for A147218, there is no canonical definition to state claims against.
-/

/-! ## A147218.P17571402459223457501

`A324378(lcm(A324372(n), A324412(n+1)))`
-/

namespace A147218.P17571402459223457501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324378 (Int.lcm (A324372 n) (A324412 (n + 1)))

end

end A147218.P17571402459223457501

/-! ## A147218.P2007600586865205386

`or(A146776(n+1), A226172(A333882(n)))`
-/

namespace A147218.P2007600586865205386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146776 (n + 1)) (A226172 (A333882 n).toNat)

end

end A147218.P2007600586865205386

/-! ## A147218.P5027344226980353650

`or(A147202(n+1), A324240(A309861(n)))`
-/

namespace A147218.P5027344226980353650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147202 (n + 1)) (A324240 (A309861 n).toNat)

end

end A147218.P5027344226980353650

/-!
# A147219: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-0111-0101 pattern in any orientation.

The programs for A147219, there is no canonical definition to state claims against.
-/

/-! ## A147219.P14256327192615189607

`A171561(A068037(n+1))`
-/

namespace A147219.P14256327192615189607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171561 (A068037 (n + 1)).toNat

end

end A147219.P14256327192615189607

/-! ## A147219.P14169810449898934929

`A318274(xor(A098557(n), A136818(n+1)))`
-/

namespace A147219.P14169810449898934929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318274 (Int.xor (A098557 n) (A136818 (n + 1))).toNat

end

end A147219.P14169810449898934929

/-!
# A147221: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-0111-0101 pattern in any orientation.

The programs for A147221, there is no canonical definition to state claims against.
-/

/-! ## A147221.P13585388092532805992

`A130011(A147411(n+1))`
-/

namespace A147221.P13585388092532805992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130011 (A147411 (n + 1)).toNat

end

end A147221.P13585388092532805992

/-! ## A147221.P13262787906988563189

`A380649(A146656(n+1))`
-/

namespace A147221.P13262787906988563189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380649 (A146656 (n + 1)).toNat

end

end A147221.P13262787906988563189

/-! ## A147221.P7984651942695039481

`A318396(A335514(n))%A163429(n+1)`
-/

namespace A147221.P7984651942695039481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A318396 (A335514 n).toNat) (A163429 (n + 1))

end

end A147221.P7984651942695039481

/-! ## A147221.P17528248519734094593

`A273432(A059053(n)*A270831(2*(n+2)))`
-/

namespace A147221.P17528248519734094593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273432 (A059053 n * A270831 (2 * (n + 2))).toNat

end

end A147221.P17528248519734094593

/-! ## A147221.P15452876971998836181

`and(A146696(n+1), A146721(A045782(n+2)))`
-/

namespace A147221.P15452876971998836181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A146696 (n + 1)) (A146721 (A045782 (n + 2)).toNat)

end

end A147221.P15452876971998836181

/-!
# A147222: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-0111-0101 pattern in any orientation.

The programs for A147222, there is no canonical definition to state claims against.
-/

/-! ## A147222.P8006757523700260094

`A278572(lcm(8, A303287(n)))`
-/

namespace A147222.P8006757523700260094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278572 (Int.lcm 8 (A303287 n))

end

end A147222.P8006757523700260094

/-!
# A147223: Number of n X n binary arrays with all ones connected only in a 11011-01110 pattern in any orientation.

The programs for A147223, there is no canonical definition to state claims against.
-/

/-! ## A147223.P1245503562852029162

`A147225(2*(n+2))`
-/

namespace A147223.P1245503562852029162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147225 (2 * (n + 2))

end

end A147223.P1245503562852029162

/-! ## A147223.P17789932373400577961

`A147360(C(comp[or(3, n)], n))`
-/

namespace A147223.P17789932373400577961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147360 (Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) n)

end

end A147223.P17789932373400577961

/-!
# A147226: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 11011-01110 pattern in any orientation.

The programs for A147226, there is no canonical definition to state claims against.
-/

/-! ## A147226.P5710547467252939983

`A147228(2*(n+2))`
-/

namespace A147226.P5710547467252939983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147228 (2 * (n + 2))

end

end A147226.P5710547467252939983

/-! ## A147226.P2569771939567216996

`A147363(n+1)+A060689(A147404(n+1))`
-/

namespace A147226.P2569771939567216996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147363 (n + 1) + A060689 (A147404 (n + 1)).toNat

end

end A147226.P2569771939567216996

/-! ## A147226.P1569614157775326598

`A147363(n+1)+A101606(A147363(n+3))`
-/

namespace A147226.P1569614157775326598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147363 (n + 1) + A101606 (A147363 (n + 3)).toNat

end

end A147226.P1569614157775326598

/-! ## A147226.P14082503489326084257

`A147363(record[A252648(n)])`
-/

namespace A147226.P14082503489326084257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252648 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147363 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A147226.P14082503489326084257

/-! ## A147226.P6339127717771845093

`A177849(A151391(n+1))`
-/

namespace A147226.P6339127717771845093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177849 (A151391 (n + 1)).toNat

end

end A147226.P6339127717771845093

/-!
# A147227: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 11011-01110 pattern in any orientation.

The programs for A147227, there is no canonical definition to state claims against.
-/

/-! ## A147227.P1158016165866468626

`A147364(A043318(n+1))`
-/

namespace A147227.P1158016165866468626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147364 (A043318 (n + 1)).toNat

end

end A147227.P1158016165866468626

/-!
# A147229: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 11011-01110 pattern in any orientation.

The programs for A147229, there is no canonical definition to state claims against.
-/

/-! ## A147229.P1387445295831057571

`A049456(A007756(n+1)+A001222(3*n+5))`
-/

namespace A147229.P1387445295831057571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (A007756 (n + 1) + A001222 (3 * n + 5)).toNat

end

end A147229.P1387445295831057571

/-!
# A147231: Number of n X n binary arrays with all ones connected only in a 1101-0111-0001 pattern in any orientation.

The programs for A147231, there is no canonical definition to state claims against.
-/

/-! ## A147231.P15861696687526551220

`A147233(2*n+3)`
-/

namespace A147231.P15861696687526551220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147233 (2 * n + 3)

end

end A147231.P15861696687526551220

/-!
# A147232: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1101-0111-0001 pattern in any orientation.

The programs for A147232, there is no canonical definition to state claims against.
-/

/-! ## A147232.P2448066860364446060

`or(A025444(A146808(n+1)), A146808(n+1))`
-/

namespace A147232.P2448066860364446060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025444 (A146808 (n + 1)).toNat) (A146808 (n + 1))

end

end A147232.P2448066860364446060

/-! ## A147232.P10085165645439299394

`or(A146808(n+1), A146839(A146780(n+5)))`
-/

namespace A147232.P10085165645439299394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146808 (n + 1)) (A146839 (A146780 (n + 5)).toNat)

end

end A147232.P10085165645439299394

/-! ## A147232.P15638290427097477579

`A267458(C(∑[n], A034162(n)))`
-/

namespace A147232.P15638290427097477579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267458 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) (A034162 n).toNat)

end

end A147232.P15638290427097477579

/-! ## A147232.P4388159051445802210

`or(A033630(n), A106621(A006228(n)))`
-/

namespace A147232.P4388159051445802210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A033630 n) (A106621 (A006228 n).toNat)

end

end A147232.P4388159051445802210

/-! ## A147232.P4107793277585126780

`or(A070176(n), A106621(A006228(n)))`
-/

namespace A147232.P4107793277585126780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A070176 n) (A106621 (A006228 n).toNat)

end

end A147232.P4107793277585126780

/-!
# A147233: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1101-0111-0001 pattern in any orientation.

The programs for A147233, there is no canonical definition to state claims against.
-/

/-! ## A147233.P4644200052639370951

`A130919(A146809(n+1))`
-/

namespace A147233.P4644200052639370951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130919 (A146809 (n + 1)).toNat

end

end A147233.P4644200052639370951

/-!
# A147234: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1101-0111-0001 pattern in any orientation.

The programs for A147234, there is no canonical definition to state claims against.
-/

/-! ## A147234.P11948438125168981970

`A147236(2*n+3)`
-/

namespace A147234.P11948438125168981970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147236 (2 * n + 3)

end

end A147234.P11948438125168981970

/-!
# A147236: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1101-0111-0001 pattern in any orientation.

The programs for A147236, there is no canonical definition to state claims against.
-/

/-! ## A147236.P16204861240439229979

`A072088(A146450(n+1))`
-/

namespace A147236.P16204861240439229979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A146450 (n + 1)).toNat

end

end A147236.P16204861240439229979

/-! ## A147236.P7286108783173473322

`A120067(A146599(n+1))`
-/

namespace A147236.P7286108783173473322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120067 (A146599 (n + 1)).toNat

end

end A147236.P7286108783173473322

/-! ## A147236.P7712904113416976318

`A177497(A147214(n+1))`
-/

namespace A147236.P7712904113416976318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177497 (A147214 (n + 1)).toNat

end

end A147236.P7712904113416976318

/-! ## A147236.P8830301561897861424

`A230490(A146820(n+1))`
-/

namespace A147236.P8830301561897861424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230490 (A146820 (n + 1)).toNat

end

end A147236.P8830301561897861424

/-!
# A147237: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1101-0111-0001 pattern in any orientation.

The programs for A147237, there is no canonical definition to state claims against.
-/

/-! ## A147237.P2285964671438653100

`A167902(or(1, A229885(n)))`
-/

namespace A147237.P2285964671438653100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167902 (Int.lor 1 (A229885 n)).toNat

end

end A147237.P2285964671438653100

/-! ## A147237.P11919945791243021298

`or(1, A167902(A146813(n+1)))`
-/

namespace A147237.P11919945791243021298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A167902 (A146813 (n + 1)).toNat)

end

end A147237.P11919945791243021298

/-! ## A147237.P9208945097980340624

`or(A000688(A146808(n+1)), A146813(n+1))`
-/

namespace A147237.P9208945097980340624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000688 (A146808 (n + 1)).toNat) (A146813 (n + 1))

end

end A147237.P9208945097980340624

/-! ## A147237.P11358456350853606984

`A390101(A119363(n))`
-/

namespace A147237.P11358456350853606984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390101 (A119363 n).toNat

end

end A147237.P11358456350853606984

/-! ## A147237.P4203910337108162129

`A348483(A373912(n))`
-/

namespace A147237.P4203910337108162129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348483 (A373912 n).toNat

end

end A147237.P4203910337108162129

/-!
# A147238: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1101-0111-0001 pattern in any orientation.

The programs for A147238, there is no canonical definition to state claims against.
-/

/-! ## A147238.P15808989346356054921

`A204217(A330257(n)+n!)`
-/

namespace A147238.P15808989346356054921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204217 (A330257 n + (Nat.factorial n : ℤ)).toNat

end

end A147238.P15808989346356054921

/-!
# A147239: Number of n X n binary arrays with all ones connected only in a 1101-0111-0010 pattern in any orientation.

The programs for A147239, there is no canonical definition to state claims against.
-/

/-! ## A147239.P3616220956364654448

`A147241(2*n+3)`
-/

namespace A147239.P3616220956364654448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147241 (2 * n + 3)

end

end A147239.P3616220956364654448

/-!
# A147240: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1101-0111-0010 pattern in any orientation.

The programs for A147240, there is no canonical definition to state claims against.
-/

/-! ## A147240.P8015147901409268566

`A147210(n+1)-A243822(A147190(3*n+1))`
-/

namespace A147240.P8015147901409268566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147210 (n + 1) - A243822 (A147190 (3 * n + 1)).toNat

end

end A147240.P8015147901409268566

/-!
# A147241: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1101-0111-0010 pattern in any orientation.

The programs for A147241, there is no canonical definition to state claims against.
-/

/-! ## A147241.P6822011782253995023

`A060681(A146580(n+1)+A146572(n+1))`
-/

namespace A147241.P6822011782253995023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (A146580 (n + 1) + A146572 (n + 1)).toNat

end

end A147241.P6822011782253995023

/-! ## A147241.P15413681113398909622

`or(A074964(A146466(n+1)), A147211(n+1))`
-/

namespace A147241.P15413681113398909622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A074964 (A146466 (n + 1)).toNat) (A147211 (n + 1))

end

end A147241.P15413681113398909622

/-! ## A147241.P4141863094525762110

`or(A147185(A147206(n+1)), A147211(n+1))`
-/

namespace A147241.P4141863094525762110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147185 (A147206 (n + 1)).toNat) (A147211 (n + 1))

end

end A147241.P4141863094525762110

/-! ## A147241.P7899022170617521507

`or(A147200(A147214(n+1)), A147211(n+1))`
-/

namespace A147241.P7899022170617521507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147200 (A147214 (n + 1)).toNat) (A147211 (n + 1))

end

end A147241.P7899022170617521507

/-!
# A147242: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1101-0111-0010 pattern in any orientation.

The programs for A147242, there is no canonical definition to state claims against.
-/

/-! ## A147242.P7539544589397812532

`A147244(2*n+3)`
-/

namespace A147242.P7539544589397812532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147244 (2 * n + 3)

end

end A147242.P7539544589397812532

/-!
# A147243: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1101-0111-0010 pattern in any orientation.

The programs for A147243, there is no canonical definition to state claims against.
-/

/-! ## A147243.P3867741292614702049

`or(A146736(A146788(n+2)), A146787(n+1))`
-/

namespace A147243.P3867741292614702049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146736 (A146788 (n + 2)).toNat) (A146787 (n + 1))

end

end A147243.P3867741292614702049

/-! ## A147243.P8439316423202025488

`or(A103489(A219207(n)), A146787(n+1))`
-/

namespace A147243.P8439316423202025488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A103489 (A219207 n).toNat) (A146787 (n + 1))

end

end A147243.P8439316423202025488

/-! ## A147243.P5779673764608959231

`A348341(A147156(n+1))+A146787(n+1)`
-/

namespace A147243.P5779673764608959231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348341 (A147156 (n + 1)).toNat + A146787 (n + 1)

end

end A147243.P5779673764608959231

/-!
# A147244: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1101-0111-0010 pattern in any orientation.

The programs for A147244, there is no canonical definition to state claims against.
-/

/-! ## A147244.P14673199844074765614

`A275582(A146788(n+1))`
-/

namespace A147244.P14673199844074765614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275582 (A146788 (n + 1)).toNat

end

end A147244.P14673199844074765614

/-! ## A147244.P10977929155809864682

`A324701(A036420(floor(n/2))+1)`
-/

namespace A147244.P10977929155809864682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324701 (A036420 ⌊(n : ℚ) / 2⌋.toNat + 1).toNat

end

end A147244.P10977929155809864682

/-!
# A147245: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1101-0111-0010 pattern in any orientation.

The programs for A147245, there is no canonical definition to state claims against.
-/

/-! ## A147245.P5704897690617140614

`A146036(n+1)-A286106(A147232(n+1))`
-/

namespace A147245.P5704897690617140614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146036 (n + 1) - A286106 (A147232 (n + 1)).toNat

end

end A147245.P5704897690617140614

/-! ## A147245.P5537770503451682957

`and(A015919(A146018(n+1)), A146036(n+1))`
-/

namespace A147245.P5537770503451682957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A015919 (A146018 (n + 1)).toNat) (A146036 (n + 1))

end

end A147245.P5537770503451682957

/-! ## A147245.P15138607861755322516

`A158366(A146576(n+1))`
-/

namespace A147245.P15138607861755322516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158366 (A146576 (n + 1)).toNat

end

end A147245.P15138607861755322516

/-! ## A147245.P17310146680022825614

`A379850(A062812(n+1))`
-/

namespace A147245.P17310146680022825614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379850 (A062812 (n + 1)).toNat

end

end A147245.P17310146680022825614

/-! ## A147245.P12684048289886339252

`A399965(A146789(n+1))`
-/

namespace A147245.P12684048289886339252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399965 (A146789 (n + 1)).toNat

end

end A147245.P12684048289886339252

/-!
# A147247: Number of n X n binary arrays with all ones connected only in a 11100-00100-00111 pattern in any orientation.

The programs for A147247, there is no canonical definition to state claims against.
-/

/-! ## A147247.P11420810185193231151

`A147249(2*(n+2))`
-/

namespace A147247.P11420810185193231151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147249 (2 * (n + 2))

end

end A147247.P11420810185193231151

/-!
# A147249: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 11100-00100-00111 pattern in any orientation.

The programs for A147249, there is no canonical definition to state claims against.
-/

/-! ## A147249.P6650296419923957314

`A033676(A146226(n+1))`
-/

namespace A147249.P6650296419923957314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A146226 (n + 1)).toNat

end

end A147249.P6650296419923957314

/-! ## A147249.P6551730447134739460

`A089230(A147378(n+1))`
-/

namespace A147249.P6551730447134739460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089230 (A147378 (n + 1)).toNat

end

end A147249.P6551730447134739460

/-! ## A147249.P17650985796827588891

`A094607(A147013(n+1))`
-/

namespace A147249.P17650985796827588891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094607 (A147013 (n + 1)).toNat

end

end A147249.P17650985796827588891

/-! ## A147249.P12765834508246900562

`A105356(A146141(n+1))`
-/

namespace A147249.P12765834508246900562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105356 (A146141 (n + 1)).toNat

end

end A147249.P12765834508246900562

/-! ## A147249.P1884557310624052959

`A105033(A147045(n+1))`
-/

namespace A147249.P1884557310624052959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105033 (A147045 (n + 1)).toNat

end

end A147249.P1884557310624052959

/-!
# A147250: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 11100-00100-00111 pattern in any orientation.

The programs for A147250, there is no canonical definition to state claims against.
-/

/-! ## A147250.P16419046305216998596

`A147252(2*n+3)`
-/

namespace A147250.P16419046305216998596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147252 (2 * n + 3)

end

end A147250.P16419046305216998596

/-! ## A147250.P11904135909029388840

`A175949(A351707(n))`
-/

namespace A147250.P11904135909029388840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175949 (A351707 n).toNat

end

end A147250.P11904135909029388840

/-!
# A147251: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 11100-00100-00111 pattern in any orientation.

The programs for A147251, there is no canonical definition to state claims against.
-/

/-! ## A147251.P15495683576434042612

`A012265(A147351(n+1))`
-/

namespace A147251.P15495683576434042612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 (A147351 (n + 1)).toNat

end

end A147251.P15495683576434042612

/-! ## A147251.P4961123722253109306

`A101435(A147509(n+1))`
-/

namespace A147251.P4961123722253109306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101435 (A147509 (n + 1)).toNat

end

end A147251.P4961123722253109306

/-!
# A147252: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 11100-00100-00111 pattern in any orientation.

The programs for A147252, there is no canonical definition to state claims against.
-/

/-! ## A147252.P5361095941024098449

`A147250(A225551(n+3)%(n+2))`
-/

namespace A147252.P5361095941024098449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147250 (Int.tmod (A225551 (n + 3)) (n + 2 : ℤ)).toNat

end

end A147252.P5361095941024098449

/-! ## A147252.P13588147959291784230

`A102800(A147402(n+1))`
-/

namespace A147252.P13588147959291784230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102800 (A147402 (n + 1)).toNat

end

end A147252.P13588147959291784230

/-! ## A147252.P8169853144592200841

`A118766(A147449(n+1))`
-/

namespace A147252.P8169853144592200841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118766 (A147449 (n + 1)).toNat

end

end A147252.P8169853144592200841

/-! ## A147252.P1205735146155180078

`A132197(A147128(n+1))`
-/

namespace A147252.P1205735146155180078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132197 (A147128 (n + 1)).toNat

end

end A147252.P1205735146155180078

/-! ## A147252.P12347347373093966570

`A143113(A147280(n+1))`
-/

namespace A147252.P12347347373093966570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143113 (A147280 (n + 1)).toNat

end

end A147252.P12347347373093966570

/-!
# A147253: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 11100-00100-00111 pattern in any orientation.

The programs for A147253, there is no canonical definition to state claims against.
-/

/-! ## A147253.P10490543960534393673

`A226672(A110367(n+2))`
-/

namespace A147253.P10490543960534393673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226672 (A110367 (n + 2)).toNat

end

end A147253.P10490543960534393673

/-! ## A147253.P17833737159245892972

`A305925(C(xor(2, n), A326465(n+1)))`
-/

namespace A147253.P17833737159245892972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305925 (Nat.choose (Nat.xor 2 n) (A326465 (n + 1)).toNat)

end

end A147253.P17833737159245892972

/-! ## A147253.P9765170626613095155

`A006530(A001630(n)^A326450(n))`
-/

namespace A147253.P9765170626613095155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.roundAway ((A001630 n : ℚ) ^ (A326450 n : ℤ))).toNat

end

end A147253.P9765170626613095155

/-! ## A147253.P13996106955621535418

`C(A208246(A002537(n)), A208246(n+1))`
-/

namespace A147253.P13996106955621535418
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A208246 (A002537 n).toNat).toNat (A208246 (n + 1)).toNat

end

end A147253.P13996106955621535418

/-!
# A147254: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 11100-00100-00111 pattern in any orientation.

The programs for A147254, there is no canonical definition to state claims against.
-/

/-! ## A147254.P12166078134201128552

`A146056(lcm(A146067(n+1), A146071(n+2)))`
-/

namespace A147254.P12166078134201128552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146056 (Int.lcm (A146067 (n + 1)) (A146071 (n + 2)))

end

end A147254.P12166078134201128552

/-!
# A147255: Number of n X n binary arrays with all ones connected only in a 0001-1101-0111 pattern in any orientation.

The programs for A147255, there is no canonical definition to state claims against.
-/

/-! ## A147255.P505693416543978927

`A339557(A283174(n))`
-/

namespace A147255.P505693416543978927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339557 (A283174 n).toNat

end

end A147255.P505693416543978927

/-! ## A147255.P14274321968539595741

`A126168(A200674(n)+2)`
-/

namespace A147255.P14274321968539595741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126168 (A200674 n + 2).toNat

end

end A147255.P14274321968539595741

/-!
# A147257: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 0001-1101-0111 pattern in any orientation.

The programs for A147257, there is no canonical definition to state claims against.
-/

/-! ## A147257.P2110629186996937334

`or(1, A065714(A000136(n+1)))`
-/

namespace A147257.P2110629186996937334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A065714 (A000136 (n + 1)).toNat)

end

end A147257.P2110629186996937334

/-! ## A147257.P17355145125413791381

`or(A069859(A094970(n)), A146850(n+1))`
-/

namespace A147257.P17355145125413791381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A069859 (A094970 n).toNat) (A146850 (n + 1))

end

end A147257.P17355145125413791381

/-! ## A147257.P10525627269278653132

`A146850(n+1)+A056170(A146854(n+2))`
-/

namespace A147257.P10525627269278653132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146850 (n + 1) + A056170 (A146854 (n + 2)).toNat

end

end A147257.P10525627269278653132

/-! ## A147257.P13273958884062923775

`A146645(n+1)-A278478(A146619(n+1))`
-/

namespace A147257.P13273958884062923775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146645 (n + 1) - A278478 (A146619 (n + 1)).toNat

end

end A147257.P13273958884062923775

/-! ## A147257.P16654161234651380771

`A333755(A146829(n+2))+A146850(n+1)`
-/

namespace A147257.P16654161234651380771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333755 (A146829 (n + 2)).toNat + A146850 (n + 1)

end

end A147257.P16654161234651380771

/-!
# A147258: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 0001-1101-0111 pattern in any orientation.

The programs for A147258, there is no canonical definition to state claims against.
-/

/-! ## A147258.P15784099892725410350

`A294748(A146417(n+1))`
-/

namespace A147258.P15784099892725410350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294748 (A146417 (n + 1)).toNat

end

end A147258.P15784099892725410350

/-!
# A147259: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 0001-1101-0111 pattern in any orientation.

The programs for A147259, there is no canonical definition to state claims against.
-/

/-! ## A147259.P10191382956203112774

`A342194(A146845(n+1))`
-/

namespace A147259.P10191382956203112774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342194 (A146845 (n + 1)).toNat

end

end A147259.P10191382956203112774

/-! ## A147259.P7024684693735943413

`A122212(A146598(n+2))`
-/

namespace A147259.P7024684693735943413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122212 (A146598 (n + 2)).toNat

end

end A147259.P7024684693735943413

/-! ## A147259.P15027934646465389379

`A088177(∏[∏[A170824(n+1)]])`
-/

namespace A147259.P15027934646465389379
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170824 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088177 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A147259.P15027934646465389379

/-! ## A147259.P15959326280672303798

`or(A146845(n+1), A268115(A144484(n)))`
-/

namespace A147259.P15959326280672303798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A146845 (n + 1)) (A268115 (A144484 n).toNat)

end

end A147259.P15959326280672303798

/-! ## A147259.P3401271643329452778

`A146648(n+1)-A287086(A146633(n+1))`
-/

namespace A147259.P3401271643329452778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146648 (n + 1) - A287086 (A146633 (n + 1)).toNat

end

end A147259.P3401271643329452778

/-!
# A147260: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 0001-1101-0111 pattern in any orientation.

The programs for A147260, there is no canonical definition to state claims against.
-/

/-! ## A147260.P9379173876432559543

`or(1, A126205(A027041(n)))`
-/

namespace A147260.P9379173876432559543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126205 (A027041 n).toNat)

end

end A147260.P9379173876432559543

/-! ## A147260.P2178328663325362168

`or(1, A176744(A005043(n)))`
-/

namespace A147260.P2178328663325362168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A176744 (A005043 n).toNat)

end

end A147260.P2178328663325362168

/-! ## A147260.P18361028452405152128

`A162226(A007472(n)+n)`
-/

namespace A147260.P18361028452405152128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162226 (A007472 n + (n : ℤ)).toNat

end

end A147260.P18361028452405152128

/-!
# A147261: Number of n X n binary arrays with all ones connected only in a 0100-1100-0111-0001 pattern in any orientation.

The programs for A147261, there is no canonical definition to state claims against.
-/

/-! ## A147261.P11230491927167819430

`A147263(2*n+3)`
-/

namespace A147261.P11230491927167819430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147263 (2 * n + 3)

end

end A147261.P11230491927167819430

/-!
# A147262: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 0100-1100-0111-0001 pattern in any orientation.

The programs for A147262, there is no canonical definition to state claims against.
-/

/-! ## A147262.P4990505409752183655

`A270362(A122931(n+1)^A079684(n))`
-/

namespace A147262.P4990505409752183655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270362 (SequenceMachineLib.roundAway ((A122931 (n + 1) : ℚ) ^ (A079684 n : ℤ))).toNat

end

end A147262.P4990505409752183655

/-! ## A147262.P123338867456595496

`A174905(A029494(n+1)^A326443(n))`
-/

namespace A147262.P123338867456595496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174905 (SequenceMachineLib.roundAway ((A029494 (n + 1) : ℚ) ^ (A326443 n : ℤ))).toNat

end

end A147262.P123338867456595496

/-! ## A147262.P14974631852943396518

`A087686(A192232(n+1)^A326443(n))`
-/

namespace A147262.P14974631852943396518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087686 (SequenceMachineLib.roundAway ((A192232 (n + 1) : ℚ) ^ (A326443 n : ℤ))).toNat

end

end A147262.P14974631852943396518

/-!
# A147263: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 0100-1100-0111-0001 pattern in any orientation.

The programs for A147263, there is no canonical definition to state claims against.
-/

/-! ## A147263.P2953716535842861282

`A005843(A147109(n+1))-A147125(n+1)`
-/

namespace A147263.P2953716535842861282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A147109 (n + 1)).toNat - A147125 (n + 1)

end

end A147263.P2953716535842861282

/-! ## A147263.P17929277782678743969

`A005843(A147117(n+1))-A147125(n+1)`
-/

namespace A147263.P17929277782678743969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A147117 (n + 1)).toNat - A147125 (n + 1)

end

end A147263.P17929277782678743969

/-!
# A147264: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 0100-1100-0111-0001 pattern in any orientation.

The programs for A147264, there is no canonical definition to state claims against.
-/

/-! ## A147264.P4964935005865187815

`A147266(2*(n+2))`
-/

namespace A147264.P4964935005865187815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147266 (2 * (n + 2))

end

end A147264.P4964935005865187815

/-!
# A147266: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 0100-1100-0111-0001 pattern in any orientation.

The programs for A147266, there is no canonical definition to state claims against.
-/

/-! ## A147266.P10400016823112512622

`A072154(A175427(A147252(n+1)))`
-/

namespace A147266.P10400016823112512622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072154 (A175427 (A147252 (n + 1)).toNat).toNat

end

end A147266.P10400016823112512622

/-! ## A147266.P14059817790319668924

`A175427(A147433(n+1))+A147252(n+1)`
-/

namespace A147266.P14059817790319668924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175427 (A147433 (n + 1)).toNat + A147252 (n + 1)

end

end A147266.P14059817790319668924

/-! ## A147266.P17413901850938197212

`A147502(n+1)+A123093(A147402(n+1))-1`
-/

namespace A147266.P17413901850938197212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147502 (n + 1) + A123093 (A147402 (n + 1)).toNat - 1

end

end A147266.P17413901850938197212

/-! ## A147266.P12544218384001412673

`A316530(A147252(n+1))+A147502(n+1)-1`
-/

namespace A147266.P12544218384001412673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316530 (A147252 (n + 1)).toNat + A147502 (n + 1) - 1

end

end A147266.P12544218384001412673

/-!
# A147267: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 0100-1100-0111-0001 pattern in any orientation.

The programs for A147267, there is no canonical definition to state claims against.
-/

/-! ## A147267.P13423610293237800005

`A354742(A146927(n+1))`
-/

namespace A147267.P13423610293237800005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354742 (A146927 (n + 1)).toNat

end

end A147267.P13423610293237800005

/-! ## A147267.P10342271100604892030

`A237270(n^A309897(n))`
-/

namespace A147267.P10342271100604892030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237270 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A309897 n : ℤ))).toNat

end

end A147267.P10342271100604892030

/-! ## A147267.P5754329585113858048

`A160121(∏{d}[A239116(n), #])`
-/

namespace A147267.P5754329585113858048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160121 (∏ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A147267.P5754329585113858048

/-! ## A147267.P4810298124307646169

`A220657(Δ[A007496(n+1)])`
-/

namespace A147267.P4810298124307646169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007496 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220657 (f1 (n + 1) - f1 n).toNat

end

end A147267.P4810298124307646169

/-! ## A147267.P12586615332675022233

`filter[A147127(n+2), A284957(#)]`
-/

namespace A147267.P12586615332675022233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147127 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A284957 (f1 j).toNat = 1) n)

end

end A147267.P12586615332675022233

/-!
# A147268: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 0100-1100-0111-0001 pattern in any orientation.

The programs for A147268, there is no canonical definition to state claims against.
-/

/-! ## A147268.P10571323362854407031

`A337935(a(n-1)+n+1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A147268.P10571323362854407031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  A337935 (a (n - 1) + (n : ℤ) + 1).toNat

end

end A147268.P10571323362854407031

/-! ## A147268.P9012771717686180331

`A399106(A323299(n))`
-/

namespace A147268.P9012771717686180331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399106 (A323299 n).toNat

end

end A147268.P9012771717686180331

/-! ## A147268.P16314616145170557966

`A333265(A048078(n+2))`
-/

namespace A147268.P16314616145170557966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333265 (A048078 (n + 2)).toNat

end

end A147268.P16314616145170557966

/-!
# A147271: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1000-1000-1111-0001 pattern in any orientation.

The programs for A147271, there is no canonical definition to state claims against.
-/

/-! ## A147271.P15463936973278207084

`A156724(C(n, 4)+1)`
-/

namespace A147271.P15463936973278207084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156724 (Nat.choose n 4 + 1)

end

end A147271.P15463936973278207084

/-! ## A147271.P15688971631298038980

`A321902(A175954(n))`
-/

namespace A147271.P15688971631298038980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321902 (A175954 n).toNat

end

end A147271.P15688971631298038980

/-! ## A147271.P715854828289528671

`A175107(A350249(n))`
-/

namespace A147271.P715854828289528671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175107 (A350249 n).toNat

end

end A147271.P715854828289528671

/-! ## A147271.P6962764931142094065

`A320274(A174300(n+1))`
-/

namespace A147271.P6962764931142094065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320274 (A174300 (n + 1)).toNat

end

end A147271.P6962764931142094065

/-! ## A147271.P2042917879240221682

`A046074(A146194(n+2))`
-/

namespace A147271.P2042917879240221682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046074 (A146194 (n + 2)).toNat

end

end A147271.P2042917879240221682

/-!
# A147272: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1000-1000-1111-0001 pattern in any orientation.

The programs for A147272, there is no canonical definition to state claims against.
-/

/-! ## A147272.P4427084609829211479

`A147127(n+1)-A001221(A147140(n+1))`
-/

namespace A147272.P4427084609829211479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147127 (n + 1) - A001221 (A147140 (n + 1)).toNat

end

end A147272.P4427084609829211479

/-! ## A147272.P15035803125415891816

`A046074(A238352(3*n+2)+A068044(n))`
-/

namespace A147272.P15035803125415891816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046074 (A238352 (3 * n + 2) + A068044 n).toNat

end

end A147272.P15035803125415891816

/-! ## A147272.P6164714729007666396

`A240535(A070939(3*n+4)*A271955(2*(n+1)))`
-/

namespace A147272.P6164714729007666396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240535 (A070939 (3 * n + 4) * A271955 (2 * (n + 1))).toNat

end

end A147272.P6164714729007666396

/-!
# A147273: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1000-1111-0001 pattern in any orientation.

The programs for A147273, there is no canonical definition to state claims against.
-/

/-! ## A147273.P243974523754628134

`A125161(A100136(n))`
-/

namespace A147273.P243974523754628134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125161 (A100136 n).toNat

end

end A147273.P243974523754628134

/-! ## A147273.P10019921979040252716

`A321902(A116467(n))`
-/

namespace A147273.P10019921979040252716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321902 (A116467 n).toNat

end

end A147273.P10019921979040252716

/-! ## A147273.P16112771006304594369

`A358612(A323352(n))`
-/

namespace A147273.P16112771006304594369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358612 (A323352 n).toNat

end

end A147273.P16112771006304594369

/-! ## A147273.P12105029392635453876

`A092629(A146902(n+1))`
-/

namespace A147273.P12105029392635453876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092629 (A146902 (n + 1)).toNat

end

end A147273.P12105029392635453876

/-! ## A147273.P6177766455398390696

`A096106(A147339(n+1))`
-/

namespace A147273.P6177766455398390696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096106 (A147339 (n + 1)).toNat

end

end A147273.P6177766455398390696

/-!
# A147275: Number of n X n binary arrays with all ones connected only in a 1000-1100-0111-0001 pattern in any orientation.

The programs for A147275, there is no canonical definition to state claims against.
-/

/-! ## A147275.P8731631132862048558

`A147277(2*n+3)`
-/

namespace A147275.P8731631132862048558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147277 (2 * n + 3)

end

end A147275.P8731631132862048558

/-! ## A147275.P11629700287419951557

`A162226(A150170(n))`
-/

namespace A147275.P11629700287419951557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162226 (A150170 n).toNat

end

end A147275.P11629700287419951557

/-!
# A147276: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 1000-1100-0111-0001 pattern in any orientation.

The programs for A147276, there is no canonical definition to state claims against.
-/

/-! ## A147276.P1040744721926691506

`A318737(n^A366753(n))`
-/

namespace A147276.P1040744721926691506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318737 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A366753 n : ℤ))).toNat

end

end A147276.P1040744721926691506

/-! ## A147276.P14940128721343594198

`A079523(A135056(n^A326445(n)))`
-/

namespace A147276.P14940128721343594198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079523 (A135056 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A326445 n : ℤ))).toNat).toNat

end

end A147276.P14940128721343594198

/-! ## A147276.P14603659362871876455

`A326518(A001592(n))^A335885(n+1)`
-/

namespace A147276.P14603659362871876455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326518 (A001592 n).toNat : ℚ) ^ (A335885 (n + 1) : ℤ)

end

end A147276.P14603659362871876455

/-!
# A147277: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 1000-1100-0111-0001 pattern in any orientation.

The programs for A147277, there is no canonical definition to state claims against.
-/

/-! ## A147277.P865571252617680984

`A147275(floor(sqrt(A033638(n))))`
-/

namespace A147277.P865571252617680984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147275 (Int.sqrt (A033638 n)).toNat

end

end A147277.P865571252617680984

/-!
# A147278: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1000-1100-0111-0001 pattern in any orientation.

The programs for A147278, there is no canonical definition to state claims against.
-/

/-! ## A147278.P654917367169270589

`A147280(2*n+3)`
-/

namespace A147278.P654917367169270589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147280 (2 * n + 3)

end

end A147278.P654917367169270589

/-! ## A147278.P14271109272778119060

`A241987(A178457(n))`
-/

namespace A147278.P14271109272778119060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241987 (A178457 n).toNat

end

end A147278.P14271109272778119060

/-! ## A147278.P7815832607238769977

`A342194(A282831(n+1))`
-/

namespace A147278.P7815832607238769977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342194 (A282831 (n + 1)).toNat

end

end A147278.P7815832607238769977

/-!
# A147279: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1000-1100-0111-0001 pattern in any orientation.

The programs for A147279, there is no canonical definition to state claims against.
-/

/-! ## A147279.P9082270650478937410

`A055643(A127193(n+1)*A287384(n))`
-/

namespace A147279.P9082270650478937410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055643 (A127193 (n + 1) * A287384 n).toNat

end

end A147279.P9082270650478937410

/-!
# A147280: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1000-1100-0111-0001 pattern in any orientation.

The programs for A147280, there is no canonical definition to state claims against.
-/

/-! ## A147280.P9470175384460581877

`A093413(A147190(n+1))`
-/

namespace A147280.P9470175384460581877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093413 (A147190 (n + 1)).toNat

end

end A147280.P9470175384460581877

/-! ## A147280.P17061019518082952107

`A121274(A147449(n+1))`
-/

namespace A147280.P17061019518082952107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121274 (A147449 (n + 1)).toNat

end

end A147280.P17061019518082952107

/-! ## A147280.P5749697222890933139

`A056670((2*A147190(n+1))²)`
-/

namespace A147280.P5749697222890933139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056670 ((2 * A147190 (n + 1)) ^ 2).toNat

end

end A147280.P5749697222890933139

/-!
# A147281: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1000-1100-0111-0001 pattern in any orientation.

The programs for A147281, there is no canonical definition to state claims against.
-/

/-! ## A147281.P15159351887443872966

`A387599(A336544(n+1)%A387616(n+1))`
-/

namespace A147281.P15159351887443872966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387599 (Int.tmod (A336544 (n + 1)) (A387616 (n + 1))).toNat

end

end A147281.P15159351887443872966

/-! ## A147281.P13260471293816286995

`A046074(A036052(n))`
-/

namespace A147281.P13260471293816286995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046074 (A036052 n).toNat

end

end A147281.P13260471293816286995

/-! ## A147281.P11122201650524346338

`A178239(A206119(n))`
-/

namespace A147281.P11122201650524346338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178239 (A206119 n).toNat

end

end A147281.P11122201650524346338

/-! ## A147281.P5126572733826470947

`A179181(A229884(n))`
-/

namespace A147281.P5126572733826470947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179181 (A229884 n).toNat

end

end A147281.P5126572733826470947

/-! ## A147281.P1039388523107495654

`A371401(A293169(n))`
-/

namespace A147281.P1039388523107495654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371401 (A293169 n).toNat

end

end A147281.P1039388523107495654

/-!
# A147282: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1000-1100-0111-0001 pattern in any orientation.

The programs for A147282, there is no canonical definition to state claims against.
-/

/-! ## A147282.P6050799606680830410

`A364501(A186947(n))`
-/

namespace A147282.P6050799606680830410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364501 (A186947 n).toNat

end

end A147282.P6050799606680830410

/-! ## A147282.P980654442042159236

`A216091(A006721(n)²)`
-/

namespace A147282.P980654442042159236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216091 (A006721 n ^ 2).toNat

end

end A147282.P980654442042159236

/-! ## A147282.P9321675772502352369

`A033034(A271714(n!))`
-/

namespace A147282.P9321675772502352369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033034 (A271714 (Nat.factorial n)).toNat

end

end A147282.P9321675772502352369

/-! ## A147282.P2988632577940020056

`A099375(A308932(∑[n]))`
-/

namespace A147282.P2988632577940020056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 (A308932 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A147282.P2988632577940020056

/-!
# A147283: Number of n X n binary arrays with all ones connected only in a 1100-0111-0001-0001 pattern in any orientation.

The programs for A147283, there is no canonical definition to state claims against.
-/

/-! ## A147283.P14741503896005733961

`A008620(A050344(n)²)`
-/

namespace A147283.P14741503896005733961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A050344 n ^ 2).toNat

end

end A147283.P14741503896005733961

/-! ## A147283.P17220328652405077056

`A269563(a(n-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A147283.P17220328652405077056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A269563 (a (n - 1)).toNat

end

end A147283.P17220328652405077056

/-!
# A147285: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1100-0111-0001-0001 pattern in any orientation.

The programs for A147285, there is no canonical definition to state claims against.
-/

/-! ## A147285.P5538515726168656789

`A104746(A151375(n))`
-/

namespace A147285.P5538515726168656789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104746 (A151375 n).toNat

end

end A147285.P5538515726168656789

/-! ## A147285.P14258065860498283874

`A342194(A032047(n+1))`
-/

namespace A147285.P14258065860498283874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342194 (A032047 (n + 1)).toNat

end

end A147285.P14258065860498283874

/-! ## A147285.P1051842772980323782

`A283976(lcm(3, A146041(n+1)))`
-/

namespace A147285.P1051842772980323782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283976 (Int.lcm 3 (A146041 (n + 1)))

end

end A147285.P1051842772980323782

/-! ## A147285.P5915861258149074263

`A000267(∑{d}[A092199(n+1), #])`
-/

namespace A147285.P5915861258149074263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092199 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A147285.P5915861258149074263

/-! ## A147285.P3481120414286315235

`∑{d}[A200542(n+1), A198193(#)]`
-/

namespace A147285.P3481120414286315235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A198193 d

end

end A147285.P3481120414286315235

/-!
# A147286: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1100-0111-0001-0001 pattern in any orientation.

The programs for A147286, there is no canonical definition to state claims against.
-/

/-! ## A147286.P14626999057742250760

`A101435(A059053(n+1)+1)`
-/

namespace A147286.P14626999057742250760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101435 (A059053 (n + 1) + 1).toNat

end

end A147286.P14626999057742250760

/-! ## A147286.P13538885699012968910

`A378785(A378784(n+1)^A308996(n))`
-/

namespace A147286.P13538885699012968910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378785 (SequenceMachineLib.roundAway ((A378784 (n + 1) : ℚ) ^ (A308996 n : ℤ))).toNat

end

end A147286.P13538885699012968910

/-! ## A147286.P5143658645959873267

`A273561(A122271(3*n+1)%A375621(n))`
-/

namespace A147286.P5143658645959873267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273561 (Int.tmod (A122271 (3 * n + 1)) (A375621 n)).toNat

end

end A147286.P5143658645959873267

/-!
# A147287: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1100-0111-0001-0001 pattern in any orientation.

The programs for A147287, there is no canonical definition to state claims against.
-/

/-! ## A147287.P5969651490335367446

`A006257(C(A308809(n), A308774(n)))`
-/

namespace A147287.P5969651490335367446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (Nat.choose (A308809 n).toNat (A308774 n).toNat)

end

end A147287.P5969651490335367446

/-! ## A147287.P558764693783552153

`A171968(A139784(n))`
-/

namespace A147287.P558764693783552153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171968 (A139784 n).toNat

end

end A147287.P558764693783552153

/-! ## A147287.P2066874087819064001

`A100322(A229887(n))`
-/

namespace A147287.P2066874087819064001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100322 (A229887 n).toNat

end

end A147287.P2066874087819064001

/-! ## A147287.P16609402554934921163

`A325687(A036589(n))`
-/

namespace A147287.P16609402554934921163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325687 (A036589 n).toNat

end

end A147287.P16609402554934921163

/-! ## A147287.P3908582378914188157

`A343431(A054423(n))`
-/

namespace A147287.P3908582378914188157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343431 (A054423 n).toNat

end

end A147287.P3908582378914188157

/-!
# A147288: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1100-0111-0001-0001 pattern in any orientation.

The programs for A147288, there is no canonical definition to state claims against.
-/

/-! ## A147288.P18047161376758842860

`A162309(C(n, floor(n/2))+1)`
-/

namespace A147288.P18047161376758842860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162309 (Nat.choose n ⌊(n : ℚ) / 2⌋.toNat + 1)

end

end A147288.P18047161376758842860

/-! ## A147288.P7442571711262037641

`A354764(Δ[ceil(3/2*a(n-1))]²)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A147288.P7442571711262037641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  ⌈(3 : ℚ) / 2 * (f1 (n - 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354764 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A147288.P7442571711262037641

/-! ## A147288.P5516729076526461825

`A275344(A318125(n))`
-/

namespace A147288.P5516729076526461825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275344 (A318125 n).toNat

end

end A147288.P5516729076526461825

/-! ## A147288.P6010461921392138409

`filter[A147048(2*n+1), A068432(#)]`
-/

namespace A147288.P6010461921392138409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147048 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A068432 (f1 j).toNat = 1) n)

end

end A147288.P6010461921392138409

/-!
# A147289: A multi-shifted and scaled Pascal triangle: t(n,m)=Binomial[n, m] + Sum[If[n >= 2*k,2*Binomial[n - 2*k, m - k], 0], {k, 1, Floor[n/2]}].

The programs for A147289, the canonical program `A147289.P13052934673246663967` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147289 has offset 0).

The definition of A147289 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A147289.P13052934673246663967

`T(n-1,k-1)+T(n-1,k)+2*T(col(n), T(n-1,k)-T(n-1,k-1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147289

/-- `T(n-1,k-1)+T(n-1,k)+2*T(col(n), T(n-1,k)-T(n-1,k-1))` -/
def P13052934673246663967.Spec : Prop :=
  ∀ n, (P13052934673246663967.a n : ℤ) = A147289 n

theorem P13052934673246663967.correct : P13052934673246663967.Spec := by
  intro n
  simp only [A147289]

end A147289

/-! ## A147289.P718058498342760484

`A028262(n)+T(n-2,k-1)` with `a(0)=1`
-/

namespace A147289.P718058498342760484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A028262 n + SequenceMachineLib.triUp2Left a n

end

end A147289.P718058498342760484

namespace A147289

/-- `A028262(n)+T(n-2,k-1)` -/
def P718058498342760484.Spec : Prop :=
  ∀ n, P718058498342760484.a n = A147289 n

end A147289

/-! ## A147289.P12440754334661665636

`2*A013580(n)-A007318(n)`
-/

namespace A147289.P12440754334661665636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A013580 n - A007318 n

end

end A147289.P12440754334661665636

namespace A147289

/-- `2*A013580(n)-A007318(n)` -/
def P12440754334661665636.Spec : Prop :=
  ∀ n, P12440754334661665636.a n = A147289 n

end A147289

/-! ## A147289.P9528087856390127314

`2*A013580(n)-abs(A130595(n))`
-/

namespace A147289.P9528087856390127314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A013580 n - |A130595 n|

end

end A147289.P9528087856390127314

namespace A147289

/-- `2*A013580(n)-abs(A130595(n))` -/
def P9528087856390127314.Spec : Prop :=
  ∀ n, P9528087856390127314.a n = A147289 n

end A147289

/-! ## A147289.P9006633617576362360

`2*A013580(n)-Δ[A102363(n)]`
-/

namespace A147289.P9006633617576362360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A013580 n - (f1 (n + 1) - f1 n)

end

end A147289.P9006633617576362360

namespace A147289

/-- `2*A013580(n)-Δ[A102363(n)]` -/
def P9006633617576362360.Spec : Prop :=
  ∀ n, P9006633617576362360.a n = A147289 n

end A147289

/-! ## A147289.P14340344725103675975

`T(n-2,k-1)+A323211(n)+A014473(n)` with `a(0)=1`
-/

namespace A147289.P14340344725103675975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n + (A323211 n + A014473 n)

end

end A147289.P14340344725103675975

namespace A147289

/-- `T(n-2,k-1)+A323211(n)+A014473(n)` -/
def P14340344725103675975.Spec : Prop :=
  ∀ n, P14340344725103675975.a n = A147289 n

end A147289

/-! ## A147289.P13999579444250179925

`T(n-2,k-1)+A007318(n)+A323211(n)-1` with `a(0)=1`
-/

namespace A147289.P13999579444250179925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n + (A007318 n + (A323211 n - 1))

end

end A147289.P13999579444250179925

namespace A147289

/-- `T(n-2,k-1)+A007318(n)+A323211(n)-1` -/
def P13999579444250179925.Spec : Prop :=
  ∀ n, P13999579444250179925.a n = A147289 n

end A147289

/-! ## A147289.P7427438376100046855

`A000122(2*n+1)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A147289.P7427438376100046855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000122 (2 * n + 1) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A147289.P7427438376100046855

namespace A147289

/-- `A000122(2*n+1)+T(n-1,k)+T(n-1,k-1)` -/
def P7427438376100046855.Spec : Prop :=
  ∀ n, P7427438376100046855.a n = A147289 n

end A147289

/-! ## A147289.P13916001272881368372

`T(n-1,k)+T(n-1,k-1)-A002448(2*n+1)` with `a(0)=1`
-/

namespace A147289.P13916001272881368372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n - A002448 (2 * n + 1)

end

end A147289.P13916001272881368372

namespace A147289

/-- `T(n-1,k)+T(n-1,k-1)-A002448(2*n+1)` -/
def P13916001272881368372.Spec : Prop :=
  ∀ n, P13916001272881368372.a n = A147289 n

end A147289

/-! ## A147289.P12065761669770310990

`A004277(A013580(n))-A007318(n)`
-/

namespace A147289.P12065761669770310990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A013580 n).toNat - A007318 n

end

end A147289.P12065761669770310990

namespace A147289

/-- `A004277(A013580(n))-A007318(n)` -/
def P12065761669770310990.Spec : Prop :=
  ∀ n, P12065761669770310990.a n = A147289 n

end A147289

/-!
# A147290: A Pascal triangle with an Eulerian-number shift: p(x,n)=If[n < 1, (x + 1)^(n + 1), (x + 1)^(n + 1) + (1 - x)^(n + 1)*PolyLog[ -n, x]].

The programs for A147290, there is no canonical definition to state claims against.
-/

/-! ## A147290.P14978795290817031487

`A007318(n)+A113607(n+1)%A046802(n)`
-/

namespace A147290.P14978795290817031487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + Int.tmod (A113607 (n + 1)) (A046802 n)

end

end A147290.P14978795290817031487

/-! ## A147290.P16040411332003911746

`A004525(A141591(n)+A134058(n))`
-/

namespace A147290.P16040411332003911746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A141591 n + A134058 n).toNat

end

end A147290.P16040411332003911746

/-! ## A147290.P12459691564766850574

`A065033(A141591(n)+A109128(n))`
-/

namespace A147290.P12459691564766850574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A141591 n + A109128 n).toNat

end

end A147290.P12459691564766850574

/-! ## A147290.P10914862624800027265

`A082660(A022173(n))`
-/

namespace A147290.P10914862624800027265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082660 (A022173 n).toNat

end

end A147290.P10914862624800027265

/-! ## A147290.P264910614447427713

`A071136(A081580(n))`
-/

namespace A147290.P264910614447427713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071136 (A081580 n).toNat

end

end A147290.P264910614447427713

/-!
# A147291: a(n) = Sum_{k=1..n^2-1} binomial(2k,k).

The programs for A147291, there is no canonical definition to state claims against.
-/

/-! ## A147291.P1249042997892783265

`A006134(n*(2+n))-1`
-/

namespace A147291.P1249042997892783265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006134 (n * (2 + n)) - 1

end

end A147291.P1249042997892783265

/-!
# A147292: Eigentriangle.

The programs for A147292, there is no canonical definition to state claims against.
-/

/-! ## A147292.P6757792360139976596

`A085516(A144155(n))-char[10]`
-/

namespace A147292.P6757792360139976596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085516 (A144155 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A147292.P6757792360139976596

/-! ## A147292.P1463827261449517785

`A078391(n)-A054908(A125177(n))`
-/

namespace A147292.P1463827261449517785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078391 n - A054908 (A125177 n).toNat

end

end A147292.P1463827261449517785

/-! ## A147292.P2249003917645846536

`A078391(n)-A025466(A296531(n))`
-/

namespace A147292.P2249003917645846536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078391 n - A025466 (A296531 n).toNat

end

end A147292.P2249003917645846536

/-! ## A147292.P17196502685769403224

`A078391(n)-A102683(A224960(n))`
-/

namespace A147292.P17196502685769403224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078391 n - A102683 (A224960 n).toNat

end

end A147292.P17196502685769403224

/-! ## A147292.P16467113338149010616

`A078391(n)-A025466(A328923(n))`
-/

namespace A147292.P16467113338149010616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078391 n - A025466 (A328923 n).toNat

end

end A147292.P16467113338149010616

/-!
# A147293: Triangle read by rows, A011782 convolved with A001519.

The programs for A147293, there is no canonical definition to state claims against.
-/

/-! ## A147293.P6677668261887673279

`A152251(A080036(n+1))`
-/

namespace A147293.P6677668261887673279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152251 (A080036 (n + 1)).toNat

end

end A147293.P6677668261887673279

/-! ## A147293.P15904922874101579259

`abs(A152568(n))*A144224(n+1)`
-/

namespace A147293.P15904922874101579259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A152568 n| * A144224 (n + 1)

end

end A147293.P15904922874101579259

/-! ## A147293.P12843649492364772748

`A144224(n+1)*A155038(n+1)`
-/

namespace A147293.P12843649492364772748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144224 (n + 1) * A155038 (n + 1)

end

end A147293.P12843649492364772748

/-! ## A147293.P7240987335230012387

`abs(A152568(n))*A062877(A059268(n))`
-/

namespace A147293.P7240987335230012387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A152568 n| * A062877 (A059268 n).toNat

end

end A147293.P7240987335230012387

/-! ## A147293.P9501238849759254412

`abs(A122367(A002262(n))*A152568(n))`
-/

namespace A147293.P9501238849759254412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A122367 (A002262 n).toNat * A152568 n|

end

end A147293.P9501238849759254412

/-! ## A147293.P12905354442941678789

`A062877(A059268(n))*A155038(n+1)`
-/

namespace A147293.P12905354442941678789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062877 (A059268 n).toNat * A155038 (n + 1)

end

end A147293.P12905354442941678789

/-! ## A147293.P2983259071501399381

`A122367(A002262(n))*A155038(n+1)`
-/

namespace A147293.P2983259071501399381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 (A002262 n).toNat * A155038 (n + 1)

end

end A147293.P2983259071501399381

/-! ## A147293.P11700964941979187238

`A027935(A245300(n))*A155038(n+1)`
-/

namespace A147293.P11700964941979187238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 (A245300 n).toNat * A155038 (n + 1)

end

end A147293.P11700964941979187238

/-! ## A147293.P12462514622531563325

`A001519(A002260(n+1))*A155038(n+1)`
-/

namespace A147293.P12462514622531563325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (A002260 (n + 1)).toNat * A155038 (n + 1)

end

end A147293.P12462514622531563325

/-! ## A147293.P6266392684162614768

`A000045(A158405(n+1))*A155038(n+1)`
-/

namespace A147293.P6266392684162614768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A158405 (n + 1)).toNat * A155038 (n + 1)

end

end A147293.P6266392684162614768

/-!
# A147294: Eigentriangle, row sums = A125275.

The programs for A147294, there is no canonical definition to state claims against.
-/

/-! ## A147294.P13870530547810554017

`A039599(n)*A125275(A002262(n))`
-/

namespace A147294.P13870530547810554017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039599 n * A125275 (A002262 n).toNat

end

end A147294.P13870530547810554017

/-! ## A147294.P13379564301323375749

`A050165(A061579(n))*A125275(A002262(n))`
-/

namespace A147294.P13379564301323375749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050165 (A061579 n).toNat * A125275 (A002262 n).toNat

end

end A147294.P13379564301323375749

/-! ## A147294.P7282579389305162811

`A050165(A038722(n+2))*A125275(A002262(n))`
-/

namespace A147294.P7282579389305162811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050165 (A038722 (n + 2)).toNat * A125275 (A002262 n).toNat

end

end A147294.P7282579389305162811

/-!
# A147295: Pascal triangle shifted MacMahon numbers: p(x,n)=If[n < 2, -(-2)^n*(x - 1)^(n + 1)*LerchPhi[x, -n, 1/2], 2*x*(x + 1)^(n - 2) - (-2)^n*(x - 1)^(n + 1)*LerchPhi[x, -n, 1/2]].

The programs for A147295, there is no canonical definition to state claims against.
-/

/-! ## A147295.P16049489772025791

`A060187(n+1)+A028275(n)-A007318(n)`
-/

namespace A147295.P16049489772025791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (n + 1) + (A028275 n - A007318 n)

end

end A147295.P16049489772025791

/-! ## A147295.P15833630717344520540

`A060187(n+1)+A001221(A257608(n))`
-/

namespace A147295.P15833630717344520540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (n + 1) + A001221 (A257608 n).toNat

end

end A147295.P15833630717344520540

/-! ## A147295.P4978678456052626493

`A001221(A257608(n))+A257612(n)/A137688(n)`
-/

namespace A147295.P4978678456052626493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001221 (A257608 n).toNat : ℚ) + (A257612 n : ℚ) / (A137688 n : ℚ)

end

end A147295.P4978678456052626493

/-! ## A147295.P7664040018826370449

`A001221(A257608(n))+(A154337(n)+A154334(n))/2`
-/

namespace A147295.P7664040018826370449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001221 (A257608 n).toNat : ℚ) + (A154337 n + A154334 n : ℚ) / 2

end

end A147295.P7664040018826370449

/-! ## A147295.P2209255001311899904

`A001221(A257608(n))+2*A168523(n)-A168524(n)`
-/

namespace A147295.P2209255001311899904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A257608 n).toNat + (2 * A168523 n - A168524 n)

end

end A147295.P2209255001311899904

/-!
# A147296: a(n) = n*(9*n+2).

The programs for A147296, the canonical program `A147296.P3605709138452781436` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147296 has offset 0).

The definition of A147296 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(9*n+2)` (program `A147296.P3605709138452781436`, by `A147296.P3605709138452781436.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147296.P3605709138452781436

`n*(9*n+2)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147296

/-- `n*(9*n+2)` -/
def P3605709138452781436.Spec : Prop :=
  ∀ n, (P3605709138452781436.a n : ℤ) = A147296 n

theorem P3605709138452781436.correct : P3605709138452781436.Spec := by
  intro n
  simp only [A147296]

end A147296

/-! ## A147296.P5099955389956438784

`ogf((11x+7x^2)/(1-3x+3x^2-x^3))`
-/

namespace A147296.P5099955389956438784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, 7] [1, -3, 3, -1] n

end

end A147296.P5099955389956438784

namespace A147296

/-- `ogf((11x+7x^2)/(1-3x+3x^2-x^3))` -/
def P5099955389956438784.Spec : Prop :=
  ∀ n, P5099955389956438784.a n = A147296 n

/-- Found by the tactic `generating_function`. -/
theorem P5099955389956438784.correct : P5099955389956438784.Spec := by
  sequence_tactic Tactics.generating_function [A147296] [A147296.P5099955389956438784.a, A147296.P3605709138452781436.a] [] {numerator := [0, 11, 7], denominator := [1, -3, 3, -1], expansion := "program", features := []}

end A147296

/-! ## A147296.P627492172413044934

`∑[a(n-1)+18]` with `a(0)=0, a(1)=11`
-/

namespace A147296.P627492172413044934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 11] fun n f1 =>
  f1 (n - 1) + 18

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147296.P627492172413044934

namespace A147296

/-- `∑[a(n-1)+18]` -/
def P627492172413044934.Spec : Prop :=
  ∀ n, (P627492172413044934.a n : ℤ) = A147296 n

/-- Found by the tactic `keepers_merged`. -/
theorem P627492172413044934.correct : P627492172413044934.Spec := by
  sequence_tactic Tactics.keepers_merged [A147296] [A147296.P627492172413044934.f1, A147296.P627492172413044934.a, A147296.P3605709138452781436.a] []

end A147296

/-! ## A147296.P13344907546128136995

`∑[ogf((11x+7x^2)/(1-2x+x^2))]`
-/

namespace A147296.P13344907546128136995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, 7] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147296.P13344907546128136995

namespace A147296

/-- `∑[ogf((11x+7x^2)/(1-2x+x^2))]` -/
def P13344907546128136995.Spec : Prop :=
  ∀ n, P13344907546128136995.a n = A147296 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13344907546128136995.correct : P13344907546128136995.Spec := by
  sequence_tactic Tactics.keepers_merged [A147296] [A147296.P13344907546128136995.f1, A147296.P13344907546128136995.a, A147296.P3605709138452781436.a] []

end A147296

/-! ## A147296.P11624495440890998512

`7-∑[a(n-1)-18]` with `a(0)=7`
-/

namespace A147296.P11624495440890998512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  f1 (n - 1) - 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147296.P11624495440890998512

namespace A147296

/-- `7-∑[a(n-1)-18]` -/
def P11624495440890998512.Spec : Prop :=
  ∀ n, P11624495440890998512.a n = A147296 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11624495440890998512.correct : P11624495440890998512.Spec := by
  sequence_tactic Tactics.keepers_merged [A147296] [A147296.P11624495440890998512.f1, A147296.P11624495440890998512.a, A147296.P3605709138452781436.a] []

end A147296

/-! ## A147296.P2432591787028371494

`11*n²-4*C(n, 2)`
-/

namespace A147296.P2432591787028371494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (11 * n ^ 2 : ℤ) - (4 * Nat.choose n 2 : ℤ)

end

end A147296.P2432591787028371494

namespace A147296

/-- `11*n²-4*C(n, 2)` -/
def P2432591787028371494.Spec : Prop :=
  ∀ n, P2432591787028371494.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P2432591787028371494.correct : P2432591787028371494.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P2432591787028371494.a, A147296.P3605709138452781436.a] [] {features := ["choose"]}

end A147296

/-! ## A147296.P12728211675741572806

`Δ[(6*n-1)*C(n, 2)]`
-/

namespace A147296.P12728211675741572806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((6 * n : ℤ) - 1) * (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147296.P12728211675741572806

namespace A147296

/-- `Δ[(6*n-1)*C(n, 2)]` -/
def P12728211675741572806.Spec : Prop :=
  ∀ n, P12728211675741572806.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P12728211675741572806.correct : P12728211675741572806.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P12728211675741572806.f1, A147296.P12728211675741572806.a, A147296.P3605709138452781436.a] [] {features := ["choose"]}

end A147296

/-! ## A147296.P13577806962786559962

`A045945(n)-n`
-/

namespace A147296.P13577806962786559962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045945 n - (n : ℤ)

end

end A147296.P13577806962786559962

namespace A147296

/-- `A045945(n)-n` -/
def P13577806962786559962.Spec : Prop :=
  ∀ n, P13577806962786559962.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P13577806962786559962.correct : P13577806962786559962.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P13577806962786559962.a, A147296.P3605709138452781436.a] [A045945, A045945.P14001929662270589613.a] {features := []}

end A147296

/-! ## A147296.P5293939835385249538

`∑[A019557(n)-1]`
-/

namespace A147296.P5293939835385249538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019557 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147296.P5293939835385249538

namespace A147296

/-- `∑[A019557(n)-1]` -/
def P5293939835385249538.Spec : Prop :=
  ∀ n, P5293939835385249538.a n = A147296 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5293939835385249538.correct : P5293939835385249538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147296] [A147296.P5293939835385249538.f1, A147296.P5293939835385249538.a, A147296.P3605709138452781436.a] [A019557, A019557.P16325923297682815725.a]

end A147296

/-! ## A147296.P17050514109031406990

`A033585(n)+n²`
-/

namespace A147296.P17050514109031406990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033585 n + (n ^ 2 : ℤ)

end

end A147296.P17050514109031406990

namespace A147296

/-- `A033585(n)+n²` -/
def P17050514109031406990.Spec : Prop :=
  ∀ n, P17050514109031406990.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P17050514109031406990.correct : P17050514109031406990.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P17050514109031406990.a, A147296.P3605709138452781436.a] [A033585, A033585.P9867637388797284521.a] {features := []}

end A147296

/-! ## A147296.P18410259547501157645

`A082040(n)-(n+1)`
-/

namespace A147296.P18410259547501157645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082040 n - (n + 1 : ℤ)

end

end A147296.P18410259547501157645

namespace A147296

/-- `A082040(n)-(n+1)` -/
def P18410259547501157645.Spec : Prop :=
  ∀ n, P18410259547501157645.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P18410259547501157645.correct : P18410259547501157645.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P18410259547501157645.a, A147296.P3605709138452781436.a] [A082040, A082040.P13987900187150890134.a] {features := []}

end A147296

/-! ## A147296.P3020716490801394916

`A016766(n)+2*n`
-/

namespace A147296.P3020716490801394916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + (2 * n : ℤ)

end

end A147296.P3020716490801394916

namespace A147296

/-- `A016766(n)+2*n` -/
def P3020716490801394916.Spec : Prop :=
  ∀ n, P3020716490801394916.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P3020716490801394916.correct : P3020716490801394916.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P3020716490801394916.a, A147296.P3605709138452781436.a] [A016766, A016766.P3834823630241441293.a] {features := []}

end A147296

/-! ## A147296.P13894194201721591681

`2*A022267(n)+n`
-/

namespace A147296.P13894194201721591681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022267 n + (n : ℤ)

end

end A147296.P13894194201721591681

namespace A147296

/-- `2*A022267(n)+n` -/
def P13894194201721591681.Spec : Prop :=
  ∀ n, P13894194201721591681.a n = A147296 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13894194201721591681.correct : P13894194201721591681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147296] [A147296.P13894194201721591681.a, A147296.P3605709138452781436.a] [A022267, A022267.P13664173545083149253.a]

end A147296

/-! ## A147296.P324485331851747718

`2*A081266(n)-n`
-/

namespace A147296.P324485331851747718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081266 n - (n : ℤ)

end

end A147296.P324485331851747718

namespace A147296

/-- `2*A081266(n)-n` -/
def P324485331851747718.Spec : Prop :=
  ∀ n, P324485331851747718.a n = A147296 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P324485331851747718.correct : P324485331851747718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147296] [A147296.P324485331851747718.a, A147296.P3605709138452781436.a] [A081266, A081266.P4675071685135098826.a]

end A147296

/-! ## A147296.P5703217896710800241

`(A144314(n)+n)/2`
-/

namespace A147296.P5703217896710800241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144314 n + (n : ℤ) : ℚ) / 2

end

end A147296.P5703217896710800241

namespace A147296

/-- `(A144314(n)+n)/2` -/
def P5703217896710800241.Spec : Prop :=
  ∀ n, P5703217896710800241.a n = (A147296 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5703217896710800241.correct : P5703217896710800241.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P5703217896710800241.a, A147296.P3605709138452781436.a] [A144314, A144314.P8498779635623249334.a] {features := []}

end A147296

/-! ## A147296.P17353781449497664511

`A013656(n)+4*n`
-/

namespace A147296.P17353781449497664511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013656 n + (4 * n : ℤ)

end

end A147296.P17353781449497664511

namespace A147296

/-- `A013656(n)+4*n` -/
def P17353781449497664511.Spec : Prop :=
  ∀ n, P17353781449497664511.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P17353781449497664511.correct : P17353781449497664511.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P17353781449497664511.a, A147296.P3605709138452781436.a] [A013656, A013656.P11559324039876728310.a] {features := []}

end A147296

/-! ## A147296.P839909077020733261

`A045946(n)/2-n`
-/

namespace A147296.P839909077020733261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045946 n : ℚ) / 2 - (n : ℚ)

end

end A147296.P839909077020733261

namespace A147296

/-- `A045946(n)/2-n` -/
def P839909077020733261.Spec : Prop :=
  ∀ n, P839909077020733261.a n = (A147296 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P839909077020733261.correct : P839909077020733261.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P839909077020733261.a, A147296.P3605709138452781436.a] [A045946, A045946.P9467780037797056746.a] {features := []}

end A147296

/-! ## A147296.P7597322501037017587

`3*A049451(n)-n`
-/

namespace A147296.P7597322501037017587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A049451 n - (n : ℤ)

end

end A147296.P7597322501037017587

namespace A147296

/-- `3*A049451(n)-n` -/
def P7597322501037017587.Spec : Prop :=
  ∀ n, P7597322501037017587.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P7597322501037017587.correct : P7597322501037017587.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P7597322501037017587.a, A147296.P3605709138452781436.a] [A049451, A049451.P10593396330720355076.a] {features := []}

end A147296

/-! ## A147296.P15326275173587174625

`n*A017197(n)-n`
-/

namespace A147296.P15326275173587174625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A017197 n - (n : ℤ)

end

end A147296.P15326275173587174625

namespace A147296

/-- `n*A017197(n)-n` -/
def P15326275173587174625.Spec : Prop :=
  ∀ n, P15326275173587174625.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P15326275173587174625.correct : P15326275173587174625.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P15326275173587174625.a, A147296.P3605709138452781436.a] [A017197, A017197.P8201470797211874866.a] {features := []}

end A147296

/-! ## A147296.P5965646770360161596

`n²+A188135(n)-1`
-/

namespace A147296.P5965646770360161596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A188135 n - 1)

end

end A147296.P5965646770360161596

namespace A147296

/-- `n²+A188135(n)-1` -/
def P5965646770360161596.Spec : Prop :=
  ∀ n, P5965646770360161596.a n = A147296 n

/-- Found by the tactic `unfold_references`. -/
theorem P5965646770360161596.correct : P5965646770360161596.Spec := by
  sequence_tactic Tactics.unfold_references [A147296] [A147296.P5965646770360161596.a, A147296.P3605709138452781436.a] [A188135, A188135.P13478576752506582860.a] {features := []}

end A147296

/-!
# A147297: Primes of the form (2k)^2 + 3(2k + 1)^2.

The programs for A147297, the canonical program `A147297.P13953450478721727119` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147297 has offset 1).

The definition of A147297 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A147297.P13700338017808972736

`∩[A054554(2*(n+1)), A002383(n+2)]`
-/

namespace A147297.P13700338017808972736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054554 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002383 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147297.P13700338017808972736

namespace A147297

/-- `∩[A054554(2*(n+1)), A002383(n+2)]` -/
def P13700338017808972736.Spec : Prop :=
  ∀ n, (P13700338017808972736.a n : ℤ) = A147297 (n + 1)

end A147297

/-! ## A147297.P15588191634981272444

`∩[A054554(2*(n+1)), A059055(n+2)]`
-/

namespace A147297.P15588191634981272444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054554 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059055 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147297.P15588191634981272444

namespace A147297

/-- `∩[A054554(2*(n+1)), A059055(n+2)]` -/
def P15588191634981272444.Spec : Prop :=
  ∀ n, (P15588191634981272444.a n : ℤ) = A147297 (n + 1)

end A147297

/-! ## A147297.P16041642985721877189

`∩[A054554(2*(n+1)), A206864(n+2)]`
-/

namespace A147297.P16041642985721877189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054554 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206864 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147297.P16041642985721877189

namespace A147297

/-- `∩[A054554(2*(n+1)), A206864(n+2)]` -/
def P16041642985721877189.Spec : Prop :=
  ∀ n, (P16041642985721877189.a n : ℤ) = A147297 (n + 1)

end A147297

/-! ## A147297.P844573170979128936

`∩[A054554(2*(n+1)), A206946(n+2)]`
-/

namespace A147297.P844573170979128936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054554 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206946 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147297.P844573170979128936

namespace A147297

/-- `∩[A054554(2*(n+1)), A206946(n+2)]` -/
def P844573170979128936.Spec : Prop :=
  ∀ n, (P844573170979128936.a n : ℤ) = A147297 (n + 1)

end A147297

/-! ## A147297.P4652462146144799072

`∩[A054554(2*(n+1)), A346156(n+2)]`
-/

namespace A147297.P4652462146144799072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054554 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346156 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147297.P4652462146144799072

namespace A147297

/-- `∩[A054554(2*(n+1)), A346156(n+2)]` -/
def P4652462146144799072.Spec : Prop :=
  ∀ n, (P4652462146144799072.a n : ℤ) = A147297 (n + 1)

end A147297

/-! ## A147297.P13953450478721727119

`record[A108154(4*(n+1)+2)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A147297

/-- `record[A108154(4*(n+1)+2)]` -/
def P13953450478721727119.Spec : Prop :=
  ∀ n, P13953450478721727119.a n = A147297 (n + 1)

theorem P13953450478721727119.correct : P13953450478721727119.Spec := by
  intro n
  simp only [A147297, Nat.add_sub_cancel]

end A147297

/-!
# A147298: Minimum of rad(m (n - m) n) for 0 < m < n, gcd(m,n) = 1, where rad(k) = A007947(k) = product of prime factors of k.

The programs for A147298, there is no canonical definition to state claims against.
-/

/-! ## A147298.P7841878719054608144

`A007947((n+2)*A392257(n+2))`
-/

namespace A147298.P7841878719054608144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 ((n + 2 : ℤ) * A392257 (n + 2)).toNat

end

end A147298.P7841878719054608144

/-! ## A147298.P15211836283746818187

`A015052(A078615(n+2)*A199343(n))`
-/

namespace A147298.P15211836283746818187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015052 (A078615 (n + 2) * A199343 n).toNat

end

end A147298.P15211836283746818187

/-! ## A147298.P7949966778695099413

`∏{p}[A028310(A078615(n+2)*A199343(n)), #]`
-/

namespace A147298.P7949966778695099413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A078615 (n + 2) * A199343 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A147298.P7949966778695099413

/-! ## A147298.P15861381283541620785

`∏{p}[A033996(A029970(n+2)), #]`
-/

namespace A147298.P15861381283541620785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033996 (A029970 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A147298.P15861381283541620785

