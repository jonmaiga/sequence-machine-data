import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A180800: Number of distinct solutions of sum{i=1..8}(x(2i-1)*x(2i)) = 0 (mod n), with x() in 0..n-1.

The programs for A180800, there is no canonical definition to state claims against.
-/

/-! ## A180800.P8906490864088180422

`A180803(A046691(n+6)-3)`
-/

namespace A180800.P8906490864088180422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180803 (A046691 (n + 6) - 3).toNat

end

end A180800.P8906490864088180422

/-!
# A180801: Number of distinct solutions of sum{i=1..9}(x(2i-1)*x(2i)) = 0 (mod n), with x() in 0..n-1.

The programs for A180801, there is no canonical definition to state claims against.
-/

/-! ## A180801.P17820337407750765319

`A180803(A155212(n+5))`
-/

namespace A180801.P17820337407750765319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180803 (A155212 (n + 5)).toNat

end

end A180801.P17820337407750765319

/-!
# A180802: Number of distinct solutions of sum{i=1..10}(x(2i-1)*x(2i)) = 0 (mod n), with x() in 0..n-1.

The programs for A180802, there is no canonical definition to state claims against.
-/

/-! ## A180802.P13331513849411294322

`A180803(A056000(n+6)+1)`
-/

namespace A180802.P13331513849411294322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180803 (A056000 (n + 6) + 1).toNat

end

end A180802.P13331513849411294322

/-!
# A180803: T(n,k)=number of distinct solutions to sum{i=1..k}(x(2i-1)*x(2i)) == 0 (mod n), with x() in 0..n-1.

The programs for A180803, there is no canonical definition to state claims against.
-/

/-! ## A180803.P3779192544227280515

`A064515(A227450(n+1))`
-/

namespace A180803.P3779192544227280515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064515 (A227450 (n + 1)).toNat

end

end A180803.P3779192544227280515

/-! ## A180803.P15586813087876358427

`A276621(A066991(n+1))`
-/

namespace A180803.P15586813087876358427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276621 (A066991 (n + 1)).toNat

end

end A180803.P15586813087876358427

/-! ## A180803.P3841466526291661180

`A082429(A321163(n+1))`
-/

namespace A180803.P3841466526291661180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082429 (A321163 (n + 1)).toNat

end

end A180803.P3841466526291661180

/-! ## A180803.P2434903610853267481

`A382397(A049055(n+1))`
-/

namespace A180803.P2434903610853267481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382397 (A049055 (n + 1)).toNat

end

end A180803.P2434903610853267481

/-! ## A180803.P3618351967003203062

`A331256(A245789(n+1))`
-/

namespace A180803.P3618351967003203062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331256 (A245789 (n + 1)).toNat

end

end A180803.P3618351967003203062

/-!
# A180804: Number of distinct solutions of sum{i=1..2}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180804, there is no canonical definition to state claims against.
-/

/-! ## A180804.P13705959712688628053

`A180784(n+1)+(n+1)*A180783(n+1)`
-/

namespace A180804.P13705959712688628053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180784 (n + 1) + (n + 1 : ℤ) * A180783 (n + 1)

end

end A180804.P13705959712688628053

/-! ## A180804.P17865211300891379716

`A180784(n+1)+(n+1)*A180793(∑[n+1])`
-/

namespace A180804.P17865211300891379716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180784 (n + 1) + (n + 1 : ℤ) * A180793 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180804.P17865211300891379716

/-! ## A180804.P101839477154191327

`A180813(∑[n+2])`
-/

namespace A180804.P101839477154191327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180804.P101839477154191327

/-!
# A180805: Number of distinct solutions of sum{i=1..3}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180805, there is no canonical definition to state claims against.
-/

/-! ## A180805.P14039097760071742623

`A180813(∑[n+3]+1)`
-/

namespace A180805.P14039097760071742623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A180805.P14039097760071742623

/-!
# A180806: Number of distinct solutions of sum{i=1..4}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180806, there is no canonical definition to state claims against.
-/

/-! ## A180806.P574377953024738416

`A180813(A055998(n+2))`
-/

namespace A180806.P574377953024738416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (A055998 (n + 2)).toNat

end

end A180806.P574377953024738416

/-!
# A180807: Number of distinct solutions of sum{i=1..5}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180807, there is no canonical definition to state claims against.
-/

/-! ## A180807.P5305288851680767327

`A180813(∑[n+5]+6)`
-/

namespace A180807.P5305288851680767327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A180807.P5305288851680767327

/-!
# A180808: Number of distinct solutions of sum{i=1..6}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180808, there is no canonical definition to state claims against.
-/

/-! ## A180808.P684473742131121178

`A180813(∑[n+6]+10)`
-/

namespace A180808.P684473742131121178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A180808.P684473742131121178

/-!
# A180809: Number of distinct solutions of sum{i=1..7}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180809, there is no canonical definition to state claims against.
-/

/-! ## A180809.P12473351374769306649

`A180813(A055999(n+4))`
-/

namespace A180809.P12473351374769306649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (A055999 (n + 4)).toNat

end

end A180809.P12473351374769306649

/-!
# A180810: Number of distinct solutions of sum{i=1..8}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180810, there is no canonical definition to state claims against.
-/

/-! ## A180810.P11321630260630418454

`A180813(A000217(n+8)-7)`
-/

namespace A180810.P11321630260630418454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (A000217 (n + 8) - 7).toNat

end

end A180810.P11321630260630418454

/-!
# A180811: Number of distinct solutions of sum{i=1..9}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180811, there is no canonical definition to state claims against.
-/

/-! ## A180811.P10282215293261115618

`A180813(A155212(n+5))`
-/

namespace A180811.P10282215293261115618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (A155212 (n + 5)).toNat

end

end A180811.P10282215293261115618

/-!
# A180812: Number of distinct solutions of sum{i=1..10}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180812, there is no canonical definition to state claims against.
-/

/-! ## A180812.P15079925416292811391

`A180813(A000124(n+10)-10)`
-/

namespace A180812.P15079925416292811391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180813 (A000124 (n + 10) - 10).toNat

end

end A180812.P15079925416292811391

/-!
# A180813: T(n,k)=number of distinct solutions of sum{i=1..k}(x(2i-1)*x(2i)) = 1 (mod n), with x() in 0..n-1.

The programs for A180813, there is no canonical definition to state claims against.
-/

/-! ## A180813.P5711089493996520154

`A035607(n)-A327785(A019320(n))`
-/

namespace A180813.P5711089493996520154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035607 n - A327785 (A019320 n).toNat

end

end A180813.P5711089493996520154

/-! ## A180813.P8047947429130178675

`A028391(A200057(n+1)^A046620(n+1))`
-/

namespace A180813.P8047947429130178675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028391 (SequenceMachineLib.roundAway ((A200057 (n + 1) : ℚ) ^ (A046620 (n + 1) : ℤ))).toNat

end

end A180813.P8047947429130178675

/-! ## A180813.P9659920290578920555

`A261348(A091042(n))`
-/

namespace A180813.P9659920290578920555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261348 (A091042 n).toNat

end

end A180813.P9659920290578920555

/-! ## A180813.P2380894630544277484

`A291592(A132819(n+1))`
-/

namespace A180813.P2380894630544277484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291592 (A132819 (n + 1)).toNat

end

end A180813.P2380894630544277484

/-!
# A180814: Number of distinct solutions of Sum_{i=1..2}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180814, there is no canonical definition to state claims against.
-/

/-! ## A180814.P2682259907660629826

`A180823(∑[n+2])`
-/

namespace A180814.P2682259907660629826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180814.P2682259907660629826

/-!
# A180815: Number of distinct solutions of sum{i=1..3}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180815, there is no canonical definition to state claims against.
-/

/-! ## A180815.P8678242455318167254

`A180823(∑[n+3]+1)`
-/

namespace A180815.P8678242455318167254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A180815.P8678242455318167254

/-! ## A180815.P16535374917683490383

`A255120(A303204(n+1))`
-/

namespace A180815.P16535374917683490383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255120 (A303204 (n + 1)).toNat

end

end A180815.P16535374917683490383

/-!
# A180816: Number of distinct solutions of sum{i=1..4}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180816, there is no canonical definition to state claims against.
-/

/-! ## A180816.P3949494235196247836

`A180823(∑[n+4]+3)`
-/

namespace A180816.P3949494235196247836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A180816.P3949494235196247836

/-! ## A180816.P3265149994224492861

`A085863(A144067(n))`
-/

namespace A180816.P3265149994224492861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085863 (A144067 n).toNat

end

end A180816.P3265149994224492861

/-! ## A180816.P9026546445233949901

`A320312(A149331(n))`
-/

namespace A180816.P9026546445233949901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320312 (A149331 n).toNat

end

end A180816.P9026546445233949901

/-!
# A180817: Number of distinct solutions of sum{i=1..5}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180817, there is no canonical definition to state claims against.
-/

/-! ## A180817.P16660971267115574128

`A180823(∑[n+5]+6)`
-/

namespace A180817.P16660971267115574128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A180817.P16660971267115574128

/-!
# A180818: Number of distinct solutions of Sum_{i=1..6}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180818, there is no canonical definition to state claims against.
-/

/-! ## A180818.P16274294707977786583

`A180823(A052905(n+3))`
-/

namespace A180818.P16274294707977786583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (A052905 (n + 3)).toNat

end

end A180818.P16274294707977786583

/-! ## A180818.P15515933070554402056

`A126206(A061997(n))`
-/

namespace A180818.P15515933070554402056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126206 (A061997 n).toNat

end

end A180818.P15515933070554402056

/-!
# A180819: Number of distinct solutions of sum{i=1..7}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180819, there is no canonical definition to state claims against.
-/

/-! ## A180819.P3278811907827440784

`A180823(A055999(n+4))`
-/

namespace A180819.P3278811907827440784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (A055999 (n + 4)).toNat

end

end A180819.P3278811907827440784

/-! ## A180819.P1690966259355496610

`A067366(A005034(n))`
-/

namespace A180819.P1690966259355496610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067366 (A005034 n).toNat

end

end A180819.P1690966259355496610

/-!
# A180820: Number of distinct solutions of sum{i=1..8}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180820, there is no canonical definition to state claims against.
-/

/-! ## A180820.P18201964230582780261

`A180823(A155212(n+4)+1)`
-/

namespace A180820.P18201964230582780261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (A155212 (n + 4) + 1).toNat

end

end A180820.P18201964230582780261

/-! ## A180820.P6032233418975110830

`A101730(A045632(n))`
-/

namespace A180820.P6032233418975110830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101730 (A045632 n).toNat

end

end A180820.P6032233418975110830

/-!
# A180821: Number of distinct solutions of sum{i=1..9}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180821, there is no canonical definition to state claims against.
-/

/-! ## A180821.P14170325557120697564

`A180823(A155212(n+5))`
-/

namespace A180821.P14170325557120697564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (A155212 (n + 5)).toNat

end

end A180821.P14170325557120697564

/-! ## A180821.P3434846685300839081

`A292150(A149125(n+1))`
-/

namespace A180821.P3434846685300839081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292150 (A149125 (n + 1)).toNat

end

end A180821.P3434846685300839081

/-!
# A180822: Number of distinct solutions of sum{i=1..10}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180822, there is no canonical definition to state claims against.
-/

/-! ## A180822.P8803111716581913960

`A180823(A155212(n+6)-1)`
-/

namespace A180822.P8803111716581913960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180823 (A155212 (n + 6) - 1).toNat

end

end A180822.P8803111716581913960

/-! ## A180822.P16069276457572648472

`A216807(A027976(n+1))`
-/

namespace A180822.P16069276457572648472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216807 (A027976 (n + 1)).toNat

end

end A180822.P16069276457572648472

/-!
# A180823: T(n,k)=number of distinct solutions of sum{i=1..k}(x(2i-1)*x(2i)) = 0 (mod n), with x() only in 2..n-2.

The programs for A180823, there is no canonical definition to state claims against.
-/

/-! ## A180823.P15851967481989337046

`A212618(A327722(n))`
-/

namespace A180823.P15851967481989337046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212618 (A327722 n).toNat

end

end A180823.P15851967481989337046

/-! ## A180823.P1676453672107253838

`A267333(A274859(n))%3`
-/

namespace A180823.P1676453672107253838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267333 (A274859 n).toNat) 3

end

end A180823.P1676453672107253838

/-! ## A180823.P11599777721785179088

`A083919(A126168(n+1)+A121426(n))`
-/

namespace A180823.P11599777721785179088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083919 (A126168 (n + 1) + A121426 n).toNat

end

end A180823.P11599777721785179088

/-! ## A180823.P17982922527312038818

`A039941(and(A002262(n), A125841(n+4)))`
-/

namespace A180823.P17982922527312038818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039941 (Int.land (A002262 n) (A125841 (n + 4))).toNat

end

end A180823.P17982922527312038818

/-! ## A180823.P223267847348514858

`A004524(A002262(n)%A195152(3*n+1))`
-/

namespace A180823.P223267847348514858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (Int.tmod (A002262 n) (A195152 (3 * n + 1))).toNat

end

end A180823.P223267847348514858

/-!
# A180824: Number of distinct solutions of Sum_{i=1..1} x(2i-1)*x(2i) = 1 (mod n), with x() only in 2..n-2.

The programs for A180824, the canonical program `A180824.P4915511822982714582` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180824 has offset 1).

The definition of A180824 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 420 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180824.P4915511822982714582

`(A180783(n+1)-2)%A108411(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A180824

/-- `(A180783(n+1)-2)%A108411(n)` -/
def P4915511822982714582.Spec : Prop :=
  ∀ n, P4915511822982714582.a n = A180824 (n + 1)

theorem P4915511822982714582.correct : P4915511822982714582.Spec := by
  intro n
  simp only [A180824, Nat.add_sub_cancel]

end A180824

/-! ## A180824.P10150991853652330016

`A025581(A000124(A028242(n))-A180783(n+1))`
-/

namespace A180824.P10150991853652330016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A000124 (A028242 n).toNat - A180783 (n + 1)).toNat

end

end A180824.P10150991853652330016

namespace A180824

/-- `A025581(A000124(A028242(n))-A180783(n+1))` -/
def P10150991853652330016.Spec : Prop :=
  ∀ n, P10150991853652330016.a n = A180824 (n + 1)

end A180824

/-! ## A180824.P17006093668723034669

`A180783(1+n)-A107286(A151896(n))`
-/

namespace A180824.P17006093668723034669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180783 (1 + n) - A107286 (A151896 n).toNat

end

end A180824.P17006093668723034669

namespace A180824

/-- `A180783(1+n)-A107286(A151896(n))` -/
def P17006093668723034669.Spec : Prop :=
  ∀ n, P17006093668723034669.a n = A180824 (n + 1)

end A180824

/-! ## A180824.P17814435944524980144

`A180783(n+1)-A053616(A034856(n+1))`
-/

namespace A180824.P17814435944524980144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180783 (n + 1) - A053616 (A034856 (n + 1)).toNat

end

end A180824.P17814435944524980144

namespace A180824

/-- `A180783(n+1)-A053616(A034856(n+1))` -/
def P17814435944524980144.Spec : Prop :=
  ∀ n, P17814435944524980144.a n = A180824 (n + 1)

end A180824

/-! ## A180824.P5725873588085872247

`A180783(n+1)-A130130(n²)`
-/

namespace A180824.P5725873588085872247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180783 (n + 1) - A130130 (n ^ 2)

end

end A180824.P5725873588085872247

namespace A180824

/-- `A180783(n+1)-A130130(n²)` -/
def P5725873588085872247.Spec : Prop :=
  ∀ n, P5725873588085872247.a n = A180824 (n + 1)

end A180824

/-! ## A180824.P7673133201629842514

`A180834(∑[n+1])`
-/

namespace A180824.P7673133201629842514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180824.P7673133201629842514

namespace A180824

/-- `A180834(∑[n+1])` -/
def P7673133201629842514.Spec : Prop :=
  ∀ n, P7673133201629842514.a n = A180824 (n + 1)

end A180824

/-!
# A180825: Number of distinct solutions of sum{i=1..2}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180825, there is no canonical definition to state claims against.
-/

/-! ## A180825.P13978215803405141733

`A180834(∑[n+2])`
-/

namespace A180825.P13978215803405141733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180825.P13978215803405141733

/-!
# A180826: Number of distinct solutions of sum{i=1..3}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180826, there is no canonical definition to state claims against.
-/

/-! ## A180826.P10254185744618490218

`A180834(∑[n+3]+1)`
-/

namespace A180826.P10254185744618490218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A180826.P10254185744618490218

/-!
# A180827: Number of distinct solutions of sum{i=1..4}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180827, there is no canonical definition to state claims against.
-/

/-! ## A180827.P8191123999140570133

`A180834(∑[n+4]+3)`
-/

namespace A180827.P8191123999140570133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A180827.P8191123999140570133

/-! ## A180827.P1031511912204954825

`A332067(A214201(n))`
-/

namespace A180827.P1031511912204954825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332067 (A214201 n).toNat

end

end A180827.P1031511912204954825

/-! ## A180827.P11979273294727723579

`A322795(A117641(n+1))`
-/

namespace A180827.P11979273294727723579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322795 (A117641 (n + 1)).toNat

end

end A180827.P11979273294727723579

/-!
# A180828: Number of distinct solutions of sum{i=1..5}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180828, there is no canonical definition to state claims against.
-/

/-! ## A180828.P4342503856583132522

`A180834(A046691(n+3))`
-/

namespace A180828.P4342503856583132522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (A046691 (n + 3)).toNat

end

end A180828.P4342503856583132522

/-! ## A180828.P17928284993953834656

`A294233(A067096(n+1))`
-/

namespace A180828.P17928284993953834656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294233 (A067096 (n + 1)).toNat

end

end A180828.P17928284993953834656

/-!
# A180829: Number of distinct solutions of sum{i=1..6}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180829, there is no canonical definition to state claims against.
-/

/-! ## A180829.P3576659247444163853

`A180834(A052905(n+3))`
-/

namespace A180829.P3576659247444163853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (A052905 (n + 3)).toNat

end

end A180829.P3576659247444163853

/-!
# A180830: Number of distinct solutions of sum{i=1..7}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180830, there is no canonical definition to state claims against.
-/

/-! ## A180830.P17631487133731461596

`A180834(A055999(n+4))`
-/

namespace A180830.P17631487133731461596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (A055999 (n + 4)).toNat

end

end A180830.P17631487133731461596

/-!
# A180831: Number of distinct solutions of sum{i=1..8}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180831, there is no canonical definition to state claims against.
-/

/-! ## A180831.P11152043008286823354

`A180834(A052905(n+5)-2)`
-/

namespace A180831.P11152043008286823354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (A052905 (n + 5) - 2).toNat

end

end A180831.P11152043008286823354

/-! ## A180831.P2537346811751937895

`A298482(C(2*n+1, 8))`
-/

namespace A180831.P2537346811751937895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298482 (Nat.choose (2 * n + 1) 8)

end

end A180831.P2537346811751937895

/-!
# A180832: Number of distinct solutions of sum{i=1..9}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180832, there is no canonical definition to state claims against.
-/

/-! ## A180832.P17473715779866510642

`A180834(A155212(n+5))`
-/

namespace A180832.P17473715779866510642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (A155212 (n + 5)).toNat

end

end A180832.P17473715779866510642

/-! ## A180832.P9926281242308540146

`A036871(A148660(n))`
-/

namespace A180832.P9926281242308540146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036871 (A148660 n).toNat

end

end A180832.P9926281242308540146

/-!
# A180833: Number of distinct solutions of sum{i=1..10}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180833, there is no canonical definition to state claims against.
-/

/-! ## A180833.P1902568609348690405

`A180834(A056000(n+6)+1)`
-/

namespace A180833.P1902568609348690405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180834 (A056000 (n + 6) + 1).toNat

end

end A180833.P1902568609348690405

/-! ## A180833.P474378871040242438

`filter[A137191(n+2), A011749(#)]`
-/

namespace A180833.P474378871040242438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137191 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011749 (f1 j).toNat = 1) n)

end

end A180833.P474378871040242438

/-!
# A180834: T(n,k)=number of distinct solutions of sum{i=1..k}(x(2i-1)*x(2i)) = 1 (mod n), with x() only in 2..n-2.

The programs for A180834, there is no canonical definition to state claims against.
-/

/-! ## A180834.P483882491581607446

`A005539(n+1)%A193517(n+1)`
-/

namespace A180834.P483882491581607446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005539 (n + 1)) (A193517 (n + 1))

end

end A180834.P483882491581607446

/-! ## A180834.P5611693182694417590

`A323642(n+1)%A193517(n+1)`
-/

namespace A180834.P5611693182694417590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A323642 (n + 1)) (A193517 (n + 1))

end

end A180834.P5611693182694417590

/-! ## A180834.P7177512453573689765

`and(A046809(n+1), A356995(n+3))`
-/

namespace A180834.P7177512453573689765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A046809 (n + 1)) (A356995 (n + 3))

end

end A180834.P7177512453573689765

/-! ## A180834.P6370928994034166228

`A328577(n)%A106478(A106442(n))`
-/

namespace A180834.P6370928994034166228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328577 n) (A106478 (A106442 n).toNat)

end

end A180834.P6370928994034166228

/-! ## A180834.P18155877036805106718

`A330936(A082049(n+2))`
-/

namespace A180834.P18155877036805106718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330936 (A082049 (n + 2)).toNat

end

end A180834.P18155877036805106718

/-!
# A180835: T(n,k) = number of n-bit binary numbers with every initial substring not divisible by k.

The programs for A180835, there is no canonical definition to state claims against.
-/

/-! ## A180835.P9854992084348490002

`A325678(A277504(n))%A325682(n+1)`
-/

namespace A180835.P9854992084348490002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325678 (A277504 n).toNat) (A325682 (n + 1))

end

end A180835.P9854992084348490002

/-! ## A180835.P4177477892071092125

`∑{p}[A109974(n), A093655(#)]`
-/

namespace A180835.P4177477892071092125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109974 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A093655 p

end

end A180835.P4177477892071092125

/-! ## A180835.P8236986879533913048

`A326702(A331436(n)%((n+1)*3^n))`
-/

namespace A180835.P8236986879533913048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326702 (Int.tmod (A331436 n) ((n + 1) * 3 ^ n : ℤ)).toNat

end

end A180835.P8236986879533913048

/-! ## A180835.P4786639613164962735

`A004216(A000292(A093560(n)))`
-/

namespace A180835.P4786639613164962735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A000292 (A093560 n).toNat).toNat

end

end A180835.P4786639613164962735

/-! ## A180835.P9936770607162041176

`A326702(A210472(n))`
-/

namespace A180835.P9936770607162041176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326702 (A210472 n).toNat

end

end A180835.P9936770607162041176

/-!
# A180836: Number of nX2 arrays containing 2 indistinguishable copies of 1..n with rows and columns in lexicographically strictly increasing order.

The programs for A180836, there is no canonical definition to state claims against.
-/

/-! ## A180836.P818024799644636584

`A180839(∑[2+n])`
-/

namespace A180836.P818024799644636584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180839 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180836.P818024799644636584

/-!
# A180837: Number of nX3 arrays containing 3 indistinguishable copies of 1..n with rows and columns in lexicographically strictly increasing order.

The programs for A180837, there is no canonical definition to state claims against.
-/

/-! ## A180837.P11969837087805789691

`A180839(∑[n+3]+1)`
-/

namespace A180837.P11969837087805789691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180839 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A180837.P11969837087805789691

/-!
# A180838: Number of nX4 arrays containing 4 indistinguishable copies of 1..n with rows and columns in lexicographically strictly increasing order.

The programs for A180838, there is no canonical definition to state claims against.
-/

/-! ## A180838.P12174371915188917212

`A180839(A141214(n+1))`
-/

namespace A180838.P12174371915188917212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180839 (A141214 (n + 1)).toNat

end

end A180838.P12174371915188917212

/-!
# A180839: T(n,k) = number of n X k arrays containing k indistinguishable copies of 1..n with rows and columns in lexicographically strictly increasing order.

The programs for A180839, there is no canonical definition to state claims against.
-/

/-! ## A180839.P12607055795395254104

`A201162(A395141(n))`
-/

namespace A180839.P12607055795395254104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201162 (A395141 n).toNat

end

end A180839.P12607055795395254104

/-! ## A180839.P429089348781195093

`A284189(A360439(n))`
-/

namespace A180839.P429089348781195093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284189 (A360439 n).toNat

end

end A180839.P429089348781195093

/-! ## A180839.P12765031581287907436

`A001055(A316623(n)²)`
-/

namespace A180839.P12765031581287907436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (A316623 n ^ 2).toNat

end

end A180839.P12765031581287907436

/-! ## A180839.P3309217178419600852

`A342513(A293012(n)²)`
-/

namespace A180839.P3309217178419600852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342513 (A293012 n ^ 2).toNat

end

end A180839.P3309217178419600852

/-! ## A180839.P8542204887374578663

`A275485(A181985(n+1))`
-/

namespace A180839.P8542204887374578663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275485 (A181985 (n + 1)).toNat

end

end A180839.P8542204887374578663

/-!
# A180840: Number of nX2 arrays containing 2 indistinguishable copies of 1..n with lexicographical ordering of rows strictly increasing and columns strictly decreasing.

The programs for A180840, there is no canonical definition to state claims against.
-/

/-! ## A180840.P17697900482931635157

`A180843(∑[n+2])`
-/

namespace A180840.P17697900482931635157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180843 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180840.P17697900482931635157

/-! ## A180840.P1083350574927730015

`xor(A028310(n²), A051218(A116723(n)))`
-/

namespace A180840.P1083350574927730015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A028310 (n ^ 2)) (A051218 (A116723 n).toNat)

end

end A180840.P1083350574927730015

/-!
# A180841: Number of nX3 arrays containing 3 indistinguishable copies of 1..n with lexicographical ordering of rows strictly increasing and columns strictly decreasing.

The programs for A180841, there is no canonical definition to state claims against.
-/

/-! ## A180841.P11327909924187757387

`A180843(∑[n+3]+1)`
-/

namespace A180841.P11327909924187757387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180843 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A180841.P11327909924187757387

/-!
# A180842: Number of n X 4 arrays containing 4 indistinguishable copies of 1..n with lexicographical ordering of rows strictly increasing and columns strictly decreasing.

The programs for A180842, there is no canonical definition to state claims against.
-/

/-! ## A180842.P7664218455144886461

`A180843(A141214(n+1))`
-/

namespace A180842.P7664218455144886461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180843 (A141214 (n + 1)).toNat

end

end A180842.P7664218455144886461

/-!
# A180844: a(n) = (27^n - 2^n)/25.

The programs for A180844, the canonical program `A180844.P12562999779154666058` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180844 has offset 0).

The definition of A180844 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A180844.anchor (n : ℕ) : (A180844 n : ℚ) = ((27 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 25` in `Proof.A180.A180844`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180844.P10290637509285343504

`ogf(x/(1-29x+54x^2))`
-/

namespace A180844.P10290637509285343504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -29, 54] n

end

end A180844.P10290637509285343504

namespace A180844

/-- `ogf(x/(1-29x+54x^2))` -/
def P10290637509285343504.Spec : Prop :=
  ∀ n, P10290637509285343504.a n = A180844 n

end A180844

/-! ## A180844.P12562999779154666058

`(27^n-2^n)/25`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180844

/-- `(27^n-2^n)/25` -/
def P12562999779154666058.Spec : Prop :=
  ∀ n, P12562999779154666058.a n = (A180844 n : ℚ)

end A180844

/-! ## A180844.P15890074459246314766

`29*a(n-1)-54*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A180844.P15890074459246314766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  29 * a (n - 1) - 54 * a (n - 2)

end

end A180844.P15890074459246314766

namespace A180844

/-- `29*a(n-1)-54*a(n-2)` -/
def P15890074459246314766.Spec : Prop :=
  ∀ n, P15890074459246314766.a n = A180844 n

end A180844

/-! ## A180844.P11362731686023080916

`A011782(n)+27*a(n-1)` with `a(0)=0`
-/

namespace A180844.P11362731686023080916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A011782 n + 27 * a (n - 1)

end

end A180844.P11362731686023080916

namespace A180844

/-- `A011782(n)+27*a(n-1)` -/
def P11362731686023080916.Spec : Prop :=
  ∀ n, P11362731686023080916.a n = A180844 n

end A180844

/-! ## A180844.P17122639770312943541

`A131577(n)+27*a(n-1)` with `a(0)=0`
-/

namespace A180844.P17122639770312943541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A131577 n + 27 * a (n - 1)

end

end A180844.P17122639770312943541

namespace A180844

/-- `A131577(n)+27*a(n-1)` -/
def P17122639770312943541.Spec : Prop :=
  ∀ n, P17122639770312943541.a n = A180844 n

end A180844

/-! ## A180844.P11674585134997018716

`lcm(27, a(n-1))+A056469(n)-2` with `a(0)=0`
-/

namespace A180844.P11674585134997018716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Int.lcm 27 (a (n - 1)) : ℤ) + (A056469 n - 2)

end

end A180844.P11674585134997018716

namespace A180844

/-- `lcm(27, a(n-1))+A056469(n)-2` -/
def P11674585134997018716.Spec : Prop :=
  ∀ n, P11674585134997018716.a n = A180844 n

end A180844

/-!
# A180845: a(n) = (16^n-3^n)/13.

The programs for A180845, the canonical program `A180845.P7116731583293214989` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180845 has offset 0).

The definition of A180845 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A180845.anchor (n : ℕ) : (A180845 n : ℚ) = ((16 ^ n : ℤ) - (3 ^ n : ℤ) : ℚ) / 13` in `Proof.A180.A180845`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180845.P1785292290524743699

`ogf(x/(1-19x+48x^2))`
-/

namespace A180845.P1785292290524743699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -19, 48] n

end

end A180845.P1785292290524743699

namespace A180845

/-- `ogf(x/(1-19x+48x^2))` -/
def P1785292290524743699.Spec : Prop :=
  ∀ n, P1785292290524743699.a n = A180845 n

end A180845

/-! ## A180845.P7116731583293214989

`(16^n-3^n)/13`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180845

/-- `(16^n-3^n)/13` -/
def P7116731583293214989.Spec : Prop :=
  ∀ n, P7116731583293214989.a n = (A180845 n : ℚ)

end A180845

/-! ## A180845.P3894137138793349778

`lcm(3, a(n-1))+(4^(n-1))²` with `a(0)=0`
-/

namespace A180845.P3894137138793349778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (Int.lcm 3 (SequenceMachineLib.roundAway (a (n - 1))) : ℚ) + ((4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) ^ 2

end

end A180845.P3894137138793349778

namespace A180845

/-- `lcm(3, a(n-1))+(4^(n-1))²` -/
def P3894137138793349778.Spec : Prop :=
  ∀ n, P3894137138793349778.a n = (A180845 n : ℚ)

end A180845

/-! ## A180845.P12612558562920240039

`xor(3*a(n-1), (4^(n-1))²)` with `a(0)=0`
-/

namespace A180845.P12612558562920240039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor (3 * a (n - 1)) (SequenceMachineLib.roundAway (((4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) ^ 2))

end

end A180845.P12612558562920240039

namespace A180845

/-- `xor(3*a(n-1), (4^(n-1))²)` -/
def P12612558562920240039.Spec : Prop :=
  ∀ n, P12612558562920240039.a n = A180845 n

end A180845

/-! ## A180845.P254987955784091901

`or(3*a(n-1), A011782(n)²²)` with `a(0)=0`
-/

namespace A180845.P254987955784091901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.lor (3 * a (n - 1)) ((A011782 n ^ 2) ^ 2)

end

end A180845.P254987955784091901

namespace A180845

/-- `or(3*a(n-1), A011782(n)²²)` -/
def P254987955784091901.Spec : Prop :=
  ∀ n, P254987955784091901.a n = A180845 n

end A180845

/-! ## A180845.P2753807708399929667

`3^(n-1)+16*a(A118340(A000124(n)))` with `a(0)=0`
-/

namespace A180845.P2753807708399929667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 16 * a (A118340 (A000124 n).toNat).toNat

end

end A180845.P2753807708399929667

namespace A180845

/-- `3^(n-1)+16*a(A118340(A000124(n)))` -/
def P2753807708399929667.Spec : Prop :=
  ∀ n, P2753807708399929667.a n = (A180845 n : ℚ)

end A180845

/-!
# A180846: a(n) = (81^n - 2^n)/79.

The programs for A180846, the canonical program `A180846.P14736449293524579153` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180846 has offset 0).

The definition of A180846 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A180846.anchor (n : ℕ) : (A180846 n : ℚ) = ((81 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 79` in `Proof.A180.A180846`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180846.P8144800725114188511

`ogf(x/(1-83x+162x^2))`
-/

namespace A180846.P8144800725114188511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -83, 162] n

end

end A180846.P8144800725114188511

namespace A180846

/-- `ogf(x/(1-83x+162x^2))` -/
def P8144800725114188511.Spec : Prop :=
  ∀ n, P8144800725114188511.a n = A180846 n

end A180846

/-! ## A180846.P14736449293524579153

`(81^n-2^n)/79`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180846

/-- `(81^n-2^n)/79` -/
def P14736449293524579153.Spec : Prop :=
  ∀ n, P14736449293524579153.a n = (A180846 n : ℚ)

end A180846

/-!
# A180847: a(n) = (27^n-4^n)/23.

The programs for A180847, the canonical program `A180847.P1186816837319088258` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180847 has offset 0).

The definition of A180847 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(27^n-4^n)/23` (program `A180847.P353603589599050228`, by `A180847.P353603589599050228.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180847.P1352265990818992894

`ogf(x/(1-31x+108x^2))`
-/

namespace A180847.P1352265990818992894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -31, 108] n

end

end A180847.P1352265990818992894

namespace A180847

/-- `ogf(x/(1-31x+108x^2))` -/
def P1352265990818992894.Spec : Prop :=
  ∀ n, P1352265990818992894.a n = A180847 n

/-- Found by the tactic `generating_function`. -/
theorem P1352265990818992894.correct : P1352265990818992894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180847, Nat.add_sub_cancel, A180847.P1352265990818992894.a, A180847.P1186816837319088258.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A180847

/-! ## A180847.P1186816837319088258

`31*a(n-1)-108*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180847

/-- `31*a(n-1)-108*a(n-2)` -/
def P1186816837319088258.Spec : Prop :=
  ∀ n, P1186816837319088258.a n = A180847 n

theorem P1186816837319088258.correct : P1186816837319088258.Spec := by
  intro n
  simp only [A180847]

end A180847

/-! ## A180847.P353603589599050228

`(27^n-4^n)/23`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A180847.P353603589599050228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((27 ^ n : ℤ) - (4 ^ n : ℤ) : ℚ) / 23

end

end A180847.P353603589599050228

namespace A180847

/-- `(27^n-4^n)/23` -/
def P353603589599050228.Spec : Prop :=
  ∀ n, P353603589599050228.a n = (A180847 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P353603589599050228.correct : P353603589599050228.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A180847, Nat.add_sub_cancel, A180847.P353603589599050228.a, A180847.P1186816837319088258.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A180847, Nat.add_sub_cancel, A180847.P353603589599050228.a, A180847.P1186816837319088258.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A180847

/-! ## A180847.P10425153228445749769

`lcm(27, a(n-1))+A011782(n)²` with `a(0)=0`
-/

namespace A180847.P10425153228445749769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Int.lcm 27 (a (n - 1)) : ℤ) + A011782 n ^ 2

end

end A180847.P10425153228445749769

namespace A180847

/-- `lcm(27, a(n-1))+A011782(n)²` -/
def P10425153228445749769.Spec : Prop :=
  ∀ n, P10425153228445749769.a n = A180847 n

end A180847

/-!
# A180851: Sum of increasing powers of divisors: a(n) = Sum_{i=1..q} d(i)^i where d(1) < d(2) < ... < d(q) are the divisors of n.

The programs for A180851, there is no canonical definition to state claims against.
-/

/-! ## A180851.P8309424511176907890

`A389091(A037278(n+1))`
-/

namespace A180851.P8309424511176907890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389091 (A037278 (n + 1)).toNat

end

end A180851.P8309424511176907890

/-!
# A180853: Trajectory of 4 under map n->A006368(n).

The programs for A180853, the canonical program `A180853.P16226065177076148318` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180853 has offset 0).

The definition of A180853 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180853.P16226065177076148318

`a(n-5)` with `a(0)=4, a(1)=6, a(2)=9, a(3)=7, a(4)=5`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180853

/-- `a(n-5)` -/
def P16226065177076148318.Spec : Prop :=
  ∀ n, (P16226065177076148318.a n : ℤ) = A180853 n

theorem P16226065177076148318.correct : P16226065177076148318.Spec := by
  intro n
  simp only [A180853]

end A180853

/-!
# A180854: Square array read by antidiagonals: T(m,n) is the Wiener index of the lollipop graph L(m,n) (m>=1, n>=1). L(m,n) is the graph obtained by joining the complete graph K_m to the path graph P_n by an edge. The Wiener index of a connected graph is the sum of distances between all unordered pairs of vertices in the graph.

The programs for A180854, there is no canonical definition to state claims against.
-/

/-! ## A180854.P9043703168962150421

`A140765(n)+C(comp[∑[n]]-n, 2)`
-/

namespace A180854.P9043703168962150421
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140765 n + (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ)

end

end A180854.P9043703168962150421

/-! ## A180854.P4367400094994067936

`A140765(n)+A127739(n+1)`
-/

namespace A180854.P4367400094994067936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140765 n + A127739 (n + 1)

end

end A180854.P4367400094994067936

/-! ## A180854.P4748453677557762249

`A004736(n+1)+A140765(n)+n`
-/

namespace A180854.P4748453677557762249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + (A140765 n + (n : ℤ))

end

end A180854.P4748453677557762249

/-! ## A180854.P6672857034910968174

`n+1+A140765(n)+A025581(n)`
-/

namespace A180854.P6672857034910968174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A140765 n + A025581 n)

end

end A180854.P6672857034910968174

/-! ## A180854.P8307565818475858192

`A064801(n+1)+A140765(n)-n`
-/

namespace A180854.P8307565818475858192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064801 (n + 1) + (A140765 n - (n : ℤ))

end

end A180854.P8307565818475858192

/-! ## A180854.P17202272385986996893

`A140765(n)+∑[A066182(n+1)-n]`
-/

namespace A180854.P17202272385986996893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066182 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140765 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180854.P17202272385986996893

/-! ## A180854.P914097514879029313

`val(A036561(n), 2)+1+A140765(n)+n`
-/

namespace A180854.P914097514879029313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A036561 n).toNat 2 + 1 : ℤ) + (A140765 n + (n : ℤ))

end

end A180854.P914097514879029313

/-! ## A180854.P15706476973509781095

`A140765(n)+A025747(A003056(n))`
-/

namespace A180854.P15706476973509781095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140765 n + A025747 (A003056 n).toNat

end

end A180854.P15706476973509781095

/-! ## A180854.P7166516908225695561

`A140765(n)+A080036(A057944(n))`
-/

namespace A180854.P7166516908225695561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140765 n + A080036 (A057944 n).toNat

end

end A180854.P7166516908225695561

/-! ## A180854.P6635844733806608319

`A140765(n)+A000217(A002024(n+1))`
-/

namespace A180854.P6635844733806608319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140765 n + A000217 (A002024 (n + 1)).toNat

end

end A180854.P6635844733806608319

/-!
# A180857: Wiener index of the Moebius ladder M(n).

The programs for A180857, the canonical program `A180857.P17168249748716765138` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180857 has offset 1).

The definition of A180857 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180857.P17168249748716765138

`ogf((1+4x+8x^2-x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180857

/-- `ogf((1+4x+8x^2-x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P17168249748716765138.Spec : Prop :=
  ∀ n, P17168249748716765138.a n = A180857 (n + 1)

theorem P17168249748716765138.correct : P17168249748716765138.Spec := by
  intro n
  simp only [A180857, Nat.add_sub_cancel]

end A180857

/-! ## A180857.P16184489781271730420

`(1+n)*(∑[or(1, n)]+n)`
-/

namespace A180857.P16184489781271730420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A180857.P16184489781271730420

namespace A180857

/-- `(1+n)*(∑[or(1, n)]+n)` -/
def P16184489781271730420.Spec : Prop :=
  ∀ n, (P16184489781271730420.a n : ℤ) = A180857 (n + 1)

end A180857

/-! ## A180857.P5649066339085847125

`lcm(1+n, ∑[or(1, n)]+n)`
-/

namespace A180857.P5649066339085847125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + n) (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A180857.P5649066339085847125

namespace A180857

/-- `lcm(1+n, ∑[or(1, n)]+n)` -/
def P5649066339085847125.Spec : Prop :=
  ∀ n, (P5649066339085847125.a n : ℤ) = A180857 (n + 1)

end A180857

/-! ## A180857.P3228484592945303713

`(∑[gcd(2, n)+n]-1)*(n+1)`
-/

namespace A180857.P3228484592945303713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1) * (n + 1 : ℤ)

end

end A180857.P3228484592945303713

namespace A180857

/-- `(∑[gcd(2, n)+n]-1)*(n+1)` -/
def P3228484592945303713.Spec : Prop :=
  ∀ n, P3228484592945303713.a n = A180857 (n + 1)

end A180857

/-! ## A180857.P2678064135138551124

`(n+1)*(floor((n+2)²/2)-1)`
-/

namespace A180857.P2678064135138551124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (⌊((n + 2) ^ 2 : ℚ) / 2⌋ - 1)

end

end A180857.P2678064135138551124

namespace A180857

/-- `(n+1)*(floor((n+2)²/2)-1)` -/
def P2678064135138551124.Spec : Prop :=
  ∀ n, P2678064135138551124.a n = A180857 (n + 1)

end A180857

/-! ## A180857.P4898259436801014219

`lcm(n+1, floor((n+2)²/2)-1)`
-/

namespace A180857.P4898259436801014219
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (⌊((n + 2) ^ 2 : ℚ) / 2⌋ - 1)

end

end A180857.P4898259436801014219

namespace A180857

/-- `lcm(n+1, floor((n+2)²/2)-1)` -/
def P4898259436801014219.Spec : Prop :=
  ∀ n, (P4898259436801014219.a n : ℤ) = A180857 (n + 1)

end A180857

/-! ## A180857.P12042139493416142788

`gcd(n+1, ∑[n])+n*∑[n+2]`
-/

namespace A180857.P12042139493416142788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j) + n * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A180857.P12042139493416142788

namespace A180857

/-- `gcd(n+1, ∑[n])+n*∑[n+2]` -/
def P12042139493416142788.Spec : Prop :=
  ∀ n, (P12042139493416142788.a n : ℤ) = A180857 (n + 1)

end A180857

/-! ## A180857.P16341659198667431765

`(n+1)*∑[a(n-2)+2]` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A180857.P16341659198667431765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n f1 =>
  f1 (n - 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180857.P16341659198667431765

namespace A180857

/-- `(n+1)*∑[a(n-2)+2]` -/
def P16341659198667431765.Spec : Prop :=
  ∀ n, (P16341659198667431765.a n : ℤ) = A180857 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16341659198667431765.correct : P16341659198667431765.Spec := by
  sequence_tactic Tactics.keepers_merged [A180857] [A180857.P16341659198667431765.f1, A180857.P16341659198667431765.a, A180857.P17168249748716765138.a] []

end A180857

/-! ## A180857.P10846878416311817436

`∑[2*A014255(n)-1]`
-/

namespace A180857.P10846878416311817436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014255 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180857.P10846878416311817436

namespace A180857

/-- `∑[2*A014255(n)-1]` -/
def P10846878416311817436.Spec : Prop :=
  ∀ n, P10846878416311817436.a n = A180857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10846878416311817436.correct : P10846878416311817436.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180857, Nat.add_sub_cancel, A180857.P10846878416311817436.f1, A180857.P10846878416311817436.a, A180857.P17168249748716765138.a, A014255, A014255.P15943266351831581880.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 4, 8, 0, -1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 3] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A180857

/-! ## A180857.P7897103203774755908

`∑[A186424(n)+2*n]`
-/

namespace A180857.P7897103203774755908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186424 n + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180857.P7897103203774755908

namespace A180857

/-- `∑[A186424(n)+2*n]` -/
def P7897103203774755908.Spec : Prop :=
  ∀ n, P7897103203774755908.a n = A180857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7897103203774755908.correct : P7897103203774755908.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180857, Nat.add_sub_cancel, A180857.P7897103203774755908.f1, A180857.P7897103203774755908.a, A180857.P17168249748716765138.a, A186424, A186424.P2436616549515763155.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 4, 8, 0, -1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 6, 2, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A180857

/-! ## A180857.P1308254360410031319

`∑[∑[A178414(n+1)]+n]`
-/

namespace A180857.P1308254360410031319
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178414 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180857.P1308254360410031319

namespace A180857

/-- `∑[∑[A178414(n+1)]+n]` -/
def P1308254360410031319.Spec : Prop :=
  ∀ n, P1308254360410031319.a n = A180857 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1308254360410031319.correct : P1308254360410031319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180857] [A180857.P1308254360410031319.f2, A180857.P1308254360410031319.f1, A180857.P1308254360410031319.a, A180857.P17168249748716765138.a] [A178414, A178414.P4340814171544190004.a]

end A180857

/-! ## A180857.P6788039625853988412

`A317614(n+1)+∑[2*n]`
-/

namespace A180857.P6788039625853988412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317614 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A180857.P6788039625853988412

namespace A180857

/-- `A317614(n+1)+∑[2*n]` -/
def P6788039625853988412.Spec : Prop :=
  ∀ n, P6788039625853988412.a n = A180857 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6788039625853988412.correct : P6788039625853988412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180857] [A180857.P6788039625853988412.f1, A180857.P6788039625853988412.a, A180857.P17168249748716765138.a] [A317614, A317614.P13895256107807707819.a]

end A180857

/-! ## A180857.P12371425581824572034

`2*A128624(n+1)-(n+1)`
-/

namespace A180857.P12371425581824572034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A128624 (n + 1) - (n + 1 : ℤ)

end

end A180857.P12371425581824572034

namespace A180857

/-- `2*A128624(n+1)-(n+1)` -/
def P12371425581824572034.Spec : Prop :=
  ∀ n, P12371425581824572034.a n = A180857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12371425581824572034.correct : P12371425581824572034.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180857, Nat.add_sub_cancel, A180857.P12371425581824572034.a, A180857.P17168249748716765138.a, A128624, A128624.P17444207516868399257.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 4, 8, 0, -1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 3] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A180857

/-! ## A180857.P10123513715063718262

`(n+1)^3-A323724(n+1)`
-/

namespace A180857.P10123513715063718262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℤ) - A323724 (n + 1)

end

end A180857.P10123513715063718262

namespace A180857

/-- `(n+1)^3-A323724(n+1)` -/
def P10123513715063718262.Spec : Prop :=
  ∀ n, P10123513715063718262.a n = A180857 (n + 1)

end A180857

/-! ## A180857.P8598464024859193623

`A246697(n)+A035608(n)`
-/

namespace A180857.P8598464024859193623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246697 n + A035608 n

end

end A180857.P8598464024859193623

namespace A180857

/-- `A246697(n)+A035608(n)` -/
def P8598464024859193623.Spec : Prop :=
  ∀ n, P8598464024859193623.a n = A180857 (n + 1)

end A180857

/-! ## A180857.P10797066629139011017

`A055232(n)+A001082(n+1)`
-/

namespace A180857.P10797066629139011017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055232 n + A001082 (n + 1)

end

end A180857.P10797066629139011017

namespace A180857

/-- `A055232(n)+A001082(n+1)` -/
def P10797066629139011017.Spec : Prop :=
  ∀ n, P10797066629139011017.a n = A180857 (n + 1)

end A180857

/-! ## A180857.P7239519262629741132

`A178946(n+1)+A006503(n)`
-/

namespace A180857.P7239519262629741132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178946 (n + 1) + A006503 n

end

end A180857.P7239519262629741132

namespace A180857

/-- `A178946(n+1)+A006503(n)` -/
def P7239519262629741132.Spec : Prop :=
  ∀ n, P7239519262629741132.a n = A180857 (n + 1)

end A180857

/-! ## A180857.P5256500578382698183

`A238411(n+1)+A212975(n)`
-/

namespace A180857.P5256500578382698183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238411 (n + 1) + A212975 n

end

end A180857.P5256500578382698183

namespace A180857

/-- `A238411(n+1)+A212975(n)` -/
def P5256500578382698183.Spec : Prop :=
  ∀ n, P5256500578382698183.a n = A180857 (n + 1)

end A180857

/-! ## A180857.P5349764339288429443

`A032438(n)+A055232(n)+n`
-/

namespace A180857.P5349764339288429443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032438 n + (A055232 n + (n : ℤ))

end

end A180857.P5349764339288429443

namespace A180857

/-- `A032438(n)+A055232(n)+n` -/
def P5349764339288429443.Spec : Prop :=
  ∀ n, P5349764339288429443.a n = A180857 (n + 1)

end A180857

/-! ## A180857.P9160205115775864574

`A093005(n+1)+A077414(n+1)`
-/

namespace A180857.P9160205115775864574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093005 (n + 1) + A077414 (n + 1)

end

end A180857.P9160205115775864574

namespace A180857

/-- `A093005(n+1)+A077414(n+1)` -/
def P9160205115775864574.Spec : Prop :=
  ∀ n, P9160205115775864574.a n = A180857 (n + 1)

end A180857

/-!
# A180858: Square array read by antidiagonals: T(p,n) is the Wiener index of the fan graph F(p,n) (p>=1, n>=1). F(p,n) is the graph obtained by placing an edge between each node of the empty graph on p nodes and each node of the path graph on n nodes.

The programs for A180858, the canonical program `A180858.P13372473805184083103` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180858 has offset 1).

The definition of A180858 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180858.P11403106593148237410

`col(n)²-col(n)*(row(n)+1)+(row(n)+1)²`
-/

namespace A180858.P11403106593148237410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n ^ 2 : ℤ) - (SequenceMachineLib.triCol n * (SequenceMachineLib.triRow n + 1) : ℤ) + ((SequenceMachineLib.triRow n + 1) ^ 2 : ℤ)

end

end A180858.P11403106593148237410

namespace A180858

/-- `col(n)²-col(n)*(row(n)+1)+(row(n)+1)²` -/
def P11403106593148237410.Spec : Prop :=
  ∀ n, P11403106593148237410.a n = A180858 (n + 1)

end A180858

/-! ## A180858.P13372473805184083103

`∑[2*n-round(sqrt(2*n))²]+∑[char[∑[n]]]²-n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180858

/-- `∑[2*n-round(sqrt(2*n))²]+∑[char[∑[n]]]²-n` -/
def P13372473805184083103.Spec : Prop :=
  ∀ n, P13372473805184083103.a n = A180858 (n + 1)

theorem P13372473805184083103.correct : P13372473805184083103.Spec := by
  intro n
  simp only [A180858, Nat.add_sub_cancel]

end A180858

/-! ## A180858.P17983310900908098971

`A073254(comp[∑[n-1]])`
-/

namespace A180858.P17983310900908098971
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073254 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A180858.P17983310900908098971

namespace A180858

/-- `A073254(comp[∑[n-1]])` -/
def P17983310900908098971.Spec : Prop :=
  ∀ n, P17983310900908098971.a n = A180858 (n + 1)

end A180858

/-! ## A180858.P12874160666606891111

`A215630(∑[char[∑[n]]]²-n)`
-/

namespace A180858.P12874160666606891111
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215630 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A180858.P12874160666606891111

namespace A180858

/-- `A215630(∑[char[∑[n]]]²-n)` -/
def P12874160666606891111.Spec : Prop :=
  ∀ n, P12874160666606891111.a n = A180858 (n + 1)

end A180858

/-!
# A180859: Square array read by antidiagonals: T(m,n) is the Wiener index of the windmill graph D(m,n) obtained by taking n copies of the complete graph K_m with a vertex in common (i.e., a bouquet of n pieces of K_m graphs; m>=2, n>=1).

The programs for A180859, there is no canonical definition to state claims against.
-/

/-! ## A180859.P3635132021261892847

`A095729(1+n)+A049207(n)`
-/

namespace A180859.P3635132021261892847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095729 (1 + n) + A049207 n

end

end A180859.P3635132021261892847

/-! ## A180859.P14281570153268870629

`A002378(A003991(n+1))-A104633(n+1)`
-/

namespace A180859.P14281570153268870629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (A003991 (n + 1)).toNat - A104633 (n + 1)

end

end A180859.P14281570153268870629

/-! ## A180859.P7354152625972491923

`A003991(n+1)²-A062707(A014132(n+1))`
-/

namespace A180859.P7354152625972491923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) ^ 2 - A062707 (A014132 (n + 1)).toNat

end

end A180859.P7354152625972491923

/-! ## A180859.P5742731641592943392

`A000037(A003991(n+1)²)-A104633(n+1)`
-/

namespace A180859.P5742731641592943392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (A003991 (n + 1) ^ 2).toNat - A104633 (n + 1)

end

end A180859.P5742731641592943392

/-!
# A180861: Wiener index of the n-pan graph.

The programs for A180861, the canonical program `A180861.P13785153694488419393` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180861 has offset 1).

The definition of A180861 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180861.P13785153694488419393

`ogf((1+2x-x^2+x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180861

/-- `ogf((1+2x-x^2+x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P13785153694488419393.Spec : Prop :=
  ∀ n, P13785153694488419393.a n = A180861 (n + 1)

theorem P13785153694488419393.correct : P13785153694488419393.Spec := by
  intro n
  simp only [A180861, Nat.add_sub_cancel]

end A180861

/-! ## A180861.P9784660483907195451

`∑[∑[lcm(2, n+2)/2]-n]`
-/

namespace A180861.P9784660483907195451
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (n + 2) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P9784660483907195451

namespace A180861

/-- `∑[∑[lcm(2, n+2)/2]-n]` -/
def P9784660483907195451.Spec : Prop :=
  ∀ n, P9784660483907195451.a n = (A180861 (n + 1) : ℚ)

end A180861

/-! ## A180861.P12820716190670329029

`∑[∑[(n+2)/gcd(2, n)]-n]`
-/

namespace A180861.P12820716190670329029
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Nat.gcd 2 n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P12820716190670329029

namespace A180861

/-- `∑[∑[(n+2)/gcd(2, n)]-n]` -/
def P12820716190670329029.Spec : Prop :=
  ∀ n, P12820716190670329029.a n = (A180861 (n + 1) : ℚ)

end A180861

/-! ## A180861.P13791177340759303374

`∑[∑[∑[n+2]%(n+2)]+1]`
-/

namespace A180861.P13791177340759303374
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) % (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P13791177340759303374

namespace A180861

/-- `∑[∑[∑[n+2]%(n+2)]+1]` -/
def P13791177340759303374.Spec : Prop :=
  ∀ n, (P13791177340759303374.a n : ℤ) = A180861 (n + 1)

end A180861

/-! ## A180861.P165712976588684718

`∑[∑[gcd(n+2, ∑[n+1])]-n]`
-/

namespace A180861.P165712976588684718
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 2) (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P165712976588684718

namespace A180861

/-- `∑[∑[gcd(n+2, ∑[n+1])]-n]` -/
def P165712976588684718.Spec : Prop :=
  ∀ n, P165712976588684718.a n = A180861 (n + 1)

end A180861

/-! ## A180861.P3151083308829561430

`∑[a(n-2)+ceil(3*n/2)]` with `a(0)=1, a(1)=3`
-/

namespace A180861.P3151083308829561430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 2) + ⌈3 * ((n : ℚ) / 2)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P3151083308829561430

namespace A180861

/-- `∑[a(n-2)+ceil(3*n/2)]` -/
def P3151083308829561430.Spec : Prop :=
  ∀ n, P3151083308829561430.a n = A180861 (n + 1)

end A180861

/-! ## A180861.P2949444597331025269

`∑[∑[∑[n+1]/a(n-1)]-n]` with `a(0)=1`
-/

namespace A180861.P2949444597331025269
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℚ) / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P2949444597331025269

namespace A180861

/-- `∑[∑[∑[n+1]/a(n-1)]-n]` -/
def P2949444597331025269.Spec : Prop :=
  ∀ n, P2949444597331025269.a n = (A180861 (n + 1) : ℚ)

end A180861

/-! ## A180861.P12077839774142314039

`∑[∑[A145051(n+1)]-n]`
-/

namespace A180861.P12077839774142314039
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145051 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P12077839774142314039

namespace A180861

/-- `∑[∑[A145051(n+1)]-n]` -/
def P12077839774142314039.Spec : Prop :=
  ∀ n, P12077839774142314039.a n = A180861 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12077839774142314039.correct : P12077839774142314039.Spec := by
  sequence_tactic Tactics.window7_closers_references [A180861] [A180861.P12077839774142314039.f2, A180861.P12077839774142314039.f1, A180861.P12077839774142314039.a, A180861.P13785153694488419393.a] [A145051, A145051.P9897658964892846846.a]

end A180861

/-! ## A180861.P12129837162411739593

`∑[∑[A339913(2*(n+1))]-n]`
-/

namespace A180861.P12129837162411739593
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339913 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P12129837162411739593

namespace A180861

/-- `∑[∑[A339913(2*(n+1))]-n]` -/
def P12129837162411739593.Spec : Prop :=
  ∀ n, P12129837162411739593.a n = A180861 (n + 1)

end A180861

/-! ## A180861.P14638530902722574067

`A111710(n+1)+A034828(n)`
-/

namespace A180861.P14638530902722574067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111710 (n + 1) + A034828 n

end

end A180861.P14638530902722574067

namespace A180861

/-- `A111710(n+1)+A034828(n)` -/
def P14638530902722574067.Spec : Prop :=
  ∀ n, P14638530902722574067.a n = A180861 (n + 1)

end A180861

/-! ## A180861.P10163932548562380245

`A175287(n)+A003453(n+5)`
-/

namespace A180861.P10163932548562380245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175287 n + A003453 (n + 5)

end

end A180861.P10163932548562380245

namespace A180861

/-- `A175287(n)+A003453(n+5)` -/
def P10163932548562380245.Spec : Prop :=
  ∀ n, P10163932548562380245.a n = A180861 (n + 1)

end A180861

/-! ## A180861.P12836065139129332550

`∑[A000035(n)+∑[A029579(n)]]`
-/

namespace A180861.P12836065139129332550
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P12836065139129332550

namespace A180861

/-- `∑[A000035(n)+∑[A029579(n)]]` -/
def P12836065139129332550.Spec : Prop :=
  ∀ n, P12836065139129332550.a n = A180861 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12836065139129332550.correct : P12836065139129332550.Spec := by
  sequence_tactic Tactics.window7_closers_references [A180861] [A180861.P12836065139129332550.f2, A180861.P12836065139129332550.f1, A180861.P12836065139129332550.a, A180861.P13785153694488419393.a] [A000035, A000035.P2023072528413494694.a, A029579, A029579.P18035164306793945485.a]

end A180861

/-! ## A180861.P4515618071192695147

`A006918(n)+∑[∑[A065033(n)]]`
-/

namespace A180861.P4515618071192695147
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P4515618071192695147

namespace A180861

/-- `A006918(n)+∑[∑[A065033(n)]]` -/
def P4515618071192695147.Spec : Prop :=
  ∀ n, P4515618071192695147.a n = A180861 (n + 1)

end A180861

/-! ## A180861.P215392353820064974

`∑[A008619(n+1)+A001318(n)]`
-/

namespace A180861.P215392353820064974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (n + 1) + A001318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P215392353820064974

namespace A180861

/-- `∑[A008619(n+1)+A001318(n)]` -/
def P215392353820064974.Spec : Prop :=
  ∀ n, P215392353820064974.a n = A180861 (n + 1)

end A180861

/-! ## A180861.P4391288328827706233

`A211379(n+3)+A034856(n+1)`
-/

namespace A180861.P4391288328827706233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211379 (n + 3) + A034856 (n + 1)

end

end A180861.P4391288328827706233

namespace A180861

/-- `A211379(n+3)+A034856(n+1)` -/
def P4391288328827706233.Spec : Prop :=
  ∀ n, P4391288328827706233.a n = A180861 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4391288328827706233.correct : P4391288328827706233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180861] [A180861.P4391288328827706233.a, A180861.P13785153694488419393.a] [A034856, A034856.P1676305901281367657.a, A211379, A211379.P867255150479231691.a]

end A180861

/-! ## A180861.P16371735190008731129

`A006578(n+1)+A111384(n+1)-A002620(n)`
-/

namespace A180861.P16371735190008731129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006578 (n + 1) + (A111384 (n + 1) - A002620 n)

end

end A180861.P16371735190008731129

namespace A180861

/-- `A006578(n+1)+A111384(n+1)-A002620(n)` -/
def P16371735190008731129.Spec : Prop :=
  ∀ n, P16371735190008731129.a n = A180861 (n + 1)

end A180861

/-! ## A180861.P8409841837004581461

`∑[A211539(n+1)+1]`
-/

namespace A180861.P8409841837004581461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211539 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P8409841837004581461

namespace A180861

/-- `∑[A211539(n+1)+1]` -/
def P8409841837004581461.Spec : Prop :=
  ∀ n, P8409841837004581461.a n = A180861 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8409841837004581461.correct : P8409841837004581461.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180861, Nat.add_sub_cancel, A180861.P8409841837004581461.f1, A180861.P8409841837004581461.a, A180861.P13785153694488419393.a, A211539, A211539.P10983255820154818639.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, -1, 0, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A180861

/-! ## A180861.P4905643449459923460

`∑[A144065(n+1)-n]`
-/

namespace A180861.P4905643449459923460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144065 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P4905643449459923460

namespace A180861

/-- `∑[A144065(n+1)-n]` -/
def P4905643449459923460.Spec : Prop :=
  ∀ n, P4905643449459923460.a n = A180861 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4905643449459923460.correct : P4905643449459923460.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180861, Nat.add_sub_cancel, A180861.P4905643449459923460.f1, A180861.P4905643449459923460.a, A180861.P13785153694488419393.a, A144065, A144065.P6303385319579030473.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 2, -1, 0, 1] [1, -2, -1, 4, -1, -2, 1] [1, 0, -3, 0, 3, 0, -1] [1, -2, -4, 10, 5, -20, 0, 20, -5, -10, 4, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 9 < m + 11 by omega, show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, show m + 11 - 6 = m + 5 by omega, show m + 5 < m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 10 < m + 12 by omega, show m + 12 - 4 = m + 8 by omega, show m + 8 < m + 12 by omega, show m + 12 - 6 = m + 6 by omega, show m + 6 < m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 11 < m + 13 by omega, show m + 13 - 4 = m + 9 by omega, show m + 9 < m + 13 by omega, show m + 13 - 6 = m + 7 by omega, show m + 7 < m + 13 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A180861

/-! ## A180861.P4597224539563298626

`(A005998(n+2)+n)/2`
-/

namespace A180861.P4597224539563298626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005998 (n + 2) + (n : ℤ) : ℚ) / 2

end

end A180861.P4597224539563298626

namespace A180861

/-- `(A005998(n+2)+n)/2` -/
def P4597224539563298626.Spec : Prop :=
  ∀ n, P4597224539563298626.a n = (A180861 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4597224539563298626.correct : P4597224539563298626.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180861, Nat.add_sub_cancel, A180861.P4597224539563298626.a, A180861.P13785153694488419393.a, A005998, A005998.P12361180667225621513.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, -1, 0, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 2, 2, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A180861

/-! ## A180861.P10073128737675318300

`∑[∑[A065423(n+2)]+1]`
-/

namespace A180861.P10073128737675318300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065423 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180861.P10073128737675318300

namespace A180861

/-- `∑[∑[A065423(n+2)]+1]` -/
def P10073128737675318300.Spec : Prop :=
  ∀ n, P10073128737675318300.a n = A180861 (n + 1)

end A180861

/-!
# A180862: Square array read by antidiagonals: T(m,n) is the Wiener index of the flower graph F(m,n) (m>=2, n>=1). F(m,n) is the graph obtained by joining with an edge a node in the star graph on m nodes to an end-node of the path graph P_n. The Wiener index of a connected graph is the sum of distances between all unordered pairs of vertices in the graph.

The programs for A180862, there is no canonical definition to state claims against.
-/

/-! ## A180862.P6007383588407012491

`A140765(n)+(n-comp[∑[n]])²`
-/

namespace A180862.P6007383588407012491
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140765 n + ((n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)) ^ 2

end

end A180862.P6007383588407012491

/-! ## A180862.P1255205532099407690

`A140978(1+n)+A140765(n)`
-/

namespace A180862.P1255205532099407690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140978 (1 + n) + A140765 n

end

end A180862.P1255205532099407690

/-! ## A180862.P14579974710976654861

`A180854(1+n)+A025747(∑[A010054(n)])`
-/

namespace A180862.P14579974710976654861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180854 (1 + n) + A025747 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A180862.P14579974710976654861

/-! ## A180862.P17407936957690407596

`A180854(n+1)+A025747(A002024(n+1))`
-/

namespace A180862.P17407936957690407596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180854 (n + 1) + A025747 (A002024 (n + 1)).toNat

end

end A180862.P17407936957690407596

/-! ## A180862.P2904707728307472136

`A180854(n+1)+A127739(A080036(n+1))`
-/

namespace A180862.P2904707728307472136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180854 (n + 1) + A127739 (A080036 (n + 1)).toNat

end

end A180862.P2904707728307472136

/-! ## A180862.P7560300358543210020

`A180854(n+1)+A000217(A003057(n+2))`
-/

namespace A180862.P7560300358543210020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180854 (n + 1) + A000217 (A003057 (n + 2)).toNat

end

end A180862.P7560300358543210020

/-! ## A180862.P14888846802512975188

`A180854(n+1)+A000217(A002024(n+1)+1)`
-/

namespace A180862.P14888846802512975188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180854 (n + 1) + A000217 (A002024 (n + 1) + 1).toNat

end

end A180862.P14888846802512975188

/-! ## A180862.P1987946628559059886

`A180854(n+1)+A127739(A127739(n+1)+1)`
-/

namespace A180862.P1987946628559059886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180854 (n + 1) + A127739 (A127739 (n + 1) + 1).toNat

end

end A180862.P1987946628559059886

/-!
# A180863: a(n) = n*(4*n-5).

The programs for A180863, the canonical program `A180863.P2140346056879836369` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180863 has offset 2).

The definition of A180863 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+2)*(4*(n+2)-5)` (program `A180863.P2140346056879836369`, by `A180863.P2140346056879836369.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180863.P2897856300852828880

`ogf((6+3x-x^2)/(1-3x+3x^2-x^3))`
-/

namespace A180863.P2897856300852828880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 3, -1] [1, -3, 3, -1] n

end

end A180863.P2897856300852828880

namespace A180863

/-- `ogf((6+3x-x^2)/(1-3x+3x^2-x^3))` -/
def P2897856300852828880.Spec : Prop :=
  ∀ n, P2897856300852828880.a n = A180863 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P2897856300852828880.correct : P2897856300852828880.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180863, Nat.add_sub_cancel, A180863.P2897856300852828880.a, A180863.P2140346056879836369.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A180863

/-! ## A180863.P2140346056879836369

`(n+2)*(4*(n+2)-5)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180863

/-- `(n+2)*(4*(n+2)-5)` -/
def P2140346056879836369.Spec : Prop :=
  ∀ n, P2140346056879836369.a n = A180863 (n + 2)

theorem P2140346056879836369.correct : P2140346056879836369.Spec := by
  intro n
  simp only [A180863, Nat.add_sub_cancel]

end A180863

/-! ## A180863.P15996724616881058927

`A033954(n+1)-1`
-/

namespace A180863.P15996724616881058927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033954 (n + 1) - 1

end

end A180863.P15996724616881058927

namespace A180863

/-- `A033954(n+1)-1` -/
def P15996724616881058927.Spec : Prop :=
  ∀ n, P15996724616881058927.a n = A180863 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P15996724616881058927.correct : P15996724616881058927.Spec := by
  intro n
  simp only [A180863, Nat.add_sub_cancel, A180863.P15996724616881058927.a, A180863.P2140346056879836369.a, A033954, A033954.P6740312584908585872.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180863

/-! ## A180863.P13401717249735599836

`A033951(n+1)-2`
-/

namespace A180863.P13401717249735599836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033951 (n + 1) - 2

end

end A180863.P13401717249735599836

namespace A180863

/-- `A033951(n+1)-2` -/
def P13401717249735599836.Spec : Prop :=
  ∀ n, P13401717249735599836.a n = A180863 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P13401717249735599836.correct : P13401717249735599836.Spec := by
  intro n
  simp only [A180863, Nat.add_sub_cancel, A180863.P13401717249735599836.a, A180863.P2140346056879836369.a, A033951, A033951.P3925852296356009015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180863

/-! ## A180863.P10510077770564166696

`∑[record[xor(1+n, 7)]]`
-/

namespace A180863.P10510077770564166696
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + n) 7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180863.P10510077770564166696

namespace A180863

/-- `∑[record[xor(1+n, 7)]]` -/
def P10510077770564166696.Spec : Prop :=
  ∀ n, (P10510077770564166696.a n : ℤ) = A180863 (n + 2)

end A180863

/-! ## A180863.P1107798408392894923

`∑[record[xor(7, n)]]-1`
-/

namespace A180863.P1107798408392894923
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A180863.P1107798408392894923

namespace A180863

/-- `∑[record[xor(7, n)]]-1` -/
def P1107798408392894923.Spec : Prop :=
  ∀ n, P1107798408392894923.a n = A180863 (n + 2)

end A180863

/-! ## A180863.P11653414896905924212

`(n+2)*record[xor(3, n)]`
-/

namespace A180863.P11653414896905924212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180863.P11653414896905924212

namespace A180863

/-- `(n+2)*record[xor(3, n)]` -/
def P11653414896905924212.Spec : Prop :=
  ∀ n, (P11653414896905924212.a n : ℤ) = A180863 (n + 2)

end A180863

/-! ## A180863.P53022088588875426

`∑[a(n-1)+8]` with `a(0)=6, a(1)=15`
-/

namespace A180863.P53022088588875426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 15] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180863.P53022088588875426

namespace A180863

/-- `∑[a(n-1)+8]` -/
def P53022088588875426.Spec : Prop :=
  ∀ n, (P53022088588875426.a n : ℤ) = A180863 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P53022088588875426.correct : P53022088588875426.Spec := by
  sequence_tactic Tactics.keepers_merged [A180863] [A180863.P53022088588875426.f1, A180863.P53022088588875426.a, A180863.P2140346056879836369.a] []

end A180863

/-! ## A180863.P750597928329757467

`∑[ogf((6+3x-x^2)/(1-2x+x^2))]`
-/

namespace A180863.P750597928329757467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 3, -1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180863.P750597928329757467

namespace A180863

/-- `∑[ogf((6+3x-x^2)/(1-2x+x^2))]` -/
def P750597928329757467.Spec : Prop :=
  ∀ n, P750597928329757467.a n = A180863 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P750597928329757467.correct : P750597928329757467.Spec := by
  sequence_tactic Tactics.keepers_merged [A180863] [A180863.P750597928329757467.f1, A180863.P750597928329757467.a, A180863.P2140346056879836369.a] []

end A180863

/-! ## A180863.P10899884362897141609

`record[xor(1, n+2)²]-(n+3)`
-/

namespace A180863.P10899884362897141609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (n + 3 : ℤ)

end

end A180863.P10899884362897141609

namespace A180863

/-- `record[xor(1, n+2)²]-(n+3)` -/
def P10899884362897141609.Spec : Prop :=
  ∀ n, P10899884362897141609.a n = A180863 (n + 2)

end A180863

/-! ## A180863.P10569343239045758297

`Δ[record[(n-1)²]]²-(n+3)`
-/

namespace A180863.P10569343239045758297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - (n + 3 : ℤ)

end

end A180863.P10569343239045758297

namespace A180863

/-- `Δ[record[(n-1)²]]²-(n+3)` -/
def P10569343239045758297.Spec : Prop :=
  ∀ n, P10569343239045758297.a n = A180863 (n + 2)

end A180863

/-! ## A180863.P3691905181000031065

`or(1, n+2+n)²-(n+3)`
-/

namespace A180863.P3691905181000031065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 2 + n) ^ 2 : ℤ) - (n + 3 : ℤ)

end

end A180863.P3691905181000031065

namespace A180863

/-- `or(1, n+2+n)²-(n+3)` -/
def P3691905181000031065.Spec : Prop :=
  ∀ n, P3691905181000031065.a n = A180863 (n + 2)

end A180863

/-! ## A180863.P11916222993533924482

`xor(1, n+2+n)²-(n+3)`
-/

namespace A180863.P11916222993533924482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n + 2 + n) ^ 2 : ℤ) - (n + 3 : ℤ)

end

end A180863.P11916222993533924482

namespace A180863

/-- `xor(1, n+2+n)²-(n+3)` -/
def P11916222993533924482.Spec : Prop :=
  ∀ n, P11916222993533924482.a n = A180863 (n + 2)

end A180863

/-! ## A180863.P3570228412388514446

`filter[(n+2)², gcd(2, #)]-(n+3)`
-/

namespace A180863.P3570228412388514446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => Nat.gcd 2 (f1 j) = 1) n) : ℤ) - (n + 3 : ℤ)

end

end A180863.P3570228412388514446

namespace A180863

/-- `filter[(n+2)², gcd(2, #)]-(n+3)` -/
def P3570228412388514446.Spec : Prop :=
  ∀ n, P3570228412388514446.a n = A180863 (n + 2)

end A180863

/-! ## A180863.P2962839756062722605

`Δ[C(n+3+n, 3)]-(n+3)`
-/

namespace A180863.P2962839756062722605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3 + n) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n + 3 : ℤ)

end

end A180863.P2962839756062722605

namespace A180863

/-- `Δ[C(n+3+n, 3)]-(n+3)` -/
def P2962839756062722605.Spec : Prop :=
  ∀ n, P2962839756062722605.a n = A180863 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P2962839756062722605.correct : P2962839756062722605.Spec := by
  intro n
  simp only [A180863, Nat.add_sub_cancel, A180863.P2962839756062722605.f1, A180863.P2962839756062722605.a, A180863.P2140346056879836369.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A180863

/-! ## A180863.P14904625776733646168

`filter[(n+2)², and(1, #)]-(n+3)`
-/

namespace A180863.P14904625776733646168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => Nat.land 1 (f1 j) = 1) n) : ℤ) - (n + 3 : ℤ)

end

end A180863.P14904625776733646168

namespace A180863

/-- `filter[(n+2)², and(1, #)]-(n+3)` -/
def P14904625776733646168.Spec : Prop :=
  ∀ n, P14904625776733646168.a n = A180863 (n + 2)

end A180863

/-! ## A180863.P16668230716890695774

`lcm(2*(n+1), 2*n+3)+n`
-/

namespace A180863.P16668230716890695774
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * (n + 1)) (2 * n + 3) + n

end

end A180863.P16668230716890695774

namespace A180863

/-- `lcm(2*(n+1), 2*n+3)+n` -/
def P16668230716890695774.Spec : Prop :=
  ∀ n, (P16668230716890695774.a n : ℤ) = A180863 (n + 2)

end A180863

/-! ## A180863.P16607543678706635142

`(Δ[lcm(n, n+1)]+1)²-(n+3)`
-/

namespace A180863.P16607543678706635142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1) ^ 2 - (n + 3 : ℤ)

end

end A180863.P16607543678706635142

namespace A180863

/-- `(Δ[lcm(n, n+1)]+1)²-(n+3)` -/
def P16607543678706635142.Spec : Prop :=
  ∀ n, P16607543678706635142.a n = A180863 (n + 2)

end A180863

/-! ## A180863.P7384168900164914087

`(C(n+3, 2)-∑[n])²-(n+3)`
-/

namespace A180863.P7384168900164914087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 3) 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) ^ 2 - (n + 3 : ℤ)

end

end A180863.P7384168900164914087

namespace A180863

/-- `(C(n+3, 2)-∑[n])²-(n+3)` -/
def P7384168900164914087.Spec : Prop :=
  ∀ n, P7384168900164914087.a n = A180863 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P7384168900164914087.correct : P7384168900164914087.Spec := by
  sequence_tactic Tactics.keepers_merged [A180863] [A180863.P7384168900164914087.f1, A180863.P7384168900164914087.a, A180863.P2140346056879836369.a] []

end A180863

/-! ## A180863.P16965706762342156209

`(n+3+n)²-C(n+3, n+2)`
-/

namespace A180863.P16965706762342156209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 3 + n) ^ 2 : ℤ) - (Nat.choose (n + 3) (n + 2) : ℤ)

end

end A180863.P16965706762342156209

namespace A180863

/-- `(n+3+n)²-C(n+3, n+2)` -/
def P16965706762342156209.Spec : Prop :=
  ∀ n, P16965706762342156209.a n = A180863 (n + 2)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P16965706762342156209.correct : P16965706762342156209.Spec := by
  intro n
  simp only [A180863, Nat.add_sub_cancel, A180863.P16965706762342156209.a, A180863.P2140346056879836369.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A180863

/-!
# A180864: Trajectory of 13 under map n->A006368(n).

The programs for A180864, the canonical program `A180864.P12688138741425306482` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180864 has offset 0).

The definition of A180864 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 125 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180864.P12336842795170283424

`A368179(C(14+n, 2)+n)`
-/

namespace A180864.P12336842795170283424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368179 (Nat.choose (14 + n) 2 + n)

end

end A180864.P12336842795170283424

namespace A180864

/-- `A368179(C(14+n, 2)+n)` -/
def P12336842795170283424.Spec : Prop :=
  ∀ n, P12336842795170283424.a n = A180864 n

end A180864

/-! ## A180864.P12688138741425306482

`A168221(a(n-2))` with `a(0)=13, a(1)=10`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A180864

/-- `A168221(a(n-2))` -/
def P12688138741425306482.Spec : Prop :=
  ∀ n, P12688138741425306482.a n = A180864 n

theorem P12688138741425306482.correct : P12688138741425306482.Spec := by
  intro n
  simp only [A180864]

end A180864

/-! ## A180864.P12939227867399427904

`A006368(a(n-1))` with `a(0)=13`
-/

namespace A180864.P12939227867399427904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [13] fun n a =>
  A006368 (a (n - 1)).toNat

end

end A180864.P12939227867399427904

namespace A180864

/-- `A006368(a(n-1))` -/
def P12939227867399427904.Spec : Prop :=
  ∀ n, P12939227867399427904.a n = A180864 n

end A180864

/-! ## A180864.P2605765278034521154

`A351412(xor(1, a(n-1)))` with `a(0)=13`
-/

namespace A180864.P2605765278034521154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [13] fun n a =>
  A351412 (Int.xor 1 (a (n - 1))).toNat

end

end A180864.P2605765278034521154

namespace A180864

/-- `A351412(xor(1, a(n-1)))` -/
def P2605765278034521154.Spec : Prop :=
  ∀ n, P2605765278034521154.a n = A180864 n

end A180864

/-! ## A180864.P9273835978810811559

`floor(A165355(a(n-1))/2)` with `a(0)=13`
-/

namespace A180864.P9273835978810811559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [13] fun n a =>
  ⌊(A165355 (a (n - 1)).toNat : ℚ) / 2⌋

end

end A180864.P9273835978810811559

namespace A180864

/-- `floor(A165355(a(n-1))/2)` -/
def P9273835978810811559.Spec : Prop :=
  ∀ n, P9273835978810811559.a n = A180864 n

end A180864

/-! ## A180864.P11368296838004348283

`A342131(a(n-1)-1)+1` with `a(0)=13`
-/

namespace A180864.P11368296838004348283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [13] fun n a =>
  A342131 (a (n - 1) - 1).toNat + 1

end

end A180864.P11368296838004348283

namespace A180864

/-- `A342131(a(n-1)-1)+1` -/
def P11368296838004348283.Spec : Prop :=
  ∀ n, P11368296838004348283.a n = A180864 n

end A180864

/-! ## A180864.P6115534818584585706

`A074306(A159966(a(n-1)))` with `a(0)=13`
-/

namespace A180864.P6115534818584585706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [13] fun n a =>
  A074306 (A159966 (a (n - 1)).toNat).toNat

end

end A180864.P6115534818584585706

namespace A180864

/-- `A074306(A159966(a(n-1)))` -/
def P6115534818584585706.Spec : Prop :=
  ∀ n, P6115534818584585706.a n = A180864 n

end A180864

/-! ## A180864.P9853672226395253051

`A168222(A168222(A028393(n)))`
-/

namespace A180864.P9853672226395253051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168222 (A168222 (A028393 n).toNat).toNat

end

end A180864.P9853672226395253051

namespace A180864

/-- `A168222(A168222(A028393(n)))` -/
def P9853672226395253051.Spec : Prop :=
  ∀ n, P9853672226395253051.a n = A180864 n

end A180864

/-! ## A180864.P4554481520155322534

`A004526(A165355(a(n-1)))` with `a(0)=13`
-/

namespace A180864.P4554481520155322534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [13] fun n a =>
  A004526 (A165355 (a (n - 1)).toNat).toNat

end

end A180864.P4554481520155322534

namespace A180864

/-- `A004526(A165355(a(n-1)))` -/
def P4554481520155322534.Spec : Prop :=
  ∀ n, P4554481520155322534.a n = A180864 n

end A180864

/-!
# A180868: Numbers n such that n and n+1 are semiprime powers.

The programs for A180868, the canonical program `A180868.P7115571650315980028` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180868 has offset 1).

The definition of A180868 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180868.P13828026034830860351

`∩[A085155(n+1)-1, A085155(n+1)]`
-/

namespace A180868.P13828026034830860351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085155 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A180868.P13828026034830860351

namespace A180868

/-- `∩[A085155(n+1)-1, A085155(n+1)]` -/
def P13828026034830860351.Spec : Prop :=
  ∀ n, (P13828026034830860351.a n : ℤ) = A180868 (n + 1)

end A180868

/-! ## A180868.P7115571650315980028

`A085155(eq[1, A085155(n+2)-A085155(n+1)]+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A180868

/-- `A085155(eq[1, A085155(n+2)-A085155(n+1)]+1)` -/
def P7115571650315980028.Spec : Prop :=
  ∀ n, P7115571650315980028.a n = A180868 (n + 1)

theorem P7115571650315980028.correct : P7115571650315980028.Spec := by
  intro n
  simp only [A180868, Nat.add_sub_cancel]

end A180868

/-! ## A180868.P16107043131846938370

`∩[A085155(n+1), A023443(A085155(n+1))]`
-/

namespace A180868.P16107043131846938370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A085155 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A180868.P16107043131846938370

namespace A180868

/-- `∩[A085155(n+1), A023443(A085155(n+1))]` -/
def P16107043131846938370.Spec : Prop :=
  ∀ n, (P16107043131846938370.a n : ℤ) = A180868 (n + 1)

end A180868

/-! ## A180868.P1521758773756626204

`A001358(A079905(n+2)*A287377(n))`
-/

namespace A180868.P1521758773756626204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (A079905 (n + 2) * A287377 n).toNat

end

end A180868.P1521758773756626204

namespace A180868

/-- `A001358(A079905(n+2)*A287377(n))` -/
def P1521758773756626204.Spec : Prop :=
  ∀ n, P1521758773756626204.a n = A180868 (n + 1)

end A180868

/-!
# A180869: E.g.f.: A(x) = Sum_{n>=0} log(1+x)^[n*phi] / [n*phi]!, where [n*phi] = A000201(n), the lower Wythoff sequence, and phi = (1+sqrt(5))/2.

The programs for A180869, there is no canonical definition to state claims against.
-/

/-! ## A180869.P14259682009781026220

`A036987(A001423(n))-A357836(n)`
-/

namespace A180869.P14259682009781026220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A001423 n).toNat - A357836 n

end

end A180869.P14259682009781026220

/-! ## A180869.P5708256198133070297

`A036987(A001705(n))-A357836(n)`
-/

namespace A180869.P5708256198133070297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A001705 n).toNat - A357836 n

end

end A180869.P5708256198133070297

/-! ## A180869.P17911339514548122869

`A036297(A003229(n))-A357836(n)`
-/

namespace A180869.P17911339514548122869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036297 (A003229 n).toNat - A357836 n

end

end A180869.P17911339514548122869

/-!
# A180870: D(n, x) is the Dirichlet kernel sin((n+1/2)x)/sin(x/2). The triangle gives in row n the coefficients of descending powers of x of the polynomial D(n, arccos(x)).

The programs for A180870, the canonical program `A180870.P4417470073708592153` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180870 has offset 0).

The definition of A180870 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180870.P4417470073708592153

`(1+(-1)^col(n))*T(n-1,k)-(-1)^col(n)*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180870

/-- `(1+(-1)^col(n))*T(n-1,k)-(-1)^col(n)*T(n-1,k-1)` -/
def P4417470073708592153.Spec : Prop :=
  ∀ n, P4417470073708592153.a n = A180870 n

theorem P4417470073708592153.correct : P4417470073708592153.Spec := by
  intro n
  simp only [A180870]

end A180870

/-! ## A180870.P12760742981900490353

`2*T(n-1,k)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A180870.P12760742981900490353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  2 * SequenceMachineLib.triUp a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A180870.P12760742981900490353

namespace A180870

/-- `2*T(n-1,k)-T(row(n)-2, col(n)-2)` -/
def P12760742981900490353.Spec : Prop :=
  ∀ n, P12760742981900490353.a n = A180870 n

end A180870

/-! ## A180870.P12972848989198348847

`T(n-1,k)+T(n-1,k)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A180870.P12972848989198348847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triUp a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2))

end

end A180870.P12972848989198348847

namespace A180870

/-- `T(n-1,k)+T(n-1,k)-T(row(n)-2, col(n)-2)` -/
def P12972848989198348847.Spec : Prop :=
  ∀ n, P12972848989198348847.a n = A180870 n

end A180870

/-! ## A180870.P14036648801952846869

`A244419(∑[2*n]%comp[∑[n]])`
-/

namespace A180870.P14036648801952846869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244419 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A180870.P14036648801952846869

namespace A180870

/-- `A244419(∑[2*n]%comp[∑[n]])` -/
def P14036648801952846869.Spec : Prop :=
  ∀ n, P14036648801952846869.a n = A180870 n

end A180870

/-! ## A180870.P16060739593515861382

`2*A053118(n)-A228565(n)`
-/

namespace A180870.P16060739593515861382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053118 n - A228565 n

end

end A180870.P16060739593515861382

namespace A180870

/-- `2*A053118(n)-A228565(n)` -/
def P16060739593515861382.Spec : Prop :=
  ∀ n, P16060739593515861382.a n = A180870 n

end A180870

/-! ## A180870.P6691409053490657730

`A055975(A054582(n))*A108299(n)`
-/

namespace A180870.P6691409053490657730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055975 (A054582 n).toNat * A108299 n

end

end A180870.P6691409053490657730

namespace A180870

/-- `A055975(A054582(n))*A108299(n)` -/
def P6691409053490657730.Spec : Prop :=
  ∀ n, P6691409053490657730.a n = A180870 n

end A180870

/-! ## A180870.P17658133636493995285

`A014451(A002262(n))*A228565(n)`
-/

namespace A180870.P17658133636493995285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014451 (A002262 n).toNat * A228565 n

end

end A180870.P17658133636493995285

namespace A180870

/-- `A014451(A002262(n))*A228565(n)` -/
def P17658133636493995285.Spec : Prop :=
  ∀ n, P17658133636493995285.a n = A180870 n

end A180870

/-!
# A180874: Lassalle's sequence connected with Catalan numbers and Narayana polynomials.

The programs for A180874, there is no canonical definition to state claims against.
-/

/-! ## A180874.P10785106569917030622

`A000108(n+1)/2*A188664(n+1)`
-/

namespace A180874.P10785106569917030622
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 (n + 1) : ℚ) / 2 * (A188664 (n + 1) : ℚ)

end

end A180874.P10785106569917030622

/-!
# A180875: Sum_{j>=1} j^n*2^j/binomial(2*j,j) = r_n*Pi/2 + s_n with integer r_n and s_n; sequence gives s_n.

The programs for A180875, there is no canonical definition to state claims against.
-/

/-! ## A180875.P6281951476330796170

`A014307(n+1)+A132436(n+1)-A000007(n)`
-/

namespace A180875.P6281951476330796170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014307 (n + 1) + (A132436 (n + 1) - A000007 n)

end

end A180875.P6281951476330796170

/-! ## A180875.P15992560904201071407

`A004396(∑[A248871(n+1)])`
-/

namespace A180875.P15992560904201071407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248871 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A180875.P15992560904201071407

/-!
# A180876: a(n) = sopfr(n) - (floor(sqrt(n))*bigomega(n)).

The programs for A180876, the canonical program `A180876.P6197043835918196707` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180876 has offset 1).

The definition of A180876 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A001414(n+1)-floor(sqrt(n+1))*A001222(n+1)` (program `A180876.P6197043835918196707`, by `A180876.P6197043835918196707.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180876.P6197043835918196707

`A001414(n+1)-floor(sqrt(n+1))*A001222(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A180876

/-- `A001414(n+1)-floor(sqrt(n+1))*A001222(n+1)` -/
def P6197043835918196707.Spec : Prop :=
  ∀ n, P6197043835918196707.a n = A180876 (n + 1)

theorem P6197043835918196707.correct : P6197043835918196707.Spec := by
  intro n
  simp only [A180876, Nat.add_sub_cancel]

end A180876

/-! ## A180876.P15554643865341676063

`A001414(n+1)-A001222(n+1)*A000196(n+1)`
-/

namespace A180876.P15554643865341676063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) - A001222 (n + 1) * A000196 (n + 1)

end

end A180876.P15554643865341676063

namespace A180876

/-- `A001414(n+1)-A001222(n+1)*A000196(n+1)` -/
def P15554643865341676063.Spec : Prop :=
  ∀ n, P15554643865341676063.a n = A180876 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15554643865341676063.correct : P15554643865341676063.Spec := by
  intro n
  simp only [A180876, Nat.add_sub_cancel, A180876.P15554643865341676063.a, A180876.P6197043835918196707.a, A000196, A000196.P15434771586934192083.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180876

/-! ## A180876.P16076719561519441380

`A001414(n+1)-A001222(A117926(n+1))`
-/

namespace A180876.P16076719561519441380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) - A001222 (A117926 (n + 1)).toNat

end

end A180876.P16076719561519441380

namespace A180876

/-- `A001414(n+1)-A001222(A117926(n+1))` -/
def P16076719561519441380.Spec : Prop :=
  ∀ n, P16076719561519441380.a n = A180876 (n + 1)

end A180876

/-!
# A180877: Numbers n such that sopfr(n) - (floor(sqrt(n))*bigomega(n)) = floor(sqrt(n)).

The programs for A180877, there is no canonical definition to state claims against.
-/

/-! ## A180877.P16605583327040330795

`A091206(2*n+1)*A174713(A230711(n+1))`
-/

namespace A180877.P16605583327040330795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091206 (2 * n + 1) * A174713 (A230711 (n + 1)).toNat

end

end A180877.P16605583327040330795

/-!
# A180879: Number of permutations p() of 1..n+2 with centered difference p(i+1)-p(i-1) < 0 exactly once.

The programs for A180879, the canonical program `A180879.P9901810076597149412` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180879 has offset 1).

The definition of A180879 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 221 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180879.P9901810076597149412

`A001405(3+n)*A077866(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A180879

/-- `A001405(3+n)*A077866(n)` -/
def P9901810076597149412.Spec : Prop :=
  ∀ n, P9901810076597149412.a n = A180879 (n + 1)

theorem P9901810076597149412.correct : P9901810076597149412.Spec := by
  intro n
  simp only [A180879, Nat.add_sub_cancel]

end A180879

/-! ## A180879.P3165844913107535771

`A180887(∑[n+1]+2)`
-/

namespace A180879.P3165844913107535771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A180879.P3165844913107535771

namespace A180879

/-- `A180887(∑[n+1]+2)` -/
def P3165844913107535771.Spec : Prop :=
  ∀ n, P3165844913107535771.a n = A180879 (n + 1)

end A180879

/-! ## A180879.P18366160643638926527

`record[A010054(n)*A180887(n+2)]`
-/

namespace A180879.P18366160643638926527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A180887 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180879.P18366160643638926527

namespace A180879

/-- `record[A010054(n)*A180887(n+2)]` -/
def P18366160643638926527.Spec : Prop :=
  ∀ n, P18366160643638926527.a n = A180879 (n + 1)

end A180879

/-! ## A180879.P6555671735817505149

`record[A180887(A133263(A008616(n)))]`
-/

namespace A180879.P6555671735817505149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A133263 (A008616 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180879.P6555671735817505149

namespace A180879

/-- `record[A180887(A133263(A008616(n)))]` -/
def P6555671735817505149.Spec : Prop :=
  ∀ n, P6555671735817505149.a n = A180879 (n + 1)

end A180879

/-! ## A180879.P13114894086381098087

`record[A180887(A133263(A008624(n)))]`
-/

namespace A180879.P13114894086381098087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A133263 (A008624 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180879.P13114894086381098087

namespace A180879

/-- `record[A180887(A133263(A008624(n)))]` -/
def P13114894086381098087.Spec : Prop :=
  ∀ n, P13114894086381098087.a n = A180879 (n + 1)

end A180879

/-!
# A180880: Number of permutations p() of 1..n+3 with centered difference p(i+1)-p(i-1) < 0 exactly twice.

The programs for A180880, there is no canonical definition to state claims against.
-/

/-! ## A180880.P14301307097576731288

`A180887(∑[n+2]+4)`
-/

namespace A180880.P14301307097576731288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A180880.P14301307097576731288

/-!
# A180881: Number of permutations p() of 1..n+4 with centered difference p(i+1)-p(i-1) < 0 exactly 3 times.

The programs for A180881, there is no canonical definition to state claims against.
-/

/-! ## A180881.P4053104231435786206

`A180887(A052905(n)+9)`
-/

namespace A180881.P4053104231435786206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A052905 n + 9).toNat

end

end A180881.P4053104231435786206

/-! ## A180881.P5048541095943411387

`record[A010054(n+6)*A180887(n+10)]`
-/

namespace A180881.P5048541095943411387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 6) * A180887 (n + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180881.P5048541095943411387

/-! ## A180881.P10234073641285444177

`A180887(A374004(n+1))`
-/

namespace A180881.P10234073641285444177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A374004 (n + 1)).toNat

end

end A180881.P10234073641285444177

/-!
# A180882: Number of permutations p() of 1..n+5 with centered difference p(i+1)-p(i-1) < 0 exactly 4 times.

The programs for A180882, there is no canonical definition to state claims against.
-/

/-! ## A180882.P4117874551579947175

`A180887(A000217(n+4)+5)`
-/

namespace A180882.P4117874551579947175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A000217 (n + 4) + 5).toNat

end

end A180882.P4117874551579947175

/-! ## A180882.P4845773722100913431

`A180887(A374005(n+1))`
-/

namespace A180882.P4845773722100913431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A374005 (n + 1)).toNat

end

end A180882.P4845773722100913431

/-!
# A180883: Number of permutations p() of 1..n+6 with centered difference p(i+1)-p(i-1) < 0 exactly 5 times.

The programs for A180883, there is no canonical definition to state claims against.
-/

/-! ## A180883.P9485283009435788910

`A180887(A000217(n+5)+6)`
-/

namespace A180883.P9485283009435788910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A000217 (n + 5) + 6).toNat

end

end A180883.P9485283009435788910

/-! ## A180883.P9602570241260502183

`A180887(A374007(n+1))`
-/

namespace A180883.P9602570241260502183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A374007 (n + 1)).toNat

end

end A180883.P9602570241260502183

/-!
# A180884: Number of permutations p() of 1..n+7 with centered difference p(i+1)-p(i-1) < 0 exactly 6 times.

The programs for A180884, there is no canonical definition to state claims against.
-/

/-! ## A180884.P12045906191151737189

`A180887(A167487(n+5))`
-/

namespace A180884.P12045906191151737189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A167487 (n + 5)).toNat

end

end A180884.P12045906191151737189

/-! ## A180884.P13879159538211765285

`A180887(A374008(n+1))`
-/

namespace A180884.P13879159538211765285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A374008 (n + 1)).toNat

end

end A180884.P13879159538211765285

/-!
# A180885: Number of permutations p() of 1..n+8 with centered difference p(i+1)-p(i-1) < 0 exactly 7 times.

The programs for A180885, there is no canonical definition to state claims against.
-/

/-! ## A180885.P6593329612346262220

`A180887(eq[9, A131818(n+1)])`
-/

namespace A180885.P6593329612346262220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A180885.P6593329612346262220

/-! ## A180885.P15886778862424291742

`A180887(A374009(1+n))`
-/

namespace A180885.P15886778862424291742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A374009 (1 + n)).toNat

end

end A180885.P15886778862424291742

/-!
# A180886: Number of permutations p() of 1..n+9 with centered difference p(i+1)-p(i-1) < 0 exactly 8 times.

The programs for A180886, there is no canonical definition to state claims against.
-/

/-! ## A180886.P7963269429604742396

`A180887(eq[17, A066657(n)])`
-/

namespace A180886.P7963269429604742396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A180886.P7963269429604742396

/-! ## A180886.P16386195787297740984

`A180887(A374010(1+n))`
-/

namespace A180886.P16386195787297740984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (A374010 (1 + n)).toNat

end

end A180886.P16386195787297740984

/-!
# A180887: Array read by antidiagonals: T(n,k)=number of permutations p() of 1..n+k with centered difference p(i+1)-p(i-1) < 0 exactly k-1 times.

The programs for A180887, there is no canonical definition to state claims against.
-/

/-! ## A180887.P7735290830667500909

`A264128(A032559(n+1))+A193592(A347940(n))`
-/

namespace A180887.P7735290830667500909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264128 (A032559 (n + 1)).toNat + A193592 (A347940 n).toNat

end

end A180887.P7735290830667500909

/-! ## A180887.P15814138149584545974

`A264128(A077739(n+1))+A193592(A347940(n))`
-/

namespace A180887.P15814138149584545974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264128 (A077739 (n + 1)).toNat + A193592 (A347940 n).toNat

end

end A180887.P15814138149584545974

/-!
# A180888: Number of permutations of 0..n-1 with no element greater than or equal to the sum of its neighbors.

The programs for A180888, there is no canonical definition to state claims against.
-/

/-! ## A180888.P175179084147248621

`lcm(A025487(n+1), A123496(A145454(n)))`
-/

namespace A180888.P175179084147248621
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A025487 (n + 1)) (A123496 (A145454 n).toNat)

end

end A180888.P175179084147248621

/-!
# A180889: Number of permutations of 1..n with no element greater than or equal to the sum of its neighbors.

The programs for A180889, there is no canonical definition to state claims against.
-/

/-! ## A180889.P1457045127062761945

`A141095((val(n+1, 2)+1)*A001672(n))`
-/

namespace A180889.P1457045127062761945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141095 ((SequenceMachineLib.valuation (n + 1) 2 + 1 : ℤ) * A001672 n).toNat

end

end A180889.P1457045127062761945

/-! ## A180889.P6028153929708103356

`A351892(n)-A010051(A182176(n))`
-/

namespace A180889.P6028153929708103356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351892 n - A010051 (A182176 n).toNat

end

end A180889.P6028153929708103356

/-! ## A180889.P12782663946518084901

`and(A260828(A361777(n)), A375826(n))`
-/

namespace A180889.P12782663946518084901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A260828 (A361777 n).toNat) (A375826 n)

end

end A180889.P12782663946518084901

/-!
# A180891: Number of permutations of 3..n+2 with no element greater than or equal to the sum of its neighbors.

The programs for A180891, there is no canonical definition to state claims against.
-/

/-! ## A180891.P736509125362557362

`A144722(a(n-1)+2)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A180891.P736509125362557362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  A144722 (a (n - 1) + 2).toNat

end

end A180891.P736509125362557362

/-! ## A180891.P17688557776313729300

`Δ[A102348(a(n-1))]-char[1]` with `a(0)=1`
-/

namespace A180891.P17688557776313729300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A102348 (f1 (n - 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A180891.P17688557776313729300

/-!
# A180892: Number of permutations of 4..n+3 with no element greater than or equal to the sum of its neighbors.

The programs for A180892, there is no canonical definition to state claims against.
-/

/-! ## A180892.P14019217376412500471

`A194220(A213228(n)+A007444(n+1))`
-/

namespace A180892.P14019217376412500471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194220 (A213228 n + A007444 (n + 1)).toNat

end

end A180892.P14019217376412500471

/-! ## A180892.P7844230504905570210

`A319071(A005476(n))`
-/

namespace A180892.P7844230504905570210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319071 (A005476 n).toNat

end

end A180892.P7844230504905570210

/-!
# A180893: Number of permutations of 5..n+4 with no element greater than or equal to the sum of its neighbors.

The programs for A180893, there is no canonical definition to state claims against.
-/

/-! ## A180893.P9943383800044130014

`A026922(A189271(n+1)+char[n²])`
-/

namespace A180893.P9943383800044130014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026922 (A189271 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A180893.P9943383800044130014

/-! ## A180893.P1745772613543832836

`A193450(A166952(n))`
-/

namespace A180893.P1745772613543832836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193450 (A166952 n).toNat

end

end A180893.P1745772613543832836

/-!
# A180894: Number of permutations of 6..n+5 with no element greater than or equal to the sum of its neighbors.

The programs for A180894, there is no canonical definition to state claims against.
-/

/-! ## A180894.P8851293958517047857

`A354856((n+1)!)`
-/

namespace A180894.P8851293958517047857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354856 (Nat.factorial (n + 1))

end

end A180894.P8851293958517047857

/-! ## A180894.P51903579959991555

`Δ[A026922(∑[n!])]`
-/

namespace A180894.P51903579959991555
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026922 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180894.P51903579959991555

/-! ## A180894.P15115821969212746063

`sqrt(A174679((n+1)!))`
-/

namespace A180894.P15115821969212746063
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A174679 (Nat.factorial (n + 1)) : ℝ)

end

end A180894.P15115821969212746063

/-!
# A180895: Number of permutations of 7..n+6 with no element greater than or equal to the sum of its neighbors.

The programs for A180895, there is no canonical definition to state claims against.
-/

/-! ## A180895.P2481917641547724903

`(floor(n/4)^3^n+n)*a(n-1)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A180895.P2481917641547724903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  (⌊(n : ℚ) / 4⌋ ^ 3 ^ n + (n : ℤ)) * a (n - 1)

end

end A180895.P2481917641547724903

/-! ## A180895.P8957738813485865492

`Δ[A103391(∑[ceil(n!/2)])]`
-/

namespace A180895.P8957738813485865492
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.factorial n : ℚ) / 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180895.P8957738813485865492

/-! ## A180895.P4886007849927190333

`A273943(A357711(n))`
-/

namespace A180895.P4886007849927190333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A357711 n).toNat

end

end A180895.P4886007849927190333

/-!
# A180896: Number of permutations of 8..n+7 with no element greater than or equal to the sum of its neighbors.

The programs for A180896, there is no canonical definition to state claims against.
-/

/-! ## A180896.P16630770190570994311

`A180897(C(lt[0, ∏{digits}[n, (1-#)²]], n))`
-/

namespace A180896.P16630770190570994311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => (1 - (x : ℤ)) ^ 2).prod

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180897 (Nat.choose (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) n)

end

end A180896.P16630770190570994311

/-! ## A180896.P13506625343037827460

`(A201644(n+1)%2+n)*a(n-1)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=6`
-/

namespace A180896.P13506625343037827460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 6] fun n a =>
  (Int.tmod (A201644 (n + 1)) 2 + (n : ℤ)) * a (n - 1)

end

end A180896.P13506625343037827460

/-!
# A180897: Number of permutations of 9..n+8 with no element greater than or equal to the sum of its neighbors.

The programs for A180897, there is no canonical definition to state claims against.
-/

/-! ## A180897.P9314088610261535974

`A357711(n)/A000034(A103403(n+1))`
-/

namespace A180897.P9314088610261535974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A357711 n : ℚ) / (A000034 (A103403 (n + 1)).toNat : ℚ)

end

end A180897.P9314088610261535974

/-! ## A180897.P18313786076320235041

`A357711(n)/A046698(A000045(2*n+1))`
-/

namespace A180897.P18313786076320235041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A357711 n : ℚ) / (A046698 (A000045 (2 * n + 1)).toNat : ℚ)

end

end A180897.P18313786076320235041

/-! ## A180897.P3843686206446357187

`A357711(n)/A001221(A006431(3*n+4))`
-/

namespace A180897.P3843686206446357187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A357711 n : ℚ) / (A001221 (A006431 (3 * n + 4)).toNat : ℚ)

end

end A180897.P3843686206446357187

/-!
# A180898: Number of sequences of n integers p(i), i=0..n-1, with 0 <= p(i) <= 2*i and |p(i) - p(i-1)| <= 2.

The programs for A180898, there is no canonical definition to state claims against.
-/

/-! ## A180898.P14783768852484957108

`A180906(∑[n+2])`
-/

namespace A180898.P14783768852484957108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180906 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180898.P14783768852484957108

/-! ## A180898.P5904061725979661472

`record[A129186(n)*A180906(n+1)]`
-/

namespace A180898.P5904061725979661472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129186 n * A180906 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180898.P5904061725979661472

/-! ## A180898.P6068990163444991891

`record[A180906(n+2)/A180906(n+4)]`
-/

namespace A180898.P6068990163444991891
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180906 (n + 2) : ℚ) / (A180906 (n + 4) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180898.P6068990163444991891

/-! ## A180898.P16933929019778731722

`record[root(A180906(n+4), A180906(n+6))]`
-/

namespace A180898.P16933929019778731722
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A180906 (n + 4) : ℝ) ^ (1 / (A180906 (n + 6) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180898.P16933929019778731722

/-! ## A180898.P3375831386380981537

`record[A180906(A000096(A052128(n+1)))]`
-/

namespace A180898.P3375831386380981537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180906 (A000096 (A052128 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180898.P3375831386380981537

/-!
# A180899: Number of sequences of n integers p(i) i=0..n-1 with 0 <= p(i) <= 3*i and |p(i) - p(i-1)| <= 3.

The programs for A180899, there is no canonical definition to state claims against.
-/

/-! ## A180899.P16653365591891661539

`∑{#}[n, C(n, #)*A278398(#)]`
-/

namespace A180899.P16653365591891661539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A278398 k

end

end A180899.P16653365591891661539

/-! ## A180899.P723923867226978979

`A180906(∑[n+3]+1)`
-/

namespace A180899.P723923867226978979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180906 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A180899.P723923867226978979

/-! ## A180899.P9994714029521046411

`record[A180906(n+1)/A180906(n+4)]`
-/

namespace A180899.P9994714029521046411
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180906 (n + 1) : ℚ) / (A180906 (n + 4) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180899.P9994714029521046411

