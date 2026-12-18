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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B011.C000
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A032000: "AFJ" (ordered, size, labeled) transform of 2,2,2,2,...

The programs for A032000, there is no canonical definition to state claims against.
-/

/-! ## A032000.P2000396456781797817

`2*A032038(n)-A040000(n)`
-/

namespace A032000.P2000396456781797817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032038 n - A040000 n

end

end A032000.P2000396456781797817

/-! ## A032000.P5272253122313139731

`2*A032038(n)-(A057427(n)+1)`
-/

namespace A032000.P5272253122313139731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032038 n - (A057427 n + 1)

end

end A032000.P5272253122313139731

/-! ## A032000.P12771540504023002461

`2*A032038(n)-(A001844(n)%(n+1)+1)`
-/

namespace A032000.P12771540504023002461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032038 n - (Int.tmod (A001844 n) (n + 1 : ℤ) + 1)

end

end A032000.P12771540504023002461

/-! ## A032000.P5959010305904516368

`2*A032038(n)-A014963(A001316(n))`
-/

namespace A032000.P5959010305904516368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032038 n - A014963 (A001316 n).toNat

end

end A032000.P5959010305904516368

/-! ## A032000.P16680083603864755124

`2*A032038(n)-A020639(A001223(n+1))`
-/

namespace A032000.P16680083603864755124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032038 n - A020639 (A001223 (n + 1)).toNat

end

end A032000.P16680083603864755124

/-!
# A032001: "AFJ" (ordered, size, labeled) transform of 2,1,1,1,...

The programs for A032001, there is no canonical definition to state claims against.
-/

/-! ## A032001.P12121141864110940249

`2*A032011(n)-A032013(n)`
-/

namespace A032001.P12121141864110940249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032011 n - A032013 n

end

end A032001.P12121141864110940249

/-! ## A032001.P13430453695971912260

`2*A032011(n)-A004273(A032051(n))`
-/

namespace A032001.P13430453695971912260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032011 n - A004273 (A032051 n).toNat

end

end A032001.P13430453695971912260

/-! ## A032001.P16832236834391782745

`2*A032011(n)+A001489(A032013(n)+4)+4`
-/

namespace A032001.P16832236834391782745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032011 n + A001489 (A032013 n + 4).toNat + 4

end

end A032001.P16832236834391782745

/-! ## A032001.P1442839502551556086

`A004277(A032011(n))-A032013(n)`
-/

namespace A032001.P1442839502551556086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A032011 n).toNat - A032013 n

end

end A032001.P1442839502551556086

/-! ## A032001.P16864972694292756727

`A004277(A261836(∑[n]+n))-A032013(n)`
-/

namespace A032001.P16864972694292756727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A261836 (∑ j ∈ Finset.range (n + 1), f1 j + n)).toNat - A032013 n

end

end A032001.P16864972694292756727

/-!
# A032002: "AFJ" (ordered, size, labeled) transform of 1,2,3,4,...

The programs for A032002, there is no canonical definition to state claims against.
-/

/-! ## A032002.P8216662329800529469

`2*A032040(n)-A028310(n)`
-/

namespace A032002.P8216662329800529469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032040 n - A028310 n

end

end A032002.P8216662329800529469

/-! ## A032002.P12167140397191623266

`A032040(n)*A040000(n)-n`
-/

namespace A032002.P12167140397191623266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032040 n * A040000 n - (n : ℤ)

end

end A032002.P12167140397191623266

/-! ## A032002.P8660728982091582456

`2*A032040(n)-A134478(∑[n])`
-/

namespace A032002.P8660728982091582456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032040 n - A134478 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A032002.P8660728982091582456

/-! ## A032002.P10392580309078525313

`2*A032040(n)-(A000007(n)+n)`
-/

namespace A032002.P10392580309078525313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032040 n - (A000007 n + (n : ℤ))

end

end A032002.P10392580309078525313

/-! ## A032002.P11422638800526467645

`2*A032040(n)-A007318(∑[n]+1)`
-/

namespace A032002.P11422638800526467645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032040 n - A007318 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A032002.P11422638800526467645

/-! ## A032002.P16719489044214955995

`2*A032040(n)+A057427(n)-(n+1)`
-/

namespace A032002.P16719489044214955995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032040 n + (A057427 n - (n + 1 : ℤ))

end

end A032002.P16719489044214955995

/-! ## A032002.P10650639639405625633

`2*A032040(n)-or(n, A000108(n)%2)`
-/

namespace A032002.P10650639639405625633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032040 n - Int.lor (n : ℤ) (Int.tmod (A000108 n) 2)

end

end A032002.P10650639639405625633

/-!
# A032003: "AFJ" (ordered, size, labeled) transform of 1,3,5,7,...

The programs for A032003, there is no canonical definition to state claims against.
-/

/-! ## A032003.P6702055809765558152

`A005408(A032041(n)-round(sqrt(n²+1)))`
-/

namespace A032003.P6702055809765558152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A032041 n - SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A032003.P6702055809765558152

/-! ## A032003.P9241770820380689068

`A182634(A398786(n+2))`
-/

namespace A032003.P9241770820380689068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182634 (A398786 (n + 2)).toNat

end

end A032003.P9241770820380689068

/-!
# A032004: Shifts left under "AFJ" (ordered, size, labeled) transform.

The programs for A032004, there is no canonical definition to state claims against.
-/

/-! ## A032004.P4839722582742294891

`A051593(A042807(n))`
-/

namespace A032004.P4839722582742294891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051593 (A042807 n).toNat

end

end A032004.P4839722582742294891

/-!
# A032005: "AFK" (ordered, size, unlabeled) transform of 2,2,2,2,...

The programs for A032005, there is no canonical definition to state claims against.
-/

/-! ## A032005.P108303560182083319

`(n+2-round(sqrt(n²+1)))*A397660(n)`
-/

namespace A032005.P108303560182083319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))) * A397660 n

end

end A032005.P108303560182083319

/-! ## A032005.P6367465045645451683

`lcm(A040000(n), A397660(n))`
-/

namespace A032005.P6367465045645451683
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A040000 n) (A397660 n)

end

end A032005.P6367465045645451683

/-! ## A032005.P8719452923532684040

`2*A032043(n)-A040000(n)`
-/

namespace A032005.P8719452923532684040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032043 n - A040000 n

end

end A032005.P8719452923532684040

/-! ## A032005.P1663329675769941172

`2*A397660(n)-A000007(n)`
-/

namespace A032005.P1663329675769941172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A397660 n - A000007 n

end

end A032005.P1663329675769941172

/-! ## A032005.P11215612714708159646

`2*A032043(n)-A036453(n+1)`
-/

namespace A032005.P11215612714708159646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032043 n - A036453 (n + 1)

end

end A032005.P11215612714708159646

/-! ## A032005.P12491408281810926515

`2*A032043(n)-A006530(A286575(n))`
-/

namespace A032005.P12491408281810926515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032043 n - A006530 (A286575 n).toNat

end

end A032005.P12491408281810926515

/-! ## A032005.P8774230725343846188

`2*A032043(n)-A020639(A282544(n))`
-/

namespace A032005.P8774230725343846188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032043 n - A020639 (A282544 n).toNat

end

end A032005.P8774230725343846188

/-! ## A032005.P4358800395520955980

`lcm(A057427(n)-A032043(n), A036453(n+1))`
-/

namespace A032005.P4358800395520955980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A057427 n - A032043 n) (A036453 (n + 1))

end

end A032005.P4358800395520955980

/-! ## A032005.P3500441133980835648

`2*A032043(n)-A020639(A141767(n+1))`
-/

namespace A032005.P3500441133980835648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032043 n - A020639 (A141767 (n + 1)).toNat

end

end A032005.P3500441133980835648

/-! ## A032005.P2677906561275755379

`A011782(n+1)*A397660(n)/A011782(n)`
-/

namespace A032005.P2677906561275755379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 (n + 1) * A397660 n : ℚ) / (A011782 n : ℚ)

end

end A032005.P2677906561275755379

/-!
# A032006: "AFK" (ordered, size, unlabeled) transform of 2,1,1,1,...

The programs for A032006, there is no canonical definition to state claims against.
-/

/-! ## A032006.P12892149634929758492

`A339162(n)+A032020(n)`
-/

namespace A032006.P12892149634929758492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339162 n + A032020 n

end

end A032006.P12892149634929758492

/-! ## A032006.P16089554577806846813

`A339162(n)+A216695(n)+1`
-/

namespace A032006.P16089554577806846813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339162 n + (A216695 n + 1)

end

end A032006.P16089554577806846813

/-! ## A032006.P8080838307633648436

`2*A032020(n)-A032022(n)`
-/

namespace A032006.P8080838307633648436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032020 n - A032022 n

end

end A032006.P8080838307633648436

/-! ## A032006.P147361452420238446

`A339162(n)+A072707(n)+A072706(n)`
-/

namespace A032006.P147361452420238446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339162 n + (A072707 n + A072706 n)

end

end A032006.P147361452420238446

/-! ## A032006.P5499041672802066472

`A339162(n)+A339162(n)+A032022(n)`
-/

namespace A032006.P5499041672802066472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339162 n + (A339162 n + A032022 n)

end

end A032006.P5499041672802066472

/-! ## A032006.P21043858197050616

`A339162(n)+A333149(n)+A333147(n)`
-/

namespace A032006.P21043858197050616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339162 n + (A333149 n + A333147 n)

end

end A032006.P21043858197050616

/-! ## A032006.P2953697791416062836

`A032020(n)+A216695(n)+1-A032022(n)`
-/

namespace A032006.P2953697791416062836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n + (A216695 n + (1 - A032022 n))

end

end A032006.P2953697791416062836

/-! ## A032006.P16092422060303326832

`A032020(A028310(n))+A032020(n)-A032022(n)`
-/

namespace A032006.P16092422060303326832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 (A028310 n).toNat + (A032020 n - A032022 n)

end

end A032006.P16092422060303326832

/-! ## A032006.P1067645382443692940

`A032020(n)+A032157(n+1)-A032140(n+1)`
-/

namespace A032006.P1067645382443692940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n + (A032157 (n + 1) - A032140 (n + 1))

end

end A032006.P1067645382443692940

/-! ## A032006.P14835382870354368477

`A032020(A233583(n+1))+A032020(n)-A032022(n)`
-/

namespace A032006.P14835382870354368477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 (A233583 (n + 1)).toNat + (A032020 n - A032022 n)

end

end A032006.P14835382870354368477

/-!
# A032007: "AFK" (ordered, size, unlabeled) transform of 1,2,3,4,...

The programs for A032007, there is no canonical definition to state claims against.
-/

/-! ## A032007.P9094693914632681498

`2*A032045(n)-A028310(n)`
-/

namespace A032007.P9094693914632681498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032045 n - A028310 n

end

end A032007.P9094693914632681498

/-! ## A032007.P12714209229039395397

`A032045(n)*A040000(n)-n`
-/

namespace A032007.P12714209229039395397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032045 n * A040000 n - (n : ℤ)

end

end A032007.P12714209229039395397

/-! ## A032007.P5305280658657581462

`A032045(n)*A036453(n+1)-n`
-/

namespace A032007.P5305280658657581462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032045 n * A036453 (n + 1) - (n : ℤ)

end

end A032007.P5305280658657581462

/-! ## A032007.P9305302208745534204

`2*A032045(n)-(A000007(n)+n)`
-/

namespace A032007.P9305302208745534204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032045 n - (A000007 n + (n : ℤ))

end

end A032007.P9305302208745534204

/-! ## A032007.P16004923347232784746

`2*A032045(n)-A060819(A008574(n))`
-/

namespace A032007.P16004923347232784746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032045 n - A060819 (A008574 n).toNat

end

end A032007.P16004923347232784746

/-! ## A032007.P7186538174094957721

`A001489(n)+A032045(n)*A036453(n+1)`
-/

namespace A032007.P7186538174094957721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + A032045 n * A036453 (n + 1)

end

end A032007.P7186538174094957721

/-! ## A032007.P7496745216895765401

`2*A032045(n)-A002260(∑[n+2]-1)`
-/

namespace A032007.P7496745216895765401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032045 n - A002260 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A032007.P7496745216895765401

/-! ## A032007.P15614421087841913461

`2*A032045(n)-A007318(A000124(n))`
-/

namespace A032007.P15614421087841913461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032045 n - A007318 (A000124 n).toNat

end

end A032007.P15614421087841913461

/-!
# A032008: "AFK" (ordered, size, unlabeled) transform of 1,3,5,7,...

The programs for A032008, there is no canonical definition to state claims against.
-/

/-! ## A032008.P10788186888829188528

`A032046(n)*A040000(n)-A004273(n)`
-/

namespace A032008.P10788186888829188528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032046 n * A040000 n - A004273 n

end

end A032008.P10788186888829188528

/-! ## A032008.P3834477438079411859

`A032046(n)*A040000(n)-record[A026741(n)]`
-/

namespace A032008.P3834477438079411859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032046 n * A040000 n - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032008.P3834477438079411859

/-! ## A032008.P8000293959232762382

`A032046(n)*A036453(n+1)-A004273(n)`
-/

namespace A032008.P8000293959232762382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032046 n * A036453 (n + 1) - A004273 n

end

end A032008.P8000293959232762382

/-! ## A032008.P16639555728290122249

`A032046(n)*A040000(n)-A253580(n²)`
-/

namespace A032008.P16639555728290122249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032046 n * A040000 n - A253580 (n ^ 2)

end

end A032008.P16639555728290122249

/-! ## A032008.P13450775457201824694

`A032046(n)*A040000(n)-(A259361(n²)+n)`
-/

namespace A032008.P13450775457201824694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032046 n * A040000 n - (A259361 (n ^ 2) + (n : ℤ))

end

end A032008.P13450775457201824694

/-! ## A032008.P4034811767418645519

`A032046(n)*A040000(n)-A259361((2*n)²)`
-/

namespace A032008.P4034811767418645519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032046 n * A040000 n - A259361 ((2 * n) ^ 2)

end

end A032008.P4034811767418645519

/-!
# A032009: Number of planted planar trees (n+1 nodes) where any 2 subtrees extending from the same node have a different number of nodes.

The programs for A032009, there is no canonical definition to state claims against.
-/

/-! ## A032009.P806531471926452023

`A363583(A211180(n+1))`
-/

namespace A032009.P806531471926452023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363583 (A211180 (n + 1)).toNat

end

end A032009.P806531471926452023

/-! ## A032009.P12429913918928677446

`A032027(n+1)-A102037(A288853(n))`
-/

namespace A032009.P12429913918928677446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032027 (n + 1) - A102037 (A288853 n).toNat

end

end A032009.P12429913918928677446

/-! ## A032009.P11795199665264944652

`A378283(A006450(n+1))-A176753(n)`
-/

namespace A032009.P11795199665264944652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378283 (A006450 (n + 1)).toNat - A176753 n

end

end A032009.P11795199665264944652

/-! ## A032009.P2150337873488161749

`or(A026819(A121749(n+1)), A327539(n))`
-/

namespace A032009.P2150337873488161749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A026819 (A121749 (n + 1)).toNat) (A327539 n)

end

end A032009.P2150337873488161749

/-!
# A032010: Number of rooted planar trees where any 2 subtrees extending from same node have a different number of nodes.

The programs for A032010, there is no canonical definition to state claims against.
-/

/-! ## A032010.P8672309498887577596

`A261585(xor(A086622(n), A283797(n)))`
-/

namespace A032010.P8672309498887577596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 (Int.xor (A086622 n) (A283797 n)).toNat

end

end A032010.P8672309498887577596

/-! ## A032010.P12190890865405123253

`A262689(A306524(n)+1)`
-/

namespace A032010.P12190890865405123253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A306524 n + 1).toNat

end

end A032010.P12190890865405123253

/-! ## A032010.P16194539249454604093

`ceil(A005100(A298338(2*(n+1))+1)/63)`
-/

namespace A032010.P16194539249454604093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005100 (A298338 (2 * (n + 1)) + 1).toNat : ℚ) / 63⌉

end

end A032010.P16194539249454604093

/-!
# A032011: Partition n labeled elements into sets of different sizes and order the sets.

The programs for A032011, there is no canonical definition to state claims against.
-/

/-! ## A032011.P16349303316309814371

`2*A032049(n)-1`
-/

namespace A032011.P16349303316309814371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032049 n - 1

end

end A032011.P16349303316309814371

/-! ## A032011.P3190070061736303880

`A261836(∑[n]+n)`
-/

namespace A032011.P3190070061736303880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261836 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A032011.P3190070061736303880

/-! ## A032011.P3032591668539893750

`A000670(n)-A262047(n)`
-/

namespace A032011.P3032591668539893750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 n - A262047 n

end

end A032011.P3032591668539893750

/-! ## A032011.P6885441254143610386

`A122101(∑[n])-A262047(n)`
-/

namespace A032011.P6885441254143610386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122101 (∑ j ∈ Finset.range (n + 1), f1 j) - A262047 n

end

end A032011.P6885441254143610386

/-! ## A032011.P15905079365454816157

`A261959(2*n²)`
-/

namespace A032011.P15905079365454816157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261959 (2 * n ^ 2)

end

end A032011.P15905079365454816157

/-!
# A032012: Number of ways to partition n labeled elements into sets of different odd sizes and order the sets.

The programs for A032012, there is no canonical definition to state claims against.
-/

/-! ## A032012.P18110906936111636772

`A032050(n)*A040000(n)-n%2`
-/

namespace A032012.P18110906936111636772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032050 n * A040000 n - ((n % 2 : ℕ) : ℤ)

end

end A032012.P18110906936111636772

/-! ## A032012.P4035460943948024272

`A032050(n)*A040000(n)-A000035(n)`
-/

namespace A032012.P4035460943948024272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032050 n * A040000 n - A000035 n

end

end A032012.P4035460943948024272

/-! ## A032012.P7858351752214199082

`A032050(n)*A040000(n)-and(1, A344531(n))`
-/

namespace A032012.P7858351752214199082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032050 n * A040000 n - Int.land 1 (A344531 n)

end

end A032012.P7858351752214199082

/-! ## A032012.P16794404711704975769

`A032050(n)*A040000(n)-char[A141310(2*n)]`
-/

namespace A032012.P16794404711704975769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032050 n * A040000 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A032012.P16794404711704975769

/-! ## A032012.P18338294947452163377

`A032050(n)*A040000(n)+1-A001221(A033476(n))`
-/

namespace A032012.P18338294947452163377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032050 n * A040000 n + 1 - A001221 (A033476 n).toNat

end

end A032012.P18338294947452163377

/-!
# A032013: Number of ways to partition n labeled elements into sets of different sizes of at least 2 and order the sets.

The programs for A032013, there is no canonical definition to state claims against.
-/

/-! ## A032013.P16248351788643311078

`2*A032011(n)-A032001(n)`
-/

namespace A032013.P16248351788643311078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032011 n - A032001 n

end

end A032013.P16248351788643311078

/-! ## A032013.P7938576118375961492

`A004273(A032051(n))`
-/

namespace A032013.P7938576118375961492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A032051 n).toNat

end

end A032013.P7938576118375961492

/-! ## A032013.P87028292919452155

`A004277(A032051(n))-A057427(n+1)`
-/

namespace A032013.P87028292919452155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A032051 n).toNat - A057427 (n + 1)

end

end A032013.P87028292919452155

/-! ## A032013.P14158182009998000125

`A004277(A032051(n))-A007318(C(n, 2))`
-/

namespace A032013.P14158182009998000125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A032051 n).toNat - A007318 (Nat.choose n 2)

end

end A032013.P14158182009998000125

/-! ## A032013.P505967608251234983

`A004277(A032051(n))-A000041(C(2, n+2))`
-/

namespace A032013.P505967608251234983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A032051 n).toNat - A000041 (Nat.choose 2 (n + 2))

end

end A032013.P505967608251234983

/-!
# A032014: "AGJ" (ordered, elements, labeled) transform of 2,2,2,2,...

The programs for A032014, there is no canonical definition to state claims against.
-/

/-! ## A032014.P12168459274720439727

`A004275(A032052(n))`
-/

namespace A032014.P12168459274720439727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A032052 n).toNat

end

end A032014.P12168459274720439727

/-! ## A032014.P6798660707873003136

`A004277(A032052(n)-1)`
-/

namespace A032014.P6798660707873003136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A032052 n - 1).toNat

end

end A032014.P6798660707873003136

/-! ## A032014.P5196438338408469799

`A053438(A032052(n)-1)`
-/

namespace A032014.P5196438338408469799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053438 (A032052 n - 1).toNat

end

end A032014.P5196438338408469799

/-!
# A032015: "AGJ" (ordered, elements, labeled) transform of 2,1,1,1,...

The programs for A032015, there is no canonical definition to state claims against.
-/

/-! ## A032015.P16521736454469403449

`record[A303719(Δ[A318759(n+1)])]`
-/

namespace A032015.P16521736454469403449
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318759 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303719 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032015.P16521736454469403449

/-! ## A032015.P13297375129406591457

`A008679(2*n*A175532(n+1))`
-/

namespace A032015.P13297375129406591457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008679 ((2 * n : ℤ) * A175532 (n + 1)).toNat

end

end A032015.P13297375129406591457

/-!
# A032016: "AGJ" (ordered, elements, labeled) transform of 1,2,3,4,...

The programs for A032016, there is no canonical definition to state claims against.
-/

/-! ## A032016.P13066153802276189414

`2*A032054(n)-floor(log2(2^n+1))`
-/

namespace A032016.P13066153802276189414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032054 n - (Nat.log 2 (2 ^ n + 1) : ℤ)

end

end A032016.P13066153802276189414

/-! ## A032016.P5948662896541077934

`A093417(A107385(n+1))`
-/

namespace A032016.P5948662896541077934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093417 (A107385 (n + 1)).toNat

end

end A032016.P5948662896541077934

/-!
# A032017: "AGJ" (ordered, elements, labeled) transform of 1,3,5,7,...

The programs for A032017, there is no canonical definition to state claims against.
-/

/-! ## A032017.P12447897587995962324

`A076605((A000010(2*n+1)+1)*a(n-1)+n)` with `a(0)=1, a(1)=1`
-/

namespace A032017.P12447897587995962324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A076605 ((A000010 (2 * n + 1) + 1) * a (n - 1) + (n : ℤ)).toNat

end

end A032017.P12447897587995962324

/-! ## A032017.P7624949776221905183

`A213187(A213192(n))-A213090(n)`
-/

namespace A032017.P7624949776221905183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213187 (A213192 n).toNat - A213090 n

end

end A032017.P7624949776221905183

/-!
# A032019: Doubles (index 2+) under "AGJ" (ordered, elements, labeled) transform.

The programs for A032019, there is no canonical definition to state claims against.
-/

/-! ## A032019.P312323461662719932

`(A107320(A095216(n+1))+A015552(n))*A005843(A001764(n))`
-/

namespace A032019.P312323461662719932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A107320 (A095216 (n + 1)).toNat + A015552 n) * A005843 (A001764 n).toNat

end

end A032019.P312323461662719932

/-!
# A032020: Number of compositions (ordered partitions) of n into distinct parts.

The programs for A032020, there is no canonical definition to state claims against.
-/

/-! ## A032020.P1995493899590332654

`A216695(n)+1`
-/

namespace A032020.P1995493899590332654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216695 n + 1

end

end A032020.P1995493899590332654

/-! ## A032020.P7833347280514720140

`or(1, A216695(A028310(n)))`
-/

namespace A032020.P7833347280514720140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A216695 (A028310 n).toNat)

end

end A032020.P7833347280514720140

/-! ## A032020.P10199452040026197596

`A332305(n)+A332304(n)`
-/

namespace A032020.P10199452040026197596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332305 n + A332304 n

end

end A032020.P10199452040026197596

/-! ## A032020.P8644315939708813072

`A333149(n)+A333147(n)`
-/

namespace A032020.P8644315939708813072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333149 n + A333147 n

end

end A032020.P8644315939708813072

/-! ## A032020.P17830186738001067566

`A339435(n)+2*A332304(n)`
-/

namespace A032020.P17830186738001067566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339435 n + 2 * A332304 n

end

end A032020.P17830186738001067566

/-! ## A032020.P3494706681574212796

`2*A332305(n)-A339435(n)`
-/

namespace A032020.P3494706681574212796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A332305 n - A339435 n

end

end A032020.P3494706681574212796

/-! ## A032020.P16952993526811638772

`A332305(n)-A057428(n)*A332304(n)`
-/

namespace A032020.P16952993526811638772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332305 n - A057428 n * A332304 n

end

end A032020.P16952993526811638772

/-! ## A032020.P846481109292773474

`A216708(n)%A072576(n)+1`
-/

namespace A032020.P846481109292773474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A216708 n) (A072576 n) + 1

end

end A032020.P846481109292773474

/-! ## A032020.P11652591148253627005

`A072707(n)+A072706(n)`
-/

namespace A032020.P11652591148253627005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072707 n + A072706 n

end

end A032020.P11652591148253627005

/-! ## A032020.P11394514003905329217

`2*A032058(n)-1`
-/

namespace A032020.P11394514003905329217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032058 n - 1

end

end A032020.P11394514003905329217

/-! ## A032020.P1225810729874315857

`A339162(n)+A032022(n)`
-/

namespace A032020.P1225810729874315857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339162 n + A032022 n

end

end A032020.P1225810729874315857

/-! ## A032020.P5943980431326703464

`A032006(n)-A339162(n)`
-/

namespace A032020.P5943980431326703464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032006 n - A339162 n

end

end A032020.P5943980431326703464

/-! ## A032020.P2568832915046093500

`(A032022(n)+A032006(n))/2`
-/

namespace A032020.P2568832915046093500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032022 n + A032006 n : ℚ) / 2

end

end A032020.P2568832915046093500

/-! ## A032020.P5784429395611782658

`A324969(n+1)-A282694(n)`
-/

namespace A032020.P5784429395611782658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (n + 1) - A282694 n

end

end A032020.P5784429395611782658

/-! ## A032020.P4351989951069558397

`A003242(n)-A285981(n)`
-/

namespace A032020.P4351989951069558397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003242 n - A285981 n

end

end A032020.P4351989951069558397

/-! ## A032020.P13780649949967312610

`A011782(n)-A261982(n)`
-/

namespace A032020.P13780649949967312610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A261982 n

end

end A032020.P13780649949967312610

/-! ## A032020.P14502006141119508937

`A003242(n)+A261983(n)-A261982(n)`
-/

namespace A032020.P14502006141119508937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003242 n + (A261983 n - A261982 n)

end

end A032020.P14502006141119508937

/-! ## A032020.P8272345705164098516

`A242447(A133263(n)-1)`
-/

namespace A032020.P8272345705164098516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242447 (A133263 n - 1).toNat

end

end A032020.P8272345705164098516

/-! ## A032020.P14713510089272504741

`A243081(∑[n+1]+n)`
-/

namespace A032020.P14713510089272504741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243081 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A032020.P14713510089272504741

/-! ## A032020.P17255004781649217667

`A261835(∑[n+1]+n)`
-/

namespace A032020.P17255004781649217667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261835 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A032020.P17255004781649217667

/-!
# A032021: Number of compositions (ordered partitions) of n into distinct odd parts.

The programs for A032021, there is no canonical definition to state claims against.
-/

/-! ## A032021.P3561661428486663807

`A032059(n)*A040000(n)-A000035(n)`
-/

namespace A032021.P3561661428486663807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032059 n * A040000 n - A000035 n

end

end A032021.P3561661428486663807

/-! ## A032021.P4411275970669082989

`A032059(n)*A036453(n+1)-A000035(n)`
-/

namespace A032021.P4411275970669082989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032059 n * A036453 (n + 1) - A000035 n

end

end A032021.P4411275970669082989

/-!
# A032022: Number of compositions (ordered partitions) of n into distinct parts >= 2.

The programs for A032022, there is no canonical definition to state claims against.
-/

/-! ## A032022.P7443504502015823878

`A339163(n)+A339101(n)`
-/

namespace A032022.P7443504502015823878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339163 n + A339101 n

end

end A032022.P7443504502015823878

/-! ## A032022.P2131933481896666854

`A032020(n)-A339162(n)`
-/

namespace A032022.P2131933481896666854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n - A339162 n

end

end A032022.P2131933481896666854

/-! ## A032022.P8687033691764147587

`2*A032020(n)-A032006(n)`
-/

namespace A032022.P8687033691764147587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032020 n - A032006 n

end

end A032022.P8687033691764147587

/-! ## A032022.P18401504991534625747

`A339102(n)+A339164(n)+A339163(n)`
-/

namespace A032022.P18401504991534625747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339102 n + (A339164 n + A339163 n)

end

end A032022.P18401504991534625747

/-! ## A032022.P1964726493093023097

`A032020(n)-(A032006(n)-(A216695(n)+1))`
-/

namespace A032022.P1964726493093023097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n - (A032006 n - (A216695 n + 1))

end

end A032022.P1964726493093023097

/-! ## A032022.P861917695629292430

`A032140(n+1)-A032153(n+1)`
-/

namespace A032022.P861917695629292430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032140 (n + 1) - A032153 (n + 1)

end

end A032022.P861917695629292430

/-! ## A032022.P14431366001180628758

`A032153(n+1)-A032155(n+1)`
-/

namespace A032022.P14431366001180628758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032153 (n + 1) - A032155 (n + 1)

end

end A032022.P14431366001180628758

/-! ## A032022.P12211290175687523856

`(A032140(n+1)-A032155(n+1))/2`
-/

namespace A032022.P12211290175687523856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032140 (n + 1) - A032155 (n + 1) : ℚ) / 2

end

end A032022.P12211290175687523856

/-! ## A032022.P9082102044968490207

`A032020(n)-(A032157(n+1)-A032140(n+1))`
-/

namespace A032022.P9082102044968490207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n - (A032157 (n + 1) - A032140 (n + 1))

end

end A032022.P9082102044968490207

/-!
# A032023: "AGK" (ordered, elements, unlabeled) transform of 2,2,2,2...

The programs for A032023, there is no canonical definition to state claims against.
-/

/-! ## A032023.P8860959995590807552

`∑[2*Δ[A032061(n)]]`
-/

namespace A032023.P8860959995590807552
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032061 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032023.P8860959995590807552

/-! ## A032023.P3351354831032304891

`2*(A032061(1+n)-1)`
-/

namespace A032023.P3351354831032304891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A032061 (1 + n) - 1)

end

end A032023.P3351354831032304891

/-! ## A032023.P15198487165637485120

`∑[A004277(Δ[A032061(n)])]`
-/

namespace A032023.P15198487165637485120
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032061 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032023.P15198487165637485120

/-! ## A032023.P16309777014440741795

`∑[A005843(Δ[A032061(n)])]`
-/

namespace A032023.P16309777014440741795
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032061 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032023.P16309777014440741795

/-! ## A032023.P5932506720286395215

`∑[A064680(Δ[A032061(n)])]`
-/

namespace A032023.P5932506720286395215
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032061 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064680 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032023.P5932506720286395215

/-!
# A032024: "AGK" (ordered, elements, unlabeled) transform of 2,1,1,1,...

The programs for A032024, there is no canonical definition to state claims against.
-/

/-! ## A032024.P622624238000152619

`A072576(n)+Δ[A303664(n)]`
-/

namespace A032024.P622624238000152619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072576 n + (f1 (n + 1) - f1 n)

end

end A032024.P622624238000152619

/-! ## A032024.P784859013696668834

`A072576(n)+A032020(n+1)`
-/

namespace A032024.P784859013696668834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072576 n + A032020 (n + 1)

end

end A032024.P784859013696668834

/-! ## A032024.P2996212162257789573

`A072576(n)+A216695(n+1)+1`
-/

namespace A032024.P2996212162257789573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072576 n + (A216695 (n + 1) + 1)

end

end A032024.P2996212162257789573

/-! ## A032024.P5515266296500317

`A000045(n+1)+A072576(n)-A282694(n+1)`
-/

namespace A032024.P5515266296500317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A072576 n - A282694 (n + 1))

end

end A032024.P5515266296500317

/-! ## A032024.P8984478128103879986

`A242447(A000124(n+1))+A072576(n)`
-/

namespace A032024.P8984478128103879986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242447 (A000124 (n + 1)).toNat + A072576 n

end

end A032024.P8984478128103879986

/-! ## A032024.P8105595899349670315

`A243081(A034856(n+2))+A072576(n)`
-/

namespace A032024.P8105595899349670315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243081 (A034856 (n + 2)).toNat + A072576 n

end

end A032024.P8105595899349670315

/-! ## A032024.P17286527142055838657

`A243081(A055999(n)+4)+A072576(n)`
-/

namespace A032024.P17286527142055838657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243081 (A055999 n + 4).toNat + A072576 n

end

end A032024.P17286527142055838657

/-!
# A032025: "AGK" (ordered, elements, unlabeled) transform of 1,2,3,4...

The programs for A032025, there is no canonical definition to state claims against.
-/

/-! ## A032025.P13785046390393708342

`2*A032063(n+1)-(1+n)`
-/

namespace A032025.P13785046390393708342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032063 (n + 1) - (1 + n : ℤ)

end

end A032025.P13785046390393708342

/-! ## A032025.P6540804629305016770

`A001478(n+1)+2*A032063(n+1)`
-/

namespace A032025.P6540804629305016770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + 2 * A032063 (n + 1)

end

end A032025.P6540804629305016770

/-! ## A032025.P17501961494643181734

`A001489(n+1)+2*A032063(n+1)`
-/

namespace A032025.P17501961494643181734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (n + 1) + 2 * A032063 (n + 1)

end

end A032025.P17501961494643181734

/-! ## A032025.P8635795227006711390

`A001057(2*(n+1))+2*A032063(n+1)`
-/

namespace A032025.P8635795227006711390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (2 * (n + 1)) + 2 * A032063 (n + 1)

end

end A032025.P8635795227006711390

/-! ## A032025.P10088855298707424327

`A056951(∑[n]+1)+2*A032063(n+1)`
-/

namespace A032025.P10088855298707424327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056951 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + 2 * A032063 (n + 1)

end

end A032025.P10088855298707424327

/-!
# A032026: "AGK" (ordered, elements, unlabeled) transform of 1,3,5,7...

The programs for A032026, there is no canonical definition to state claims against.
-/

/-! ## A032026.P17703892784525219968

`2*A032064(n+1)-(2*n+1)`
-/

namespace A032026.P17703892784525219968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032064 (n + 1) - (2 * n + 1 : ℤ)

end

end A032026.P17703892784525219968

/-! ## A032026.P18249220669400870979

`A032064(n+1)+A032064(n+1)-A317439(n+1)`
-/

namespace A032026.P18249220669400870979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032064 (n + 1) + (A032064 (n + 1) - A317439 (n + 1))

end

end A032026.P18249220669400870979

/-!
# A032027: Number of planted planar trees (n+1 nodes) where any 2 subtrees extending from the same node are different.

The programs for A032027, there is no canonical definition to state claims against.
-/

/-! ## A032027.P2656118472972107636

`or(A193039(n), A308349(n+1))`
-/

namespace A032027.P2656118472972107636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A193039 n) (A308349 (n + 1))

end

end A032027.P2656118472972107636

/-! ## A032027.P14391990412199094143

`or(A032009(n+1), A308349(n+1))`
-/

namespace A032027.P14391990412199094143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A032009 (n + 1)) (A308349 (n + 1))

end

end A032027.P14391990412199094143

/-! ## A032027.P18412834399304213781

`A318921(n)+A318229(A028310(n))`
-/

namespace A032027.P18412834399304213781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318921 n + A318229 (A028310 n).toNat

end

end A032027.P18412834399304213781

/-! ## A032027.P306795596242449836

`or(A058398(A073617(n)), A193039(n))`
-/

namespace A032027.P306795596242449836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A058398 (A073617 n).toNat) (A193039 n)

end

end A032027.P306795596242449836

/-! ## A032027.P3002857618502448011

`or(A027023(n), A318229(A028310(n)))`
-/

namespace A032027.P3002857618502448011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A027023 n) (A318229 (A028310 n).toNat)

end

end A032027.P3002857618502448011

/-!
# A032028: Number of rooted planar trees (n+1 nodes) where any 2 subtrees extending from same node are different.

The programs for A032028, there is no canonical definition to state claims against.
-/

/-! ## A032028.P14971746647605840797

`A005041(A177544(abs(1-n)))`
-/

namespace A032028.P14971746647605840797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (A177544 |1 - (n : ℤ)|.toNat).toNat

end

end A032028.P14971746647605840797

/-! ## A032028.P2116899067957289284

`A025902(n)+Δ[A013588(n+1)]`
-/

namespace A032028.P2116899067957289284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025902 n + (f1 (n + 1) - f1 n)

end

end A032028.P2116899067957289284

/-! ## A032028.P5641389077530460093

`A029425(n)+Δ[A013588(n+1)]`
-/

namespace A032028.P5641389077530460093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029425 n + (f1 (n + 1) - f1 n)

end

end A032028.P5641389077530460093

/-! ## A032028.P12427487760253048433

`A264442(n)+Δ[A013588(n+1)]`
-/

namespace A032028.P12427487760253048433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264442 n + (f1 (n + 1) - f1 n)

end

end A032028.P12427487760253048433

/-! ## A032028.P14446820884738509292

`A284013(A309148(n+2))+A077003(A001104(n+1))`
-/

namespace A032028.P14446820884738509292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284013 (A309148 (n + 2)).toNat + A077003 (A001104 (n + 1)).toNat

end

end A032028.P14446820884738509292

/-!
# A032029: Shifts left twice under "AGK" (ordered, elements, unlabeled) transform.

The programs for A032029, there is no canonical definition to state claims against.
-/

/-! ## A032029.P9810974397672964685

`or(1, A004788(A153931(n)))`
-/

namespace A032029.P9810974397672964685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A004788 (A153931 n).toNat)

end

end A032029.P9810974397672964685

/-! ## A032029.P8831339467515691025

`or(1, A095861(A166198(n)))`
-/

namespace A032029.P8831339467515691025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A095861 (A166198 n).toNat)

end

end A032029.P8831339467515691025

/-! ## A032029.P17477348499608535321

`A309288(A154627(n)%A080040(n))`
-/

namespace A032029.P17477348499608535321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309288 (Int.tmod (A154627 n) (A080040 n)).toNat

end

end A032029.P17477348499608535321

/-! ## A032029.P17833956168303952316

`or(A128084(n), A157454(A042483(n)))`
-/

namespace A032029.P17833956168303952316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A128084 n) (A157454 (A042483 n).toNat)

end

end A032029.P17833956168303952316

/-!
# A032030: Number of series-reduced planted planar trees with n leaves of 2 colors where any 2 subtrees extending from the same node are different.

The programs for A032030, there is no canonical definition to state claims against.
-/

/-! ## A032030.P7400653110427840501

`A171462(A346626(n)+A001221(n+3)+1)`
-/

namespace A032030.P7400653110427840501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171462 (A346626 n + A001221 (n + 3) + 1).toNat

end

end A032030.P7400653110427840501

/-!
# A032031: Triple factorial numbers: (3n)!!! = 3^n*n!.

The programs for A032031, the canonical program `A032031.P13727891932517305363` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032031 has offset 0).

The definition of A032031 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n*n!` (program `A032031.P13727891932517305363`, by `A032031.P13727891932517305363.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A032031.P13727891932517305363

`3^n*n!`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032031

/-- `3^n*n!` -/
def P13727891932517305363.Spec : Prop :=
  ∀ n, (P13727891932517305363.a n : ℤ) = A032031 n

theorem P13727891932517305363.correct : P13727891932517305363.Spec := by
  intro n
  simp only [A032031]

end A032031

/-! ## A032031.P6091240423025003289

`3*n*a(n-1)` with `a(0)=1`
-/

namespace A032031.P6091240423025003289
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * n * a (n - 1)

end

end A032031.P6091240423025003289

namespace A032031

/-- `3*n*a(n-1)` -/
def P6091240423025003289.Spec : Prop :=
  ∀ n, (P6091240423025003289.a n : ℤ) = A032031 n

end A032031

/-! ## A032031.P15151874641483850369

`∏[floor(3/acot(n))]`
-/

namespace A032031.P15151874641483850369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032031.P15151874641483850369

namespace A032031

/-- `∏[floor(3/acot(n))]` -/
def P15151874641483850369.Spec : Prop :=
  ∀ n, P15151874641483850369.a n = A032031 n

end A032031

/-! ## A032031.P3978822426295090512

`∏[record[3+T(n-1,k+1)]]` with `a(0)=1`
-/

namespace A032031.P3978822426295090512
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  3 + SequenceMachineLib.triUpRight f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032031.P3978822426295090512

namespace A032031

/-- `∏[record[3+T(n-1,k+1)]]` -/
def P3978822426295090512.Spec : Prop :=
  ∀ n, (P3978822426295090512.a n : ℤ) = A032031 n

end A032031

/-! ## A032031.P11637984736257487618

`n!/3^-n`
-/

namespace A032031.P11637984736257487618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (3 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A032031.P11637984736257487618

namespace A032031

/-- `n!/3^-n` -/
def P11637984736257487618.Spec : Prop :=
  ∀ n, P11637984736257487618.a n = (A032031 n : ℚ)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P11637984736257487618.correct : P11637984736257487618.Spec := by
  intro n
  simp only [A032031, Nat.add_sub_cancel, A032031.P11637984736257487618.a, A032031.P13727891932517305363.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A032031

/-! ## A032031.P16316685214263025515

`∏[ceil(3/acot(n))-1]`
-/

namespace A032031.P16316685214263025515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 / SequenceMachineLib.acot (n : ℝ)⌉ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032031.P16316685214263025515

namespace A032031

/-- `∏[ceil(3/acot(n))-1]` -/
def P16316685214263025515.Spec : Prop :=
  ∀ n, P16316685214263025515.a n = A032031 n

end A032031

/-! ## A032031.P15119213329191077956

`∏[round(1/acot(3*n))]`
-/

namespace A032031.P15119213329191077956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (3 * n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032031.P15119213329191077956

namespace A032031

/-- `∏[round(1/acot(3*n))]` -/
def P15119213329191077956.Spec : Prop :=
  ∀ n, P15119213329191077956.a n = A032031 n

end A032031

/-! ## A032031.P16658536904934672379

`∏[fp[cot(3/(n+1))]]`
-/

namespace A032031.P16658536904934672379
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cot (3 / (n + 1 : ℚ) : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032031.P16658536904934672379

namespace A032031

/-- `∏[fp[cot(3/(n+1))]]` -/
def P16658536904934672379.Spec : Prop :=
  ∀ n, (P16658536904934672379.a n : ℤ) = A032031 n

end A032031

/-! ## A032031.P5295072747821048556

`∏[floor(acot(n))+3*n]`
-/

namespace A032031.P5295072747821048556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋ + (3 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032031.P5295072747821048556

namespace A032031

/-- `∏[floor(acot(n))+3*n]` -/
def P5295072747821048556.Spec : Prop :=
  ∀ n, P5295072747821048556.a n = A032031 n

end A032031

/-! ## A032031.P2739362878819544080

`∏[gcd(3*n, floor(acot(n)))]`
-/

namespace A032031.P2739362878819544080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (3 * n : ℤ) ⌊SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032031.P2739362878819544080

namespace A032031

/-- `∏[gcd(3*n, floor(acot(n)))]` -/
def P2739362878819544080.Spec : Prop :=
  ∀ n, (P2739362878819544080.a n : ℤ) = A032031 n

end A032031

/-!
# A032032: Number of ways to partition n labeled elements into sets of sizes of at least 2 and order the sets.

The programs for A032032, there is no canonical definition to state claims against.
-/

/-! ## A032032.P5469158160661343407

`A187784(∑[n])`
-/

namespace A032032.P5469158160661343407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187784 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A032032.P5469158160661343407

/-! ## A032032.P14898655349320803339

`A050375(A098719(n+1))`
-/

namespace A032032.P14898655349320803339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050375 (A098719 (n + 1)).toNat

end

end A032032.P14898655349320803339

/-! ## A032032.P14903211462964044631

`A191990(A285003(n+1))`
-/

namespace A032032.P14903211462964044631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191990 (A285003 (n + 1)).toNat

end

end A032032.P14903211462964044631

/-!
# A032033: Stirling transform of A032031.

The programs for A032033, the canonical program `A032033.P1330840140091600443` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032033 has offset 0).

The definition of A032033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032033.P1330840140091600443

`∑{#}[n, A131689(C(n+1, 2)+#)*3^#]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A032033

/-- `∑{#}[n, A131689(C(n+1, 2)+#)*3^#]` -/
def P1330840140091600443.Spec : Prop :=
  ∀ n, P1330840140091600443.a n = A032033 n

theorem P1330840140091600443.correct : P1330840140091600443.Spec := by
  intro n
  simp only [A032033]

end A032033

/-! ## A032033.P12019982164296965909

`ceil(A032183(1+n)/4)`
-/

namespace A032033.P12019982164296965909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032183 (1 + n) : ℚ) / 4⌉

end

end A032033.P12019982164296965909

namespace A032033

/-- `ceil(A032183(1+n)/4)` -/
def P12019982164296965909.Spec : Prop :=
  ∀ n, P12019982164296965909.a n = A032033 n

end A032033

/-! ## A032033.P13177594115343361196

`ceil(3/4*A201354(n))`
-/

namespace A032033.P13177594115343361196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) / 4 * (A201354 n : ℚ)⌉

end

end A032033.P13177594115343361196

namespace A032033

/-- `ceil(3/4*A201354(n))` -/
def P13177594115343361196.Spec : Prop :=
  ∀ n, P13177594115343361196.a n = A032033 n

end A032033

/-! ## A032033.P8021423786542227664

`floor((A032183(n+1)+1)/2)/2`
-/

namespace A032033.P8021423786542227664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(A032183 (n + 1) + 1 : ℚ) / 2⌋ : ℚ) / 2

end

end A032033.P8021423786542227664

namespace A032033

/-- `floor((A032183(n+1)+1)/2)/2` -/
def P8021423786542227664.Spec : Prop :=
  ∀ n, P8021423786542227664.a n = (A032033 n : ℚ)

end A032033

/-! ## A032033.P17065353128934213985

`dr(A002001(n))*A050352(n)`
-/

namespace A032033.P17065353128934213985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (A002001 n) : ℤ) * A050352 n

end

end A032033.P17065353128934213985

namespace A032033

/-- `dr(A002001(n))*A050352(n)` -/
def P17065353128934213985.Spec : Prop :=
  ∀ n, P17065353128934213985.a n = A032033 n

end A032033

/-! ## A032033.P16868870982545309388

`dr(A123227(n))*A050352(n)`
-/

namespace A032033.P16868870982545309388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (A123227 n) : ℤ) * A050352 n

end

end A032033.P16868870982545309388

namespace A032033

/-- `dr(A123227(n))*A050352(n)` -/
def P16868870982545309388.Spec : Prop :=
  ∀ n, P16868870982545309388.a n = A032033 n

end A032033

/-! ## A032033.P17290031350093202075

`(A198767(n)-1)%5*A050352(n)`
-/

namespace A032033.P17290031350093202075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198767 n - 1) 5 * A050352 n

end

end A032033.P17290031350093202075

namespace A032033

/-- `(A198767(n)-1)%5*A050352(n)` -/
def P17290031350093202075.Spec : Prop :=
  ∀ n, P17290031350093202075.a n = A032033 n

end A032033

/-! ## A032033.P2940152952636918186

`A048691(A006005(n+1))*A050352(n)`
-/

namespace A032033.P2940152952636918186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048691 (A006005 (n + 1)).toNat * A050352 n

end

end A032033.P2940152952636918186

namespace A032033

/-- `A048691(A006005(n+1))*A050352(n)` -/
def P2940152952636918186.Spec : Prop :=
  ∀ n, P2940152952636918186.a n = A032033 n

end A032033

/-! ## A032033.P295883531198934177

`A006530(A187778(n+1))*A050352(n)`
-/

namespace A032033.P295883531198934177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A187778 (n + 1)).toNat * A050352 n

end

end A032033.P295883531198934177

namespace A032033

/-- `A006530(A187778(n+1))*A050352(n)` -/
def P295883531198934177.Spec : Prop :=
  ∀ n, P295883531198934177.a n = A032033 n

end A032033

/-! ## A032033.P550333682053110102

`A020639(A316320(2*n))*A050352(n)`
-/

namespace A032033.P550333682053110102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A316320 (2 * n)).toNat * A050352 n

end

end A032033.P550333682053110102

namespace A032033

/-- `A020639(A316320(2*n))*A050352(n)` -/
def P550333682053110102.Spec : Prop :=
  ∀ n, P550333682053110102.a n = A032033 n

end A032033

/-!
# A032034: Shifts left under "AIJ" (ordered, indistinct, labeled) transform.

The programs for A032034, there is no canonical definition to state claims against.
-/

/-! ## A032034.P3512352100838755923

`2*A032188(n+1)`
-/

namespace A032034.P3512352100838755923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032188 (n + 1)

end

end A032034.P3512352100838755923

/-! ## A032034.P13376964292755258017

`lcm(2, A112487(n))`
-/

namespace A032034.P13376964292755258017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A112487 n)

end

end A032034.P13376964292755258017

/-! ## A032034.P7332256332984664536

`A112487(n%((2*n-3)*4*a(n-1)/2))` with `a(0)=2`
-/

namespace A032034.P7332256332984664536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A112487 (Int.tmod (n : ℤ) (SequenceMachineLib.roundAway ((((2 * n : ℤ) - 3) * (4 * a (n - 1)) : ℚ) / 2))).toNat

end

end A032034.P7332256332984664536

/-! ## A032034.P18079050394481655159

`A054977(n)*A112487(n)`
-/

namespace A032034.P18079050394481655159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A112487 n

end

end A032034.P18079050394481655159

/-!
# A032035: Number of increasing rooted 2,3 cacti (triangular cacti with bridges) with n-1 nodes.

The programs for A032035, there is no canonical definition to state claims against.
-/

/-! ## A032035.P544837036510670415

`exp(a(n-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3, a(4)=13, a(5)=77, a(6)=573`
-/

namespace A032035.P544837036510670415
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 1, 1, 3, 13, 77, 573] fun n a =>
  Real.exp (a (n - 1))

end

end A032035.P544837036510670415

/-! ## A032035.P13690186949573801641

`A194990(A037143(n!))`
-/

namespace A032035.P13690186949573801641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194990 (A037143 (Nat.factorial n)).toNat

end

end A032035.P13690186949573801641

/-! ## A032035.P3449082340468927941

`A187180(A003659(n+1))`
-/

namespace A032035.P3449082340468927941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187180 (A003659 (n + 1)).toNat

end

end A032035.P3449082340468927941

/-!
# A032036: Shifts left 3 places under "AIJ" (ordered, indistinct, labeled) transform.

The programs for A032036, there is no canonical definition to state claims against.
-/

/-! ## A032036.P7001085994881384503

`A347647(A213722(n))`
-/

namespace A032036.P7001085994881384503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347647 (A213722 n).toNat

end

end A032036.P7001085994881384503

/-! ## A032036.P18100878015414405743

`or(1, A032634(A075834(n)))`
-/

namespace A032036.P18100878015414405743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A032634 (A075834 n).toNat)

end

end A032036.P18100878015414405743

/-! ## A032036.P13318976222939742102

`or(1, A059995(∑[A263688(n)]))`
-/

namespace A032036.P13318976222939742102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263688 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A059995 (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A032036.P13318976222939742102

/-!
# A032037: Doubles (index 2+) under "AIJ" (ordered, indistinct, labeled) transform.

The programs for A032037, the canonical program `A032037.P6282549882592970735` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032037 has offset 1).

The definition of A032037 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032037.P6282549882592970735

`3*(2*(n+1)-3)*a(n-1)-n*(n-2)*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032037

/-- `3*(2*(n+1)-3)*a(n-1)-n*(n-2)*a(n-2)` -/
def P6282549882592970735.Spec : Prop :=
  ∀ n, P6282549882592970735.a n = A032037 (n + 1)

theorem P6282549882592970735.correct : P6282549882592970735.Spec := by
  intro n
  simp only [A032037, Nat.add_sub_cancel]

end A032037

/-! ## A032037.P5774202874620869192

`(n+1)!*A001003(n)`
-/

namespace A032037.P5774202874620869192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A001003 n

end

end A032037.P5774202874620869192

namespace A032037

/-- `(n+1)!*A001003(n)` -/
def P5774202874620869192.Spec : Prop :=
  ∀ n, P5774202874620869192.a n = A032037 (n + 1)

end A032037

/-! ## A032037.P13735309372893447411

`n!*A176479(n)`
-/

namespace A032037.P13735309372893447411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A176479 n

end

end A032037.P13735309372893447411

namespace A032037

/-- `n!*A176479(n)` -/
def P13735309372893447411.Spec : Prop :=
  ∀ n, P13735309372893447411.a n = A032037 (n + 1)

end A032037

/-! ## A032037.P17979259982991340064

`A052716(1+n)/2`
-/

namespace A032037.P17979259982991340064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052716 (1 + n) : ℚ) / 2

end

end A032037.P17979259982991340064

namespace A032037

/-- `A052716(1+n)/2` -/
def P17979259982991340064.Spec : Prop :=
  ∀ n, P17979259982991340064.a n = (A032037 (n + 1) : ℚ)

end A032037

/-! ## A032037.P11436902162097762145

`∑[floor(Δ[A052716(n)/2])]`
-/

namespace A032037.P11436902162097762145
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052716 n : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f2 (n + 1) - f2 n⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032037.P11436902162097762145

namespace A032037

/-- `∑[floor(Δ[A052716(n)/2])]` -/
def P11436902162097762145.Spec : Prop :=
  ∀ n, P11436902162097762145.a n = A032037 (n + 1)

end A032037

/-! ## A032037.P6795142667469643468

`(n+1)!*A186826(∑[n])`
-/

namespace A032037.P6795142667469643468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A186826 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A032037.P6795142667469643468

namespace A032037

/-- `(n+1)!*A186826(∑[n])` -/
def P6795142667469643468.Spec : Prop :=
  ∀ n, P6795142667469643468.a n = A032037 (n + 1)

end A032037

/-! ## A032037.P14358042592671421147

`round((n+1)!/2)*A006318(n)`
-/

namespace A032037.P14358042592671421147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.factorial (n + 1) : ℚ) / 2) * A006318 n

end

end A032037.P14358042592671421147

namespace A032037

/-- `round((n+1)!/2)*A006318(n)` -/
def P14358042592671421147.Spec : Prop :=
  ∀ n, P14358042592671421147.a n = A032037 (n + 1)

end A032037

/-! ## A032037.P2208608936758872007

`record[A047920(n)]*A001003(n)`
-/

namespace A032037.P2208608936758872007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A001003 n

end

end A032037.P2208608936758872007

namespace A032037

/-- `record[A047920(n)]*A001003(n)` -/
def P2208608936758872007.Spec : Prop :=
  ∀ n, P2208608936758872007.a n = A032037 (n + 1)

end A032037

/-! ## A032037.P16417481689319833343

`record[A047922(n)]*A001003(n)`
-/

namespace A032037.P16417481689319833343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047922 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A001003 n

end

end A032037.P16417481689319833343

namespace A032037

/-- `record[A047922(n)]*A001003(n)` -/
def P16417481689319833343.Spec : Prop :=
  ∀ n, P16417481689319833343.a n = A032037 (n + 1)

end A032037

/-! ## A032037.P11418901897027730440

`record[A084938(n)]*A001003(n)`
-/

namespace A032037.P11418901897027730440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A001003 n

end

end A032037.P11418901897027730440

namespace A032037

/-- `record[A084938(n)]*A001003(n)` -/
def P11418901897027730440.Spec : Prop :=
  ∀ n, P11418901897027730440.a n = A032037 (n + 1)

end A032037

/-!
# A032038: "BFJ" (reversible, size, labeled) transform of 2,2,2,2...

The programs for A032038, there is no canonical definition to state claims against.
-/

/-! ## A032038.P10583896446878102525

`floor(A032000(n)/2)+1`
-/

namespace A032038.P10583896446878102525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A032000 n : ℚ) / 2⌋ + 1

end

end A032038.P10583896446878102525

/-! ## A032038.P6821008474655818811

`(A040000(n)+A032000(n))/2`
-/

namespace A032038.P6821008474655818811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A040000 n + A032000 n : ℚ) / 2

end

end A032038.P6821008474655818811

/-! ## A032038.P12954655098166158455

`(A046132(n+1)%3+A032000(n))/2`
-/

namespace A032038.P12954655098166158455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A046132 (n + 1)) 3 + A032000 n : ℚ) / 2

end

end A032038.P12954655098166158455

/-! ## A032038.P5670866666709218268

`(A032000(n)+A000034(A004273(n)))/2`
-/

namespace A032038.P5670866666709218268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032000 n + A000034 (A004273 n).toNat : ℚ) / 2

end

end A032038.P5670866666709218268

/-!
# A032039: "BFJ" (reversible, size, labeled) transform of 2,1,1,1...

The programs for A032039, there is no canonical definition to state claims against.
-/

/-! ## A032039.P10086276466726322531

`floor(A032001(n)/2)+1`
-/

namespace A032039.P10086276466726322531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A032001 n : ℚ) / 2⌋ + 1

end

end A032039.P10086276466726322531

/-! ## A032039.P1448312844762458237

`A032011(n)+1-A032051(n)`
-/

namespace A032039.P1448312844762458237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032011 n + (1 - A032051 n)

end

end A032039.P1448312844762458237

/-! ## A032039.P324646415177826614

`2*A032049(n)-A032051(n)`
-/

namespace A032039.P324646415177826614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032049 n - A032051 n

end

end A032039.P324646415177826614

/-! ## A032039.P16726797470008407502

`2*A032049(n)-ceil(A032013(n)/2)`
-/

namespace A032039.P16726797470008407502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032049 n - ⌈(A032013 n : ℚ) / 2⌉

end

end A032039.P16726797470008407502

/-! ## A032039.P16458511400225879061

`ceil(cosh(log(A032001(n))))`
-/

namespace A032039.P16458511400225879061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (A032001 n : ℝ))⌉

end

end A032039.P16458511400225879061

/-!
# A032040: "BFJ" (reversible, size, labeled) transform of 1,2,3,4...

The programs for A032040, there is no canonical definition to state claims against.
-/

/-! ## A032040.P4973068885022330015

`ceil((A032002(n)+n)/2)`
-/

namespace A032040.P4973068885022330015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032002 n + (n : ℤ) : ℚ) / 2⌉

end

end A032040.P4973068885022330015

/-! ## A032040.P16058170476904195802

`(A032002(n)+A028310(n))/2`
-/

namespace A032040.P16058170476904195802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032002 n + A028310 n : ℚ) / 2

end

end A032040.P16058170476904195802

/-! ## A032040.P12157692250319335898

`(A032002(n)+n)/A040000(n)`
-/

namespace A032040.P12157692250319335898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032002 n + (n : ℤ) : ℚ) / (A040000 n : ℚ)

end

end A032040.P12157692250319335898

/-! ## A032040.P16123986081627026869

`(A032002(A000038(n)+n)+n)/2`
-/

namespace A032040.P16123986081627026869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032002 (A000038 n + (n : ℤ)).toNat + (n : ℤ) : ℚ) / 2

end

end A032040.P16123986081627026869

/-! ## A032040.P9678475208662583714

`(A032002(n*a(A037830(n+1)))+n)/2` with `a(0)=1, a(1)=1`
-/

namespace A032040.P9678475208662583714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (A032002 (SequenceMachineLib.roundAway ((n : ℚ) * a (A037830 (n + 1)).toNat)).toNat + (n : ℤ) : ℚ) / 2

end

end A032040.P9678475208662583714

/-!
# A032041: "BFJ" (reversible, size, labeled) transform of 1,3,5,7...

The programs for A032041, there is no canonical definition to state claims against.
-/

/-! ## A032041.P9369697843805096419

`(A032003(n)+A004273(n))/A040000(n)`
-/

namespace A032041.P9369697843805096419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032003 n + A004273 n : ℚ) / (A040000 n : ℚ)

end

end A032041.P9369697843805096419

/-! ## A032041.P14584662066142325155

`A003602(A032003(n)+A004275(n))`
-/

namespace A032041.P14584662066142325155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A032003 n + A004275 n).toNat

end

end A032041.P14584662066142325155

/-! ## A032041.P7655881651823362475

`A004525(A032003(n)+A004273(n))`
-/

namespace A032041.P7655881651823362475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A032003 n + A004273 n).toNat

end

end A032041.P7655881651823362475

/-!
# A032042: Shifts left under "BFJ" (reversible, size, labeled) transform.

The programs for A032042, there is no canonical definition to state claims against.
-/

/-! ## A032042.P16929399207304116491

`A032056(∑[(1-∑{digits}[n+2, #]+n)²])`
-/

namespace A032042.P16929399207304116491
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) + (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A032042.P16929399207304116491

/-! ## A032042.P519942385429409299

`A032056(n+1)^(1-∑{digits}[n+2, #]+n)²`
-/

namespace A032042.P519942385429409299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032056 (n + 1) : ℚ) ^ ((1 - ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) + (n : ℤ)) ^ 2 : ℤ)

end

end A032042.P519942385429409299

/-! ## A032042.P17243237514273450547

`A288469(A032056(n+1))`
-/

namespace A032042.P17243237514273450547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288469 (A032056 (n + 1)).toNat

end

end A032042.P17243237514273450547

/-!
# A032043: "BFK" (reversible, size, unlabeled) transform of 2,2,2,2...

The programs for A032043, there is no canonical definition to state claims against.
-/

/-! ## A032043.P17955795897410246024

`floor(A032005(n)/2)+1`
-/

namespace A032043.P17955795897410246024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A032005 n : ℚ) / 2⌋ + 1

end

end A032043.P17955795897410246024

/-! ## A032043.P13918018712238218517

`A397660(n)+A057427(n)`
-/

namespace A032043.P13918018712238218517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397660 n + A057427 n

end

end A032043.P13918018712238218517

/-! ## A032043.P4294007807238483716

`A397660(n)-A057428(n)`
-/

namespace A032043.P4294007807238483716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397660 n - A057428 n

end

end A032043.P4294007807238483716

/-! ## A032043.P15014229388771378487

`A040000(n)*A351639(n)`
-/

namespace A032043.P15014229388771378487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A351639 n

end

end A032043.P15014229388771378487

/-! ## A032043.P16528607963553185803

`A036453(n+1)*A351639(n)`
-/

namespace A032043.P16528607963553185803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A351639 n

end

end A032043.P16528607963553185803

/-! ## A032043.P12267571382062954524

`(A040000(n)+A032005(n))/2`
-/

namespace A032043.P12267571382062954524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A040000 n + A032005 n : ℚ) / 2

end

end A032043.P12267571382062954524

/-! ## A032043.P3388516286621976681

`(A036453(n+1)+A032005(n))/2`
-/

namespace A032043.P3388516286621976681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036453 (n + 1) + A032005 n : ℚ) / 2

end

end A032043.P3388516286621976681

/-! ## A032043.P5744336753836754876

`(A032005(n)+A000034(A004273(n)))/2`
-/

namespace A032043.P5744336753836754876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032005 n + A000034 (A004273 n).toNat : ℚ) / 2

end

end A032043.P5744336753836754876

/-! ## A032043.P6761437784423515505

`A032005(n)/A040000(n)-A057428(n)`
-/

namespace A032043.P6761437784423515505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032005 n : ℚ) / (A040000 n : ℚ) - (A057428 n : ℚ)

end

end A032043.P6761437784423515505

/-!
# A032044: "BFK" (reversible, size, unlabeled) transform of 2,1,1,1...

The programs for A032044, there is no canonical definition to state claims against.
-/

/-! ## A032044.P7116978827146003281

`ceil(cosh(log(A032006(n))))`
-/

namespace A032044.P7116978827146003281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (A032006 n : ℝ))⌉

end

end A032044.P7116978827146003281

/-! ## A032044.P8584492122371634138

`ceil(A032006(n)/A329683(n))`
-/

namespace A032044.P8584492122371634138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032006 n : ℚ) / (A329683 n : ℚ)⌉

end

end A032044.P8584492122371634138

/-! ## A032044.P7737244108699178261

`A032020(n)+1-A032060(n)`
-/

namespace A032044.P7737244108699178261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n + (1 - A032060 n)

end

end A032044.P7737244108699178261

/-! ## A032044.P2399290414520892799

`A216695(n)+2-A032060(n)`
-/

namespace A032044.P2399290414520892799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216695 n + 2 - A032060 n

end

end A032044.P2399290414520892799

/-! ## A032044.P16800866955536034122

`2*A032058(n)-A032060(n)`
-/

namespace A032044.P16800866955536034122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032058 n - A032060 n

end

end A032044.P16800866955536034122

/-! ## A032044.P8950287752680329303

`A032020(n)+1-ceil(A032022(n)/2)`
-/

namespace A032044.P8950287752680329303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n + 1 - ⌈(A032022 n : ℚ) / 2⌉

end

end A032044.P8950287752680329303

/-! ## A032044.P6071982114268585151

`2*A032058(n)-ceil(A032022(n)/2)`
-/

namespace A032044.P6071982114268585151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032058 n - ⌈(A032022 n : ℚ) / 2⌉

end

end A032044.P6071982114268585151

/-! ## A032044.P10043113077844285388

`1-A032060(n)-(A261982(n)-A011782(n))`
-/

namespace A032044.P10043113077844285388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A032060 n - (A261982 n - A011782 n)

end

end A032044.P10043113077844285388

/-!
# A032045: "BFK" (reversible, size, unlabeled) transform of 1,2,3,4...

The programs for A032045, there is no canonical definition to state claims against.
-/

/-! ## A032045.P5278083810219896426

`ceil((A032007(n)+n)/2)`
-/

namespace A032045.P5278083810219896426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032007 n + (n : ℤ) : ℚ) / 2⌉

end

end A032045.P5278083810219896426

/-! ## A032045.P2723517637513310726

`(A032007(n)+A028310(n))/2`
-/

namespace A032045.P2723517637513310726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032007 n + A028310 n : ℚ) / 2

end

end A032045.P2723517637513310726

/-! ## A032045.P18202539949334117448

`(A032007(n)+n)/A040000(n)`
-/

namespace A032045.P18202539949334117448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032007 n + (n : ℤ) : ℚ) / (A040000 n : ℚ)

end

end A032045.P18202539949334117448

/-! ## A032045.P14366665653942265485

`(A065033(2*n)+A032007(n))/2`
-/

namespace A032045.P14366665653942265485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065033 (2 * n) + A032007 n : ℚ) / 2

end

end A032045.P14366665653942265485

/-! ## A032045.P5421807250549541812

`(A032007(n)+n)/A036453(n+1)`
-/

namespace A032045.P5421807250549541812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032007 n + (n : ℤ) : ℚ) / (A036453 (n + 1) : ℚ)

end

end A032045.P5421807250549541812

/-!
# A032046: "BFK" (reversible, size, unlabeled) transform of 1,3,5,7...

The programs for A032046, there is no canonical definition to state claims against.
-/

/-! ## A032046.P1658515343942332165

`(A032008(n)+A004273(n))/A040000(n)`
-/

namespace A032046.P1658515343942332165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032008 n + A004273 n : ℚ) / (A040000 n : ℚ)

end

end A032046.P1658515343942332165

/-! ## A032046.P1271890512454848125

`(A032008(n)+A004273(n))/A036453(n+1)`
-/

namespace A032046.P1271890512454848125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032008 n + A004273 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A032046.P1271890512454848125

/-! ## A032046.P17810200703491018258

`(A032008(n)+A004273(n))/A020639(A103517(n))`
-/

namespace A032046.P17810200703491018258
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032008 n + A004273 n : ℚ) / (A020639 (A103517 n).toNat : ℚ)

end

end A032046.P17810200703491018258

/-! ## A032046.P8728117478021756951

`(A032008(n)+A004273(n))/A020639(A125514(n))`
-/

namespace A032046.P8728117478021756951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032008 n + A004273 n : ℚ) / (A020639 (A125514 n).toNat : ℚ)

end

end A032046.P8728117478021756951

/-! ## A032046.P11609857029306631524

`(A032008(n)+A004273(n))/A020639(A320191(n))`
-/

namespace A032046.P11609857029306631524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032008 n + A004273 n : ℚ) / (A020639 (A320191 n).toNat : ℚ)

end

end A032046.P11609857029306631524

/-! ## A032046.P2561276265274999082

`(A032008(n)+A004273(n))/A020639(A116882(n+1))`
-/

namespace A032046.P2561276265274999082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032008 n + A004273 n : ℚ) / (A020639 (A116882 (n + 1)).toNat : ℚ)

end

end A032046.P2561276265274999082

/-!
# A032047: Number of dyslexic planted planar trees with n+1 nodes where any 2 subtrees extending from the same node are different sizes.

The programs for A032047, there is no canonical definition to state claims against.
-/

/-! ## A032047.P3114365611995964449

`A325100(A352944(n))`
-/

namespace A032047.P3114365611995964449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325100 (A352944 n).toNat

end

end A032047.P3114365611995964449

/-! ## A032047.P14043993261829733209

`A262689(A208237(n)-A004526(n))`
-/

namespace A032047.P14043993261829733209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A208237 n - A004526 n).toNat

end

end A032047.P14043993261829733209

/-! ## A032047.P3939771572253414152

`round(A250120(A018025(n))/A315470(3*n+1))`
-/

namespace A032047.P3939771572253414152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A250120 (A018025 n).toNat : ℚ) / (A315470 (3 * n + 1) : ℚ))

end

end A032047.P3939771572253414152

/-! ## A032047.P11328896441522825700

`round(sqrt(A350827(n+4)/2))`
-/

namespace A032047.P11328896441522825700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((A350827 (n + 4) : ℚ) / 2 : ℝ))

end

end A032047.P11328896441522825700

/-! ## A032047.P8378370904285649870

`A168045(a(n-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A032047.P8378370904285649870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n a =>
  A168045 (a (n - 1)).toNat

end

end A032047.P8378370904285649870

/-!
# A032048: Number of dyslexic rooted planar trees with n nodes where any 2 subtrees extending from a node are of different sizes.

The programs for A032048, there is no canonical definition to state claims against.
-/

/-! ## A032048.P11362775593699772145

`A172471(A027610(n+1))`
-/

namespace A032048.P11362775593699772145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A027610 (n + 1)).toNat

end

end A032048.P11362775593699772145

/-! ## A032048.P13644850129326638745

`A172471(A371350(n+1))+1`
-/

namespace A032048.P13644850129326638745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A371350 (n + 1)).toNat + 1

end

end A032048.P13644850129326638745

/-! ## A032048.P5922102833526051272

`A257639(A272065(n)+A000110(n))`
-/

namespace A032048.P5922102833526051272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A272065 n + A000110 n).toNat

end

end A032048.P5922102833526051272

/-! ## A032048.P18332124068540099616

`A051889(A027071(n)-A107243(n))`
-/

namespace A032048.P18332124068540099616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (A027071 n - A107243 n).toNat

end

end A032048.P18332124068540099616

/-! ## A032048.P14470569223462774301

`A276581(A000111(n))-A239116(n)`
-/

namespace A032048.P14470569223462774301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (A000111 n).toNat - A239116 n

end

end A032048.P14470569223462774301

/-!
# A032049: "BGJ" (reversible, element, labeled) transform of 1,1,1,1...

The programs for A032049, there is no canonical definition to state claims against.
-/

/-! ## A032049.P12080757354384372672

`ceil(A032011(n)/2)`
-/

namespace A032049.P12080757354384372672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032011 n : ℚ) / 2⌉

end

end A032049.P12080757354384372672

/-! ## A032049.P5408526379877404305

`round(A032011(n)/A040000(n))`
-/

namespace A032049.P5408526379877404305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032011 n : ℚ) / (A040000 n : ℚ))

end

end A032049.P5408526379877404305

/-! ## A032049.P10154116631551074863

`(A032011(A028310(n))+1)/2`
-/

namespace A032049.P10154116631551074863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032011 (A028310 n).toNat + 1 : ℚ) / 2

end

end A032049.P10154116631551074863

/-! ## A032049.P12096632589922538506

`round(A032011(n)/A036453(n+1))`
-/

namespace A032049.P12096632589922538506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032011 n : ℚ) / (A036453 (n + 1) : ℚ))

end

end A032049.P12096632589922538506

/-! ## A032049.P8875095627911712986

`(A261836(∑[n]+n)+1)/2`
-/

namespace A032049.P8875095627911712986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261836 (∑ j ∈ Finset.range (n + 1), f1 j + n) + 1 : ℚ) / 2

end

end A032049.P8875095627911712986

/-! ## A032049.P16809184710510288052

`ceil(A261836(A000096(n))/2)`
-/

namespace A032049.P16809184710510288052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A261836 (A000096 n).toNat : ℚ) / 2⌉

end

end A032049.P16809184710510288052

/-!
# A032050: "BGJ" (reversible, element, labeled) transform of 1,0,1,0... (odds).

The programs for A032050, there is no canonical definition to state claims against.
-/

/-! ## A032050.P13378185996219435650

`ceil(A032012(n)/2)`
-/

namespace A032050.P13378185996219435650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032012 n : ℚ) / 2⌉

end

end A032050.P13378185996219435650

/-! ## A032050.P6113252790751581881

`round((A032012(n)+A000035(n))/2)`
-/

namespace A032050.P6113252790751581881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032012 n + A000035 n : ℚ) / 2)

end

end A032050.P6113252790751581881

/-! ## A032050.P9337793736253760855

`(A032012(n)+A000035(n))/A040000(n)`
-/

namespace A032050.P9337793736253760855
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032012 n + A000035 n : ℚ) / (A040000 n : ℚ)

end

end A032050.P9337793736253760855

/-! ## A032050.P3074758775402583322

`(A032012(n)+A000035(n))/2*A000038(n)!`
-/

namespace A032050.P3074758775402583322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032012 n + A000035 n : ℚ) / 2 * (Nat.factorial (A000038 n).toNat : ℚ)

end

end A032050.P3074758775402583322

/-! ## A032050.P11379222849392573734

`(A032012(n)+A000035(n))/A020639(A008253(n))`
-/

namespace A032050.P11379222849392573734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032012 n + A000035 n : ℚ) / (A020639 (A008253 n).toNat : ℚ)

end

end A032050.P11379222849392573734

/-! ## A032050.P928646213534644251

`(A032012(n)+A000035(n))/A020639(A008574(n))`
-/

namespace A032050.P928646213534644251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032012 n + A000035 n : ℚ) / (A020639 (A008574 n).toNat : ℚ)

end

end A032050.P928646213534644251

/-! ## A032050.P14799102633708402552

`(A032012(n)+A000035(n))/A020639(A278222(n))`
-/

namespace A032050.P14799102633708402552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032012 n + A000035 n : ℚ) / (A020639 (A278222 n).toNat : ℚ)

end

end A032050.P14799102633708402552

/-! ## A032050.P16662111836897602385

`(A032012(n)+A000035(n))/2*A001222(A137922(n+2))`
-/

namespace A032050.P16662111836897602385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032012 n + A000035 n : ℚ) / 2 * (A001222 (A137922 (n + 2)).toNat : ℚ)

end

end A032050.P16662111836897602385

/-!
# A032051: "BGJ" (reversible, element, labeled) transform of 0,1,1,1...

The programs for A032051, there is no canonical definition to state claims against.
-/

/-! ## A032051.P498996065143999507

`ceil(A032013(n)/2)`
-/

namespace A032051.P498996065143999507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032013 n : ℚ) / 2⌉

end

end A032051.P498996065143999507

/-! ## A032051.P640247838319819832

`round(A032013(n)/A040000(n))`
-/

namespace A032051.P640247838319819832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032013 n : ℚ) / (A040000 n : ℚ))

end

end A032051.P640247838319819832

/-! ## A032051.P14476970183794106957

`round((A032013(n)+A060510(n))/2)`
-/

namespace A032051.P14476970183794106957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032013 n + A060510 n : ℚ) / 2)

end

end A032051.P14476970183794106957

/-! ## A032051.P13625167630469762055

`2*A032049(n)-A032039(n)`
-/

namespace A032051.P13625167630469762055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032049 n - A032039 n

end

end A032051.P13625167630469762055

/-! ## A032051.P14793633823709875381

`A246425(A032013(n))`
-/

namespace A032051.P14793633823709875381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246425 (A032013 n).toNat

end

end A032051.P14793633823709875381

/-!
# A032052: "BGJ" (reversible, element, labeled) transform of 2,2,2,2...

The programs for A032052, there is no canonical definition to state claims against.
-/

/-! ## A032052.P10261654402588689431

`floor(A032014(n)/2)+1`
-/

namespace A032052.P10261654402588689431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A032014 n : ℚ) / 2⌋ + 1

end

end A032052.P10261654402588689431

/-! ## A032052.P6525298631167373191

`(A057427(n)+A032014(n)+1)/2`
-/

namespace A032052.P6525298631167373191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057427 n + (A032014 n + 1) : ℚ) / 2

end

end A032052.P6525298631167373191

/-! ## A032052.P16119646654403787788

`A032014(n)/2*A178334(n)+1`
-/

namespace A032052.P16119646654403787788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032014 n : ℚ) / 2 * (A178334 n : ℚ) + 1

end

end A032052.P16119646654403787788

/-! ## A032052.P14849288262002861828

`round((A032014(A004525(2*n))+1)/2)`
-/

namespace A032052.P14849288262002861828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032014 (A004525 (2 * n)).toNat + 1 : ℚ) / 2)

end

end A032052.P14849288262002861828

/-! ## A032052.P13105791681372540173

`round((A000035(n)+A032014(n)+1)/2)`
-/

namespace A032052.P13105791681372540173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000035 n + (A032014 n + 1) : ℚ) / 2)

end

end A032052.P13105791681372540173

/-!
# A032053: "BGJ" (reversible, element, labeled) transform of 2,1,1,1...

The programs for A032053, there is no canonical definition to state claims against.
-/

/-! ## A032053.P5701532558981164664

`floor(A032015(n)/2)+1`
-/

namespace A032053.P5701532558981164664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A032015 n : ℚ) / 2⌋ + 1

end

end A032053.P5701532558981164664

/-! ## A032053.P5847123626232398470

`A008619(A032015(n))`
-/

namespace A032053.P5847123626232398470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A032015 n).toNat

end

end A032053.P5847123626232398470

/-! ## A032053.P6862467289442045670

`A029578(A032015(n)+1)`
-/

namespace A032053.P6862467289442045670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A032015 n + 1).toNat

end

end A032053.P6862467289442045670

/-!
# A032054: "BGJ" (reversible, element, labeled) transform of 1,2,3,4...

The programs for A032054, there is no canonical definition to state claims against.
-/

/-! ## A032054.P10962332072997363722

`ceil((A032016(n)+n)/2)`
-/

namespace A032054.P10962332072997363722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032016 n + (n : ℤ) : ℚ) / 2⌉

end

end A032054.P10962332072997363722

/-! ## A032054.P5509813995389011999

`(A032016(floor(acot(n)²+n))+n)/2`
-/

namespace A032054.P5509813995389011999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032016 ⌊SequenceMachineLib.acot (n : ℝ) ^ 2 + (n : ℝ)⌋.toNat + (n : ℤ) : ℚ) / 2

end

end A032054.P5509813995389011999

/-! ## A032054.P2463176703841575306

`(A032016(n)+A028310(n))/2`
-/

namespace A032054.P2463176703841575306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032016 n + A028310 n : ℚ) / 2

end

end A032054.P2463176703841575306

/-! ## A032054.P2488319601410759125

`(A032016(n)+n)/A000032(C(2, n+2))`
-/

namespace A032054.P2488319601410759125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032016 n + (n : ℤ) : ℚ) / (A000032 (Nat.choose 2 (n + 2)) : ℚ)

end

end A032054.P2488319601410759125

/-! ## A032054.P17013019180745775900

`(A032016(n)+n)/A000032(floor(1/(n+1)))`
-/

namespace A032054.P17013019180745775900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032016 n + (n : ℤ) : ℚ) / (A000032 ⌊1 / (n + 1 : ℚ)⌋.toNat : ℚ)

end

end A032054.P17013019180745775900

/-! ## A032054.P14756955248551330935

`(A032016(n)+n)/A020639(A008574(n))`
-/

namespace A032054.P14756955248551330935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032016 n + (n : ℤ) : ℚ) / (A020639 (A008574 n).toNat : ℚ)

end

end A032054.P14756955248551330935

/-! ## A032054.P17031400030747291078

`(A032016(n)+n)/A020639(A006093(n+1))`
-/

namespace A032054.P17031400030747291078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032016 n + (n : ℤ) : ℚ) / (A020639 (A006093 (n + 1)).toNat : ℚ)

end

end A032054.P17031400030747291078

/-! ## A032054.P11447795569378837000

`(A032016(n)+n)/A020639(A000010(n+2))`
-/

namespace A032054.P11447795569378837000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032016 n + (n : ℤ) : ℚ) / (A020639 (A000010 (n + 2)).toNat : ℚ)

end

end A032054.P11447795569378837000

/-! ## A032054.P1180942526744949232

`(A032016(n)+n)/A020639(eq[2, A000005(n+1)])`
-/

namespace A032054.P1180942526744949232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032016 n + (n : ℤ) : ℚ) / (A020639 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ)

end

end A032054.P1180942526744949232

/-!
# A032055: "BGJ" (reversible, element, labeled) transform of 1,3,5,7...

The programs for A032055, there is no canonical definition to state claims against.
-/

/-! ## A032055.P2441861495203691470

`A004525(A032017(n)+A004273(n))`
-/

namespace A032055.P2441861495203691470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A032017 n + A004273 n).toNat

end

end A032055.P2441861495203691470

/-! ## A032055.P15399393410800037640

`A028310(n)+A004526(A032017(n))`
-/

namespace A032055.P15399393410800037640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + A004526 (A032017 n).toNat

end

end A032055.P15399393410800037640

/-! ## A032055.P6524276085684487991

`A152271(A151566(n)+A032017(n))`
-/

namespace A032055.P6524276085684487991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 (A151566 n + A032017 n).toNat

end

end A032055.P6524276085684487991

/-!
# A032057: Doubles (index 2+) under "BGJ" (reversible, element, labeled) transform.

The programs for A032057, there is no canonical definition to state claims against.
-/

/-! ## A032057.P16422227302782533168

`n!*A127567(n!)`
-/

namespace A032057.P16422227302782533168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A127567 (Nat.factorial n)

end

end A032057.P16422227302782533168

/-!
# A032058: "BGK" (reversible, element, unlabeled) transform of 1,1,1,1,...

The programs for A032058, there is no canonical definition to state claims against.
-/

/-! ## A032058.P12853754064201182731

`1/2*(A032020(n)+1)`
-/

namespace A032058.P12853754064201182731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A032020 n + 1 : ℚ)

end

end A032058.P12853754064201182731

/-! ## A032058.P12649867921603476015

`ceil(A032020(n)/2)`
-/

namespace A032058.P12649867921603476015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032020 n : ℚ) / 2⌉

end

end A032058.P12649867921603476015

/-! ## A032058.P11868881149752291849

`A216695(n)/2+1`
-/

namespace A032058.P11868881149752291849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216695 n : ℚ) / 2 + 1

end

end A032058.P11868881149752291849

/-! ## A032058.P315213413416126524

`round(A032020(n)/A040000(n))`
-/

namespace A032058.P315213413416126524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032020 n : ℚ) / (A040000 n : ℚ))

end

end A032058.P315213413416126524

/-! ## A032058.P6663351649392895733

`A032020(n)-A216695(n)/2`
-/

namespace A032058.P6663351649392895733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032020 n : ℚ) - (A216695 n : ℚ) / 2

end

end A032058.P6663351649392895733

/-! ## A032058.P6634702930693358408

`A216708(n)%A072576(n)/2+1`
-/

namespace A032058.P6634702930693358408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A216708 n) (A072576 n) : ℚ) / 2 + 1

end

end A032058.P6634702930693358408

/-! ## A032058.P16325784784642799889

`(A032020(A233583(n+1))+1)/2`
-/

namespace A032058.P16325784784642799889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032020 (A233583 (n + 1)).toNat + 1 : ℚ) / 2

end

end A032058.P16325784784642799889

/-! ## A032058.P6887130920994193424

`(A011782(n)+1-A261982(n))/2`
-/

namespace A032058.P6887130920994193424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 n + (1 - A261982 n) : ℚ) / 2

end

end A032058.P6887130920994193424

/-! ## A032058.P8510690927734092085

`(A243081(A034856(n+1))+1)/2`
-/

namespace A032058.P8510690927734092085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243081 (A034856 (n + 1)).toNat + 1 : ℚ) / 2

end

end A032058.P8510690927734092085

/-!
# A032059: "BGK" (reversible, element, unlabeled) transform of 1,0,1,0,...

The programs for A032059, there is no canonical definition to state claims against.
-/

/-! ## A032059.P9088765257335690781

`ceil(A032021(n)/2)`
-/

namespace A032059.P9088765257335690781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032021 n : ℚ) / 2⌉

end

end A032059.P9088765257335690781

/-! ## A032059.P16149539098080090810

`round(A032021(A028310(n))/2)`
-/

namespace A032059.P16149539098080090810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032021 (A028310 n).toNat : ℚ) / 2)

end

end A032059.P16149539098080090810

/-! ## A032059.P16387889427248836728

`round(A032021(n)/A040000(n))`
-/

namespace A032059.P16387889427248836728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032021 n : ℚ) / (A040000 n : ℚ))

end

end A032059.P16387889427248836728

/-! ## A032059.P16065794601740664748

`round(A032021(n)/A329683(n))`
-/

namespace A032059.P16065794601740664748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032021 n : ℚ) / (A329683 n : ℚ))

end

end A032059.P16065794601740664748

/-! ## A032059.P12761785086482180033

`round(A032021(n)/A036453(n+1))`
-/

namespace A032059.P12761785086482180033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032021 n : ℚ) / (A036453 (n + 1) : ℚ))

end

end A032059.P12761785086482180033

/-! ## A032059.P3251360147235547395

`(A032021(n)+A000035(n))/A040000(n)`
-/

namespace A032059.P3251360147235547395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032021 n + A000035 n : ℚ) / (A040000 n : ℚ)

end

end A032059.P3251360147235547395

/-! ## A032059.P8814254638695641617

`(A032021(n)+A000035(n))/A036453(n+1)`
-/

namespace A032059.P8814254638695641617
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032021 n + A000035 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A032059.P8814254638695641617

/-!
# A032060: "BGK" (reversible, element, unlabeled) transform of 0,1,1,1,...

The programs for A032060, there is no canonical definition to state claims against.
-/

/-! ## A032060.P11674687611391075452

`ceil(A032022(n)/2)`
-/

namespace A032060.P11674687611391075452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A032022 n : ℚ) / 2⌉

end

end A032060.P11674687611391075452

/-! ## A032060.P2852601274248377

`round(A032022(n)/A040000(n))`
-/

namespace A032060.P2852601274248377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032022 n : ℚ) / (A040000 n : ℚ))

end

end A032060.P2852601274248377

/-! ## A032060.P18395320938072985338

`round(A032022(n)/A036453(n+1))`
-/

namespace A032060.P18395320938072985338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032022 n : ℚ) / (A036453 (n + 1) : ℚ))

end

end A032060.P18395320938072985338

/-! ## A032060.P12866263631067190061

`round(A032022(n)/A040001(2*n))`
-/

namespace A032060.P12866263631067190061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032022 n : ℚ) / (A040001 (2 * n) : ℚ))

end

end A032060.P12866263631067190061

/-! ## A032060.P17477389274298119296

`A032228(n+1)-A032230(n+1)`
-/

namespace A032060.P17477389274298119296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032228 (n + 1) - A032230 (n + 1)

end

end A032060.P17477389274298119296

/-! ## A032060.P18118134204061827914

`A032215(n+1)-A032228(n+1)`
-/

namespace A032060.P18118134204061827914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032215 (n + 1) - A032228 (n + 1)

end

end A032060.P18118134204061827914

/-! ## A032060.P17889005486955339267

`(A032215(n+1)-A032230(n+1))/2`
-/

namespace A032060.P17889005486955339267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032215 (n + 1) - A032230 (n + 1) : ℚ) / 2

end

end A032060.P17889005486955339267

/-!
# A032061: "BGK" (reversible, element, unlabeled) transform of 2,2,2,2,...

The programs for A032061, there is no canonical definition to state claims against.
-/

/-! ## A032061.P15878617085154417024

`∑[A347740(A343379(3*n+1)+2)]`
-/

namespace A032061.P15878617085154417024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347740 (A343379 (3 * n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032061.P15878617085154417024

/-! ## A032061.P15486074877773755930

`A127686(A061918(n+1)+4)+1+n`
-/

namespace A032061.P15486074877773755930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127686 (A061918 (n + 1) + 4).toNat + 1 + (n : ℤ)

end

end A032061.P15486074877773755930

/-! ## A032061.P297472285317440518

`A011776(A149701(n))+A000975(n)`
-/

namespace A032061.P297472285317440518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A149701 n).toNat + A000975 n

end

end A032061.P297472285317440518

/-! ## A032061.P17417907054427812077

`A008611(A236397(n)+A041341(n))`
-/

namespace A032061.P17417907054427812077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A236397 n + A041341 n).toNat

end

end A032061.P17417907054427812077

/-!
# A032062: "BGK" (reversible, element, unlabeled) transform of 2,1,1,1,...

The programs for A032062, there is no canonical definition to state claims against.
-/

/-! ## A032062.P15888900972502974527

`A128282(A175027(n)+A002530(n))`
-/

namespace A032062.P15888900972502974527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128282 (A175027 n + A002530 n).toNat

end

end A032062.P15888900972502974527

/-! ## A032062.P11800097273059033490

`A340203(A073776(n))+A094508(n+1)`
-/

namespace A032062.P11800097273059033490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340203 (A073776 n).toNat + A094508 (n + 1)

end

end A032062.P11800097273059033490

/-! ## A032062.P16366330889134081952

`A115514(A173540(n+5)+A106627(n))`
-/

namespace A032062.P16366330889134081952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115514 (A173540 (n + 5) + A106627 n).toNat

end

end A032062.P16366330889134081952

/-!
# A032065: Number of dyslexic planted planar trees with n+1 nodes where any 2 subtrees extending from the same node are different.

The programs for A032065, there is no canonical definition to state claims against.
-/

/-! ## A032065.P10164735759176441988

`A257639(2*A238426(n)²)`
-/

namespace A032065.P10164735759176441988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (2 * A238426 n ^ 2).toNat

end

end A032065.P10164735759176441988

/-! ## A032065.P3304624848234126205

`A185714(A121158(n+5))+1`
-/

namespace A032065.P3304624848234126205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185714 (A121158 (n + 5)).toNat + 1

end

end A032065.P3304624848234126205

/-! ## A032065.P12214509460743309447

`A262689(A263779(n)-A002265(n))`
-/

namespace A032065.P12214509460743309447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A263779 n - A002265 n).toNat

end

end A032065.P12214509460743309447

/-! ## A032065.P8958090214248715997

`A316495(A030038(n))`
-/

namespace A032065.P8958090214248715997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316495 (A030038 n).toNat

end

end A032065.P8958090214248715997

/-! ## A032065.P8255591056270715205

`A325368(A030040(n))`
-/

namespace A032065.P8255591056270715205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325368 (A030040 n).toNat

end

end A032065.P8255591056270715205

/-!
# A032066: Number of dyslexic rooted planar trees with n nodes where any 2 subtrees extending from the same node are different.

The programs for A032066, there is no canonical definition to state claims against.
-/

/-! ## A032066.P17900963849527480399

`A226762(A119471(n+1)+A062203(n))`
-/

namespace A032066.P17900963849527480399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A119471 (n + 1) + A062203 n).toNat

end

end A032066.P17900963849527480399

/-!
# A032067: Shifts left 2 places under "BGK" (reversible, element, unlabeled) transform.

The programs for A032067, there is no canonical definition to state claims against.
-/

/-! ## A032067.P4258234454077966979

`A122921(A052473(n)+1)`
-/

namespace A032067.P4258234454077966979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122921 (A052473 n + 1).toNat

end

end A032067.P4258234454077966979

/-!
# A032068: Number of series-reduced dyslexic planted planar trees with n leaves of 2 colors where any 2 subtrees extending from the same node are different.

The programs for A032068, there is no canonical definition to state claims against.
-/

/-! ## A032068.P8279714657400380063

`A243284(A000142(n+1))+A030315(n)`
-/

namespace A032068.P8279714657400380063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243284 (A000142 (n + 1)).toNat + A030315 n

end

end A032068.P8279714657400380063

/-! ## A032068.P16946911335651967823

`A105516(A300956(3*n+4)+A003947(n))`
-/

namespace A032068.P16946911335651967823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105516 (A300956 (3 * n + 4) + A003947 n).toNat

end

end A032068.P16946911335651967823

/-!
# A032069: Number of reversible strings with n labeled beads of 2 colors, no palindromes of more than 1 bead.

The programs for A032069, there is no canonical definition to state claims against.
-/

/-! ## A032069.P5129465003170013886

`(1+n)!*A032085(n+1)`
-/

namespace A032069.P5129465003170013886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (1 + n) : ℤ) * A032085 (n + 1)

end

end A032069.P5129465003170013886

/-! ## A032069.P8978856812949231872

`record[A047920(n)]*A032085(n+1)`
-/

namespace A032069.P8978856812949231872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A032085 (n + 1)

end

end A032069.P8978856812949231872

/-! ## A032069.P13749310707024354962

`record[A084938(n)]*A032085(n+1)`
-/

namespace A032069.P13749310707024354962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A032085 (n + 1)

end

end A032069.P13749310707024354962

/-! ## A032069.P9509551314519485240

`A000142(1+n)*A032085(n+1)`
-/

namespace A032069.P9509551314519485240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (1 + n) * A032085 (n + 1)

end

end A032069.P9509551314519485240

/-! ## A032069.P13221793030728546302

`(A171559(n)-A016116(n))*(n+1)!`
-/

namespace A032069.P13221793030728546302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A171559 n - A016116 n) * (Nat.factorial (n + 1) : ℤ)

end

end A032069.P13221793030728546302

/-! ## A032069.P1071524519589189142

`(or(2, A000225(n+1))-A056326(n+2))*(n+1)!`
-/

namespace A032069.P1071524519589189142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lor 2 (A000225 (n + 1)) - A056326 (n + 2)) * (Nat.factorial (n + 1) : ℤ)

end

end A032069.P1071524519589189142

/-! ## A032069.P10023388849261245858

`(A000079(A000007(n)+n)-A131572(n))*(n+1)!`
-/

namespace A032069.P10023388849261245858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000079 (A000007 n + (n : ℤ)).toNat - A131572 n) * (Nat.factorial (n + 1) : ℤ)

end

end A032069.P10023388849261245858

/-! ## A032069.P6098070422738934423

`(A060546(n+1)*A158780(n+1)-A131572(n))*(n+1)!`
-/

namespace A032069.P6098070422738934423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060546 (n + 1) * A158780 (n + 1) - A131572 n) * (Nat.factorial (n + 1) : ℤ)

end

end A032069.P6098070422738934423

/-!
# A032070: Number of reversible strings with n labeled beads of 3 colors, no palindromes of more than 1 bead.

The programs for A032070, there is no canonical definition to state claims against.
-/

/-! ## A032070.P14820126310333740061

`(n+1)!*A032086(n+1)`
-/

namespace A032070.P14820126310333740061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A032086 (n + 1)

end

end A032070.P14820126310333740061

/-! ## A032070.P3678373342330851545

`record[A084938(n)]*A032086(n+1)`
-/

namespace A032070.P3678373342330851545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A032086 (n + 1)

end

end A032070.P3678373342330851545

/-! ## A032070.P595447268662657062

`record[A094587(n)]*A032086(n+1)`
-/

namespace A032070.P595447268662657062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A032086 (n + 1)

end

end A032070.P595447268662657062

/-! ## A032070.P18421174387687089760

`A000142(n+1)*A032086(n+1)`
-/

namespace A032070.P18421174387687089760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A032086 (n + 1)

end

end A032070.P18421174387687089760

/-!
# A032071: Number of reversible strings with n labeled beads of 4 colors, no palindromes of more than 1 bead.

The programs for A032071, there is no canonical definition to state claims against.
-/

/-! ## A032071.P9319138882140339867

`(n+1)!*A032087(n+1)`
-/

namespace A032071.P9319138882140339867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A032087 (n + 1)

end

end A032071.P9319138882140339867

/-! ## A032071.P2950862766813262765

`(xor(2, A141023(n+1))+2)*A000079(n)*∏[n+1]`
-/

namespace A032071.P2950862766813262765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.xor 2 (A141023 (n + 1)) + 2) * A000079 n * ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A032071.P2950862766813262765

/-! ## A032071.P1845396635430028884

`A032087(1+n)*A214080(A028387(n))`
-/

namespace A032071.P1845396635430028884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032087 (1 + n) * A214080 (A028387 n).toNat

end

end A032071.P1845396635430028884

/-! ## A032071.P3268999034107412496

`A032087(n+1)*A059590(A000079(n))`
-/

namespace A032071.P3268999034107412496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032087 (n + 1) * A059590 (A000079 n).toNat

end

end A032071.P3268999034107412496

/-! ## A032071.P12737616024761243131

`A032087(n+1)*A121663(A000225(n))`
-/

namespace A032071.P12737616024761243131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032087 (n + 1) * A121663 (A000225 n).toNat

end

end A032071.P12737616024761243131

/-!
# A032072: Number of reversible strings with n labeled beads of 5 colors, no palindromes of more than 1 bead.

The programs for A032072, there is no canonical definition to state claims against.
-/

/-! ## A032072.P16152958675484003515

`(1+n)!*A032088(n+1)`
-/

namespace A032072.P16152958675484003515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (1 + n) : ℤ) * A032088 (n + 1)

end

end A032072.P16152958675484003515

/-! ## A032072.P17307379795776129629

`record[A094587(n)]*A032088(n+1)`
-/

namespace A032072.P17307379795776129629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A032088 (n + 1)

end

end A032072.P17307379795776129629

/-! ## A032072.P4222572951970136134

`record[A233543(n)]*A032088(n+1)`
-/

namespace A032072.P4222572951970136134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A032088 (n + 1)

end

end A032072.P4222572951970136134

/-! ## A032072.P14537227827404485248

`A000142(n+1)*A032088(n+1)`
-/

namespace A032072.P14537227827404485248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A032088 (n + 1)

end

end A032072.P14537227827404485248

/-!
# A032073: "BHJ" (reversible, identity, labeled) transform of 1,1,1,1...

The programs for A032073, there is no canonical definition to state claims against.
-/

/-! ## A032073.P8570407239722221039

`floor(sqrt(A163910(∑[n])))`
-/

namespace A032073.P8570407239722221039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A163910 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A032073.P8570407239722221039

/-!
# A032074: "BHJ" (reversible, identity, labeled) transform of 1,0,1,0... (odds).

The programs for A032074, there is no canonical definition to state claims against.
-/

/-! ## A032074.P9926124303980270330

`A358638(A125500(n)+n)`
-/

namespace A032074.P9926124303980270330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358638 (A125500 n + (n : ℤ)).toNat

end

end A032074.P9926124303980270330

/-! ## A032074.P12824736117720881017

`A219255(A055244(n))-n`
-/

namespace A032074.P12824736117720881017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219255 (A055244 n).toNat - (n : ℤ)

end

end A032074.P12824736117720881017

/-!
# A032075: "BHJ" (reversible, identity, labeled) transform of 0,1,1,1...

The programs for A032075, there is no canonical definition to state claims against.
-/

/-! ## A032075.P3468890946781646181

`A273901(A285665(n))`
-/

namespace A032075.P3468890946781646181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273901 (A285665 n).toNat

end

end A032075.P3468890946781646181

/-!
# A032076: "BHJ" (reversible, identity, labeled) transform of 2,2,2,2...

The programs for A032076, there is no canonical definition to state claims against.
-/

/-! ## A032076.P16379192597174104467

`2*A065631(A152059(n))`
-/

namespace A032076.P16379192597174104467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A065631 (A152059 n).toNat

end

end A032076.P16379192597174104467

/-!
# A032077: "BHJ" (reversible, identity, labeled) transform of 2,1,1,1...

The programs for A032077, there is no canonical definition to state claims against.
-/

/-! ## A032077.P15410357760559425460

`A125976(A201550(n))+A054859(n)`
-/

namespace A032077.P15410357760559425460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125976 (A201550 n).toNat + A054859 n

end

end A032077.P15410357760559425460

/-!
# A032079: "BHJ" (reversible, identity, labeled) transform of 1,2,3,4...

The programs for A032079, there is no canonical definition to state claims against.
-/

/-! ## A032079.P9595954065362270991

`A116529(floor(10^(n-1)))+n`
-/

namespace A032079.P9595954065362270991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116529 ⌊(10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋.toNat + (n : ℤ)

end

end A032079.P9595954065362270991

/-!
# A032080: "BHJ" (reversible, identity, labeled) transform of 1,3,5,7...

The programs for A032080, there is no canonical definition to state claims against.
-/

/-! ## A032080.P1662673615953153229

`A017665(A178501(n)+A000219(n))`
-/

namespace A032080.P1662673615953153229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017665 (A178501 n + A000219 n).toNat

end

end A032080.P1662673615953153229

/-!
# A032081: Shifts left under "BHJ" (reversible, identity, labeled) transform.

The programs for A032081, there is no canonical definition to state claims against.
-/

/-! ## A032081.P15204831443664191167

`∏[∏{e}[((∏[2*or(1, n)/(n+1)]-2)/2)^n, #+1]]`
-/

namespace A032081.P15204831443664191167
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * Nat.lor 1 n : ℚ) / (n + 1 : ℚ)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f3 j - 2) / 2) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f2 n)).natAbs, (Nat.factorization (SequenceMachineLib.roundAway (f2 n)).natAbs p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032081.P15204831443664191167

/-! ## A032081.P546092351680805870

`∏[∏{e}[A343428(n), #]]`
-/

namespace A032081.P546092351680805870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343428 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A032081.P546092351680805870

/-!
# A032082: Shifts left under "BHJ" (reversible, identity, labeled) transform.

The programs for A032082, there is no canonical definition to state claims against.
-/

/-! ## A032082.P12595877147208653131

`A240799(n+1)+A034884(A000325(n))`
-/

namespace A032082.P12595877147208653131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240799 (n + 1) + A034884 (A000325 n).toNat

end

end A032082.P12595877147208653131

/-! ## A032082.P5182618476280393333

`A163650(n)+A080513(A055793(n+1))`
-/

namespace A032082.P5182618476280393333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163650 n + A080513 (A055793 (n + 1)).toNat

end

end A032082.P5182618476280393333

/-!
# A032083: Shifts left 2 places under "BHJ" (reversible, identity, labeled) transform.

The programs for A032083, there is no canonical definition to state claims against.
-/

/-! ## A032083.P361948665892997050

`A004525(A005370(n))`
-/

namespace A032083.P361948665892997050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A005370 n).toNat

end

end A032083.P361948665892997050

/-! ## A032083.P288539941952935073

`A005252(A041809(n))`
-/

namespace A032083.P288539941952935073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005252 (A041809 n).toNat

end

end A032083.P288539941952935073

/-! ## A032083.P12178854713908140955

`A034367(A019595(n))`
-/

namespace A032083.P12178854713908140955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034367 (A019595 n).toNat

end

end A032083.P12178854713908140955

/-!
# A032084: Doubles (index 2+) under "BHJ" (reversible, identity, labeled) transform.

The programs for A032084, there is no canonical definition to state claims against.
-/

/-! ## A032084.P1586024901800081543

`A005843(A001003(n)*A364866(n))`
-/

namespace A032084.P1586024901800081543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A001003 n * A364866 n).toNat

end

end A032084.P1586024901800081543

/-!
# A032085: Number of reversible strings with n beads of 2 colors. If more than 1 bead, not palindromic.

The programs for A032085, the canonical program `A032085.P11728261101407275475` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032085 has offset 1).

The definition of A032085 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032085.P14262563151678912740

`ogf((2-3x-4x^2+8x^3)/(1-2x-2x^2+4x^3))`
-/

namespace A032085.P14262563151678912740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, -4, 8] [1, -2, -2, 4] n

end

end A032085.P14262563151678912740

namespace A032085

/-- `ogf((2-3x-4x^2+8x^3)/(1-2x-2x^2+4x^3))` -/
def P14262563151678912740.Spec : Prop :=
  ∀ n, P14262563151678912740.a n = A032085 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14262563151678912740.correct : P14262563151678912740.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032085, Nat.add_sub_cancel, A032085.P14262563151678912740.a, A032085.P11728261101407275475.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032085

/-! ## A032085.P11728261101407275475

`2*a(n-1)+2*a(n-2)-4*a(n-3)` with `a(0)=2, a(1)=1, a(2)=2, a(3)=6`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032085

/-- `2*a(n-1)+2*a(n-2)-4*a(n-3)` -/
def P11728261101407275475.Spec : Prop :=
  ∀ n, P11728261101407275475.a n = A032085 (n + 1)

theorem P11728261101407275475.correct : P11728261101407275475.Spec := by
  intro n
  simp only [A032085, Nat.add_sub_cancel]

end A032085

/-! ## A032085.P211226026199783639

`2*or(a(n-1), a(n-2))` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A032085.P211226026199783639
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 2] fun n a =>
  2 * Nat.lor (a (n - 1)) (a (n - 2))

end

end A032085.P211226026199783639

namespace A032085

/-- `2*or(a(n-1), a(n-2))` -/
def P211226026199783639.Spec : Prop :=
  ∀ n, (P211226026199783639.a n : ℤ) = A032085 (n + 1)

end A032085

/-! ## A032085.P6377293094294508206

`2^(n-1)+2*a(n-2)` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A032085.P6377293094294508206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 1, 2] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 2 * a (n - 2)

end

end A032085.P6377293094294508206

namespace A032085

/-- `2^(n-1)+2*a(n-2)` -/
def P6377293094294508206.Spec : Prop :=
  ∀ n, P6377293094294508206.a n = (A032085 (n + 1) : ℚ)

end A032085

/-! ## A032085.P6489094670604739918

`A122746(abs(1-n))`
-/

namespace A032085.P6489094670604739918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122746 |1 - (n : ℤ)|.toNat

end

end A032085.P6489094670604739918

namespace A032085

/-- `A122746(abs(1-n))` -/
def P6489094670604739918.Spec : Prop :=
  ∀ n, P6489094670604739918.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P3844777983382910398

`A007179(n)+a(n-1)` with `a(0)=2, a(1)=1`
-/

namespace A032085.P3844777983382910398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  A007179 n + a (n - 1)

end

end A032085.P3844777983382910398

namespace A032085

/-- `A007179(n)+a(n-1)` -/
def P3844777983382910398.Spec : Prop :=
  ∀ n, P3844777983382910398.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P6602250934898595212

`A171559(n)-A016116(n)`
-/

namespace A032085.P6602250934898595212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171559 n - A016116 n

end

end A032085.P6602250934898595212

namespace A032085

/-- `A171559(n)-A016116(n)` -/
def P6602250934898595212.Spec : Prop :=
  ∀ n, P6602250934898595212.a n = A032085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6602250934898595212.correct : P6602250934898595212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032085] [A032085.P6602250934898595212.a, A032085.P11728261101407275475.a] [A016116, A016116.P661627231399665482.a, A171559, A171559.P874109426277526269.a]

end A032085

/-! ## A032085.P10355200504918791806

`2*A011782(n)-A131572(n)`
-/

namespace A032085.P10355200504918791806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011782 n - A131572 n

end

end A032085.P10355200504918791806

namespace A032085

/-- `2*A011782(n)-A131572(n)` -/
def P10355200504918791806.Spec : Prop :=
  ∀ n, P10355200504918791806.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P3800106824997620363

`A131572(A004277(n)+1)-A131572(n)`
-/

namespace A032085.P3800106824997620363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (A004277 n + 1).toNat - A131572 n

end

end A032085.P3800106824997620363

namespace A032085

/-- `A131572(A004277(n)+1)-A131572(n)` -/
def P3800106824997620363.Spec : Prop :=
  ∀ n, P3800106824997620363.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P12357768587547059479

`A131572(A004273(n)+2)-A131572(n)`
-/

namespace A032085.P12357768587547059479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (A004273 n + 2).toNat - A131572 n

end

end A032085.P12357768587547059479

namespace A032085

/-- `A131572(A004273(n)+2)-A131572(n)` -/
def P12357768587547059479.Spec : Prop :=
  ∀ n, P12357768587547059479.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P15458032783110547691

`A131572(A004275(n)+2)-A131572(n)`
-/

namespace A032085.P15458032783110547691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (A004275 n + 2).toNat - A131572 n

end

end A032085.P15458032783110547691

namespace A032085

/-- `A131572(A004275(n)+2)-A131572(n)` -/
def P15458032783110547691.Spec : Prop :=
  ∀ n, P15458032783110547691.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P14639540700484768963

`A131572(A163985(n)+2)-A131572(n)`
-/

namespace A032085.P14639540700484768963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (A163985 n + 2).toNat - A131572 n

end

end A032085.P14639540700484768963

namespace A032085

/-- `A131572(A163985(n)+2)-A131572(n)` -/
def P14639540700484768963.Spec : Prop :=
  ∀ n, P14639540700484768963.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P5423397129291159244

`A000079(A000007(n)+n)-A131572(n)`
-/

namespace A032085.P5423397129291159244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A000007 n + (n : ℤ)).toNat - A131572 n

end

end A032085.P5423397129291159244

namespace A032085

/-- `A000079(A000007(n)+n)-A131572(n)` -/
def P5423397129291159244.Spec : Prop :=
  ∀ n, P5423397129291159244.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P4474322588501171657

`A000007(n)-(A131572(n)-A000079(n))`
-/

namespace A032085.P4474322588501171657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - (A131572 n - A000079 n)

end

end A032085.P4474322588501171657

namespace A032085

/-- `A000007(n)-(A131572(n)-A000079(n))` -/
def P4474322588501171657.Spec : Prop :=
  ∀ n, P4474322588501171657.a n = A032085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4474322588501171657.correct : P4474322588501171657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032085] [A032085.P4474322588501171657.a, A032085.P11728261101407275475.a] [A000007, A000007.P6599383543502402472.a, A000079, A000079.P10855139691139572931.a, A131572, A131572.P9577111679709135137.a]

end A032085

/-! ## A032085.P16768749278831120549

`A060546(n+1)*A158780(n+1)-A131572(n)`
-/

namespace A032085.P16768749278831120549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 (n + 1) * A158780 (n + 1) - A131572 n

end

end A032085.P16768749278831120549

namespace A032085

/-- `A060546(n+1)*A158780(n+1)-A131572(n)` -/
def P16768749278831120549.Spec : Prop :=
  ∀ n, P16768749278831120549.a n = A032085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16768749278831120549.correct : P16768749278831120549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032085] [A032085.P16768749278831120549.a, A032085.P11728261101407275475.a] [A060546, A060546.P1654444225821562750.a, A131572, A131572.P9577111679709135137.a, A158780, A158780.P14805444417345533651.a, A016116, A016116.P661627231399665482.a]

end A032085

/-! ## A032085.P359979955059399796

`A135094(n)-a(n-1)` with `a(0)=2, a(1)=1`
-/

namespace A032085.P359979955059399796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  A135094 n - a (n - 1)

end

end A032085.P359979955059399796

namespace A032085

/-- `A135094(n)-a(n-1)` -/
def P359979955059399796.Spec : Prop :=
  ∀ n, P359979955059399796.a n = A032085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P359979955059399796.correct : P359979955059399796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032085] [A032085.P359979955059399796.a, A032085.P11728261101407275475.a] [A135094, A135094.P1605669083351685691.a]

end A032085

/-! ## A032085.P15022372729348722249

`Δ[A131572(2*n)]-A131572(n)`
-/

namespace A032085.P15022372729348722249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A131572 n

end

end A032085.P15022372729348722249

namespace A032085

/-- `Δ[A131572(2*n)]-A131572(n)` -/
def P15022372729348722249.Spec : Prop :=
  ∀ n, P15022372729348722249.a n = A032085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15022372729348722249.correct : P15022372729348722249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032085] [A032085.P15022372729348722249.f1, A032085.P15022372729348722249.a, A032085.P11728261101407275475.a] [A131572, A131572.P9577111679709135137.a]

end A032085

/-! ## A032085.P16642124384436342587

`or(2, A000225(n+1))-A056326(n+2)`
-/

namespace A032085.P16642124384436342587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A000225 (n + 1)) - A056326 (n + 2)

end

end A032085.P16642124384436342587

namespace A032085

/-- `or(2, A000225(n+1))-A056326(n+2)` -/
def P16642124384436342587.Spec : Prop :=
  ∀ n, P16642124384436342587.a n = A032085 (n + 1)

end A032085

/-! ## A032085.P9807254068032524009

`A005418(2*(n+1))-xor(A005418(2*(n+1)), A005418(n+2))`
-/

namespace A032085.P9807254068032524009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005418 (2 * (n + 1)) - Int.xor (A005418 (2 * (n + 1))) (A005418 (n + 2))

end

end A032085.P9807254068032524009

namespace A032085

/-- `A005418(2*(n+1))-xor(A005418(2*(n+1)), A005418(n+2))` -/
def P9807254068032524009.Spec : Prop :=
  ∀ n, P9807254068032524009.a n = A032085 (n + 1)

end A032085

/-!
# A032086: Number of reversible strings with n beads of 3 colors. If more than 1 bead, not palindromic.

The programs for A032086, the canonical program `A032086.P9104185682000459793` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032086 has offset 1).

The definition of A032086 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A032086.P967895713847728898

`ogf((3-6x-9x^2+27x^3)/(1-3x-3x^2+9x^3))`
-/

namespace A032086.P967895713847728898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -6, -9, 27] [1, -3, -3, 9] n

end

end A032086.P967895713847728898

namespace A032086

/-- `ogf((3-6x-9x^2+27x^3)/(1-3x-3x^2+9x^3))` -/
def P967895713847728898.Spec : Prop :=
  ∀ n, P967895713847728898.a n = A032086 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P967895713847728898.correct : P967895713847728898.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032086, Nat.add_sub_cancel, A032086.P967895713847728898.a, A032086.P9104185682000459793.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032086

/-! ## A032086.P9104185682000459793

`3*a(n-1)+3*a(n-2)-9*a(n-3)` with `a(0)=3, a(1)=3, a(2)=9, a(3)=36`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032086

/-- `3*a(n-1)+3*a(n-2)-9*a(n-3)` -/
def P9104185682000459793.Spec : Prop :=
  ∀ n, P9104185682000459793.a n = A032086 (n + 1)

theorem P9104185682000459793.correct : P9104185682000459793.Spec := by
  intro n
  simp only [A032086, Nat.add_sub_cancel]

end A032086

/-! ## A032086.P12306316265107390130

`3^n+3%a(n-1)*a(n-2)` with `a(0)=3, a(1)=3`
-/

namespace A032086.P12306316265107390130
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 3] fun n a =>
  3 ^ n + 3 % a (n - 1) * a (n - 2)

end

end A032086.P12306316265107390130

namespace A032086

/-- `3^n+3%a(n-1)*a(n-2)` -/
def P12306316265107390130.Spec : Prop :=
  ∀ n, (P12306316265107390130.a n : ℤ) = A032086 (n + 1)

end A032086

/-! ## A032086.P10329258116678250731

`3^n-3*-a(n-2)%a(n-1)` with `a(0)=3, a(1)=3`
-/

namespace A032086.P10329258116678250731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n a =>
  (3 ^ n : ℤ) - 3 * Int.tmod (-a (n - 2)) (a (n - 1))

end

end A032086.P10329258116678250731

namespace A032086

/-- `3^n-3*-a(n-2)%a(n-1)` -/
def P10329258116678250731.Spec : Prop :=
  ∀ n, P10329258116678250731.a n = A032086 (n + 1)

end A032086

/-! ## A032086.P3773753045336299715

`A052993(A004273(n)+2)-A052993(n)`
-/

namespace A032086.P3773753045336299715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052993 (A004273 n + 2).toNat - A052993 n

end

end A032086.P3773753045336299715

namespace A032086

/-- `A052993(A004273(n)+2)-A052993(n)` -/
def P3773753045336299715.Spec : Prop :=
  ∀ n, P3773753045336299715.a n = A032086 (n + 1)

end A032086

/-! ## A032086.P10925733711174118112

`A052993(A004275(n)+2)-A052993(n)`
-/

namespace A032086.P10925733711174118112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052993 (A004275 n + 2).toNat - A052993 n

end

end A032086.P10925733711174118112

namespace A032086

/-- `A052993(A004275(n)+2)-A052993(n)` -/
def P10925733711174118112.Spec : Prop :=
  ∀ n, P10925733711174118112.a n = A032086 (n + 1)

end A032086

/-! ## A032086.P7831126904879715893

`A052993(A092535(n)+2)-A052993(n)`
-/

namespace A032086.P7831126904879715893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052993 (A092535 n + 2).toNat - A052993 n

end

end A032086.P7831126904879715893

namespace A032086

/-- `A052993(A092535(n)+2)-A052993(n)` -/
def P7831126904879715893.Spec : Prop :=
  ∀ n, P7831126904879715893.a n = A032086 (n + 1)

end A032086

/-! ## A032086.P9267428010168939486

`A052993(A163985(n)+2)-A052993(n)`
-/

namespace A032086.P9267428010168939486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052993 (A163985 n + 2).toNat - A052993 n

end

end A032086.P9267428010168939486

namespace A032086

/-- `A052993(A163985(n)+2)-A052993(n)` -/
def P9267428010168939486.Spec : Prop :=
  ∀ n, P9267428010168939486.a n = A032086 (n + 1)

end A032086

/-! ## A032086.P18080503998078061967

`A052993(A058992(n+1)+2)-A052993(n)`
-/

namespace A032086.P18080503998078061967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052993 (A058992 (n + 1) + 2).toNat - A052993 n

end

end A032086.P18080503998078061967

namespace A032086

/-- `A052993(A058992(n+1)+2)-A052993(n)` -/
def P18080503998078061967.Spec : Prop :=
  ∀ n, P18080503998078061967.a n = A032086 (n + 1)

end A032086

/-! ## A032086.P15443042484561350683

`A000244(A008619(n))*A003462(A065033(n))`
-/

namespace A032086.P15443042484561350683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A008619 n).toNat * A003462 (A065033 n).toNat

end

end A032086.P15443042484561350683

namespace A032086

/-- `A000244(A008619(n))*A003462(A065033(n))` -/
def P15443042484561350683.Spec : Prop :=
  ∀ n, P15443042484561350683.a n = A032086 (n + 1)

end A032086

/-! ## A032086.P10021586994012984719

`A309758(2*A076921(n+1))`
-/

namespace A032086.P10021586994012984719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309758 (2 * A076921 (n + 1)).toNat

end

end A032086.P10021586994012984719

namespace A032086

/-- `A309758(2*A076921(n+1))` -/
def P10021586994012984719.Spec : Prop :=
  ∀ n, P10021586994012984719.a n = A032086 (n + 1)

end A032086

/-!
# A032087: Number of reversible strings with n beads of 4 colors. If more than 1 bead, not palindromic.

The programs for A032087, the canonical program `A032087.P12927161139422861981` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032087 has offset 1).

The definition of A032087 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032087.P9578316722923388565

`ogf((4-10x-16x^2+64x^3)/(1-4x-4x^2+16x^3))`
-/

namespace A032087.P9578316722923388565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -10, -16, 64] [1, -4, -4, 16] n

end

end A032087.P9578316722923388565

namespace A032087

/-- `ogf((4-10x-16x^2+64x^3)/(1-4x-4x^2+16x^3))` -/
def P9578316722923388565.Spec : Prop :=
  ∀ n, P9578316722923388565.a n = A032087 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9578316722923388565.correct : P9578316722923388565.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032087, Nat.add_sub_cancel, A032087.P9578316722923388565.a, A032087.P12927161139422861981.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032087

/-! ## A032087.P12927161139422861981

`4*a(n-1)+4*a(n-2)-16*a(n-3)` with `a(0)=4, a(1)=6, a(2)=24, a(3)=120`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032087

/-- `4*a(n-1)+4*a(n-2)-16*a(n-3)` -/
def P12927161139422861981.Spec : Prop :=
  ∀ n, P12927161139422861981.a n = A032087 (n + 1)

theorem P12927161139422861981.correct : P12927161139422861981.Spec := by
  intro n
  simp only [A032087, Nat.add_sub_cancel]

end A032087

/-! ## A032087.P2736873212545163254

`4*or(a(n-1), a(n-2))` with `a(0)=4, a(1)=6`
-/

namespace A032087.P2736873212545163254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 6] fun n a =>
  4 * Nat.lor (a (n - 1)) (a (n - 2))

end

end A032087.P2736873212545163254

namespace A032087

/-- `4*or(a(n-1), a(n-2))` -/
def P2736873212545163254.Spec : Prop :=
  ∀ n, (P2736873212545163254.a n : ℤ) = A032087 (n + 1)

end A032087

/-! ## A032087.P13008882760900589840

`(xor(2, A141023(n+1))+2)*A000079(n)`
-/

namespace A032087.P13008882760900589840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.xor 2 (A141023 (n + 1)) + 2) * A000079 n

end

end A032087.P13008882760900589840

namespace A032087

/-- `(xor(2, A141023(n+1))+2)*A000079(n)` -/
def P13008882760900589840.Spec : Prop :=
  ∀ n, P13008882760900589840.a n = A032087 (n + 1)

end A032087

/-! ## A032087.P12675644384780871850

`gcd(a(n-1), A166920(n))*A166920(n+1)` with `a(0)=4`
-/

namespace A032087.P12675644384780871850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  (Int.gcd (a (n - 1)) (A166920 n) : ℤ) * A166920 (n + 1)

end

end A032087.P12675644384780871850

namespace A032087

/-- `gcd(a(n-1), A166920(n))*A166920(n+1)` -/
def P12675644384780871850.Spec : Prop :=
  ∀ n, P12675644384780871850.a n = A032087 (n + 1)

end A032087

/-! ## A032087.P8798139847677918970

`A166920(n+1)*A166920(A000007(n)+n)`
-/

namespace A032087.P8798139847677918970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166920 (n + 1) * A166920 (A000007 n + (n : ℤ)).toNat

end

end A032087.P8798139847677918970

namespace A032087

/-- `A166920(n+1)*A166920(A000007(n)+n)` -/
def P8798139847677918970.Spec : Prop :=
  ∀ n, P8798139847677918970.a n = A032087 (n + 1)

end A032087

/-! ## A032087.P9036800529120489170

`(A166920(n+1)-A166977(n))*A166920(n+1)`
-/

namespace A032087.P9036800529120489170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A166920 (n + 1) - A166977 n) * A166920 (n + 1)

end

end A032087.P9036800529120489170

namespace A032087

/-- `(A166920(n+1)-A166977(n))*A166920(n+1)` -/
def P9036800529120489170.Spec : Prop :=
  ∀ n, P9036800529120489170.a n = A032087 (n + 1)

end A032087

/-! ## A032087.P5545119485460075923

`(A166920(n)+A057635(A003961(n+1)))*A166920(n+1)`
-/

namespace A032087.P5545119485460075923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A166920 n + A057635 (A003961 (n + 1)).toNat) * A166920 (n + 1)

end

end A032087.P5545119485460075923

namespace A032087

/-- `(A166920(n)+A057635(A003961(n+1)))*A166920(n+1)` -/
def P5545119485460075923.Spec : Prop :=
  ∀ n, P5545119485460075923.a n = A032087 (n + 1)

end A032087

/-!
# A032088: Number of reversible strings with n beads of 5 colors. If more than 1 bead, not palindromic.

The programs for A032088, the canonical program `A032088.P239513853229791925` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032088 has offset 1).

The definition of A032088 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A032088.P17128454888126908979

`ogf((5-15x-25x^2+125x^3)/(1-5x-5x^2+25x^3))`
-/

namespace A032088.P17128454888126908979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -15, -25, 125] [1, -5, -5, 25] n

end

end A032088.P17128454888126908979

namespace A032088

/-- `ogf((5-15x-25x^2+125x^3)/(1-5x-5x^2+25x^3))` -/
def P17128454888126908979.Spec : Prop :=
  ∀ n, P17128454888126908979.a n = A032088 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17128454888126908979.correct : P17128454888126908979.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032088, Nat.add_sub_cancel, A032088.P17128454888126908979.a, A032088.P239513853229791925.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032088

/-! ## A032088.P239513853229791925

`5*a(n-1)+5*a(n-2)-25*a(n-3)` with `a(0)=5, a(1)=10, a(2)=50, a(3)=300`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032088

/-- `5*a(n-1)+5*a(n-2)-25*a(n-3)` -/
def P239513853229791925.Spec : Prop :=
  ∀ n, P239513853229791925.a n = A032088 (n + 1)

theorem P239513853229791925.correct : P239513853229791925.Spec := by
  intro n
  simp only [A032088, Nat.add_sub_cancel]

end A032088

/-! ## A032088.P12806886620140811924

`A000351(n+1)-A032122(n+1)*A057427(n)`
-/

namespace A032088.P12806886620140811924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 (n + 1) - A032122 (n + 1) * A057427 n

end

end A032088.P12806886620140811924

namespace A032088

/-- `A000351(n+1)-A032122(n+1)*A057427(n)` -/
def P12806886620140811924.Spec : Prop :=
  ∀ n, P12806886620140811924.a n = A032088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12806886620140811924.correct : P12806886620140811924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032088] [A032088.P12806886620140811924.a, A032088.P239513853229791925.a] [A000351, A000351.P3157381177678935815.a, A032122, A032122.P3452693506967452720.a, A057427, A057427.P17645173493419391152.a]

end A032088

/-! ## A032088.P4317162837967777976

`A032122(n+1)-A056451(n+1)*A057427(n)`
-/

namespace A032088.P4317162837967777976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032122 (n + 1) - A056451 (n + 1) * A057427 n

end

end A032088.P4317162837967777976

namespace A032088

/-- `A032122(n+1)-A056451(n+1)*A057427(n)` -/
def P4317162837967777976.Spec : Prop :=
  ∀ n, P4317162837967777976.a n = A032088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4317162837967777976.correct : P4317162837967777976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032088] [A032088.P4317162837967777976.a, A032088.P239513853229791925.a] [A032122, A032122.P3452693506967452720.a, A056451, A056451.P6670273673849657536.a, A057427, A057427.P17645173493419391152.a]

end A032088

/-! ## A032088.P2368491854023355181

`A032072(n+1)/(n+1)!`
-/

namespace A032088.P2368491854023355181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032072 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A032088.P2368491854023355181

namespace A032088

/-- `A032072(n+1)/(n+1)!` -/
def P2368491854023355181.Spec : Prop :=
  ∀ n, P2368491854023355181.a n = (A032088 (n + 1) : ℚ)

end A032088

/-! ## A032088.P1439179187016853738

`A032072(n+1)/A000142(n+1)`
-/

namespace A032088.P1439179187016853738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032072 (n + 1) : ℚ) / (A000142 (n + 1) : ℚ)

end

end A032088.P1439179187016853738

namespace A032088

/-- `A032072(n+1)/A000142(n+1)` -/
def P1439179187016853738.Spec : Prop :=
  ∀ n, P1439179187016853738.a n = (A032088 (n + 1) : ℚ)

end A032088

/-! ## A032088.P1477280359252192015

`A032072(n+1)/A032069(n+1)*A032085(n+1)`
-/

namespace A032088.P1477280359252192015
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032072 (n + 1) : ℚ) / (A032069 (n + 1) : ℚ) * (A032085 (n + 1) : ℚ)

end

end A032088.P1477280359252192015

namespace A032088

/-- `A032072(n+1)/A032069(n+1)*A032085(n+1)` -/
def P1477280359252192015.Spec : Prop :=
  ∀ n, P1477280359252192015.a n = (A032088 (n + 1) : ℚ)

end A032088

/-!
# A032089: "BHK" (reversible, identity, unlabeled) transform of 1,0,1,0...(odds).

The programs for A032089, the canonical program `A032089.P12612651673618452949` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032089 has offset 1).

The definition of A032089 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032089.P12612651673618452949

`ogf((1-x-2x^2+2x^3+x^6)/(1-x-3x^2+2x^3+2x^4+x^6-x^7-x^8))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032089

/-- `ogf((1-x-2x^2+2x^3+x^6)/(1-x-3x^2+2x^3+2x^4+x^6-x^7-x^8))` -/
def P12612651673618452949.Spec : Prop :=
  ∀ n, P12612651673618452949.a n = A032089 (n + 1)

theorem P12612651673618452949.correct : P12612651673618452949.Spec := by
  intro n
  simp only [A032089, Nat.add_sub_cancel]

end A032089

/-! ## A032089.P6068194646620844505

`A032090(n+2)-n%2`
-/

namespace A032089.P6068194646620844505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (n + 2) - ((n % 2 : ℕ) : ℤ)

end

end A032089.P6068194646620844505

namespace A032089

/-- `A032090(n+2)-n%2` -/
def P6068194646620844505.Spec : Prop :=
  ∀ n, P6068194646620844505.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P4195157228390003556

`A032090(2+n)-A000035(n)`
-/

namespace A032089.P4195157228390003556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (2 + n) - A000035 n

end

end A032089.P4195157228390003556

namespace A032089

/-- `A032090(2+n)-A000035(n)` -/
def P4195157228390003556.Spec : Prop :=
  ∀ n, P4195157228390003556.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P14521299327025071874

`A032090(2+n)-Δ[A008619(n)]`
-/

namespace A032089.P14521299327025071874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (2 + n) - (f1 (n + 1) - f1 n)

end

end A032089.P14521299327025071874

namespace A032089

/-- `A032090(2+n)-Δ[A008619(n)]` -/
def P14521299327025071874.Spec : Prop :=
  ∀ n, P14521299327025071874.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P3504967891477686109

`A032090(n+2)-A059841(n+1)`
-/

namespace A032089.P3504967891477686109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (n + 2) - A059841 (n + 1)

end

end A032089.P3504967891477686109

namespace A032089

/-- `A032090(n+2)-A059841(n+1)` -/
def P3504967891477686109.Spec : Prop :=
  ∀ n, P3504967891477686109.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P18093590609921927738

`A032090(n+2)-A359820(2*n)`
-/

namespace A032089.P18093590609921927738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (n + 2) - A359820 (2 * n)

end

end A032089.P18093590609921927738

namespace A032089

/-- `A032090(n+2)-A359820(2*n)` -/
def P18093590609921927738.Spec : Prop :=
  ∀ n, P18093590609921927738.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P14501309723111138145

`A032090(n+2)-Δ[A110654(n+1)]`
-/

namespace A032089.P14501309723111138145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (n + 2) - (f1 (n + 1) - f1 n)

end

end A032089.P14501309723111138145

namespace A032089

/-- `A032090(n+2)-Δ[A110654(n+1)]` -/
def P14501309723111138145.Spec : Prop :=
  ∀ n, P14501309723111138145.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P5256079120278215259

`A032090(n+2)-Δ[Δ[A024206(n+2)]]`
-/

namespace A032089.P5256079120278215259
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024206 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (n + 2) - (f1 (n + 1) - f1 n)

end

end A032089.P5256079120278215259

namespace A032089

/-- `A032090(n+2)-Δ[Δ[A024206(n+2)]]` -/
def P5256079120278215259.Spec : Prop :=
  ∀ n, P5256079120278215259.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P6985830338841812573

`A032090(n+2)-A001221(A006519(n+1))`
-/

namespace A032089.P6985830338841812573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (n + 2) - A001221 (A006519 (n + 1)).toNat

end

end A032089.P6985830338841812573

namespace A032089

/-- `A032090(n+2)-A001221(A006519(n+1))` -/
def P6985830338841812573.Spec : Prop :=
  ∀ n, P6985830338841812573.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P7951169419080600267

`A032090(n+2)-A079977(n+1)/A123231(n+2)`
-/

namespace A032089.P7951169419080600267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032090 (n + 2) : ℚ) - (A079977 (n + 1) : ℚ) / (A123231 (n + 2) : ℚ)

end

end A032089.P7951169419080600267

namespace A032089

/-- `A032090(n+2)-A079977(n+1)/A123231(n+2)` -/
def P7951169419080600267.Spec : Prop :=
  ∀ n, P7951169419080600267.a n = (A032089 (n + 1) : ℚ)

end A032089

/-! ## A032089.P6842823643242770340

`A052959(n)-A001224(A028310(n))`
-/

namespace A032089.P6842823643242770340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052959 n - A001224 (A028310 n).toNat

end

end A032089.P6842823643242770340

namespace A032089

/-- `A052959(n)-A001224(A028310(n))` -/
def P6842823643242770340.Spec : Prop :=
  ∀ n, P6842823643242770340.a n = A032089 (n + 1)

end A032089

/-! ## A032089.P367612271835187366

`A000045(n+1)+A032090(n+2)-A127968(n)`
-/

namespace A032089.P367612271835187366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A032090 (n + 2) - A127968 n)

end

end A032089.P367612271835187366

namespace A032089

/-- `A000045(n+1)+A032090(n+2)-A127968(n)` -/
def P367612271835187366.Spec : Prop :=
  ∀ n, P367612271835187366.a n = A032089 (n + 1)

end A032089

/-!
# A032090: "BHK" (reversible, identity, unlabeled) transform of 0,1,1,1...

The programs for A032090, the canonical program `A032090.P801904637352675941` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032090 has offset 1).

The definition of A032090 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032090.P801904637352675941

`ogf((x-x^2-2x^3+2x^4-x^5+x^6+x^7)/(1-2x-x^2+3x^3-x^4+x^5-x^7))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032090

/-- `ogf((x-x^2-2x^3+2x^4-x^5+x^6+x^7)/(1-2x-x^2+3x^3-x^4+x^5-x^7))` -/
def P801904637352675941.Spec : Prop :=
  ∀ n, P801904637352675941.a n = A032090 (n + 1)

theorem P801904637352675941.correct : P801904637352675941.Spec := by
  intro n
  simp only [A032090, Nat.add_sub_cancel]

end A032090

/-! ## A032090.P1511666356782873879

`A032089(A028310(n))-(1-n)%2`
-/

namespace A032090.P1511666356782873879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032089 (A028310 n).toNat - Int.tmod (1 - (n : ℤ)) 2

end

end A032090.P1511666356782873879

namespace A032090

/-- `A032089(A028310(n))-(1-n)%2` -/
def P1511666356782873879.Spec : Prop :=
  ∀ n, P1511666356782873879.a n = A032090 (n + 1)

end A032090

/-! ## A032090.P3262006447423300857

`A027656(A324969(n+1)-A053602(n))`
-/

namespace A032090.P3262006447423300857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 (A324969 (n + 1) - A053602 n).toNat

end

end A032090.P3262006447423300857

namespace A032090

/-- `A027656(A324969(n+1)-A053602(n))` -/
def P3262006447423300857.Spec : Prop :=
  ∀ n, P3262006447423300857.a n = A032090 (n + 1)

end A032090

/-! ## A032090.P13629619200465087324

`A028242(A324969(n+1)-A053602(n))`
-/

namespace A032090.P13629619200465087324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A324969 (n + 1) - A053602 n).toNat

end

end A032090.P13629619200465087324

namespace A032090

/-- `A028242(A324969(n+1)-A053602(n))` -/
def P13629619200465087324.Spec : Prop :=
  ∀ n, P13629619200465087324.a n = A032090 (n + 1)

end A032090

/-!
# A032091: Number of reversible strings with n-1 beads of 2 colors. 4 beads are black. String is not palindromic.

The programs for A032091, the canonical program `A032091.P3822543457742477574` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032091 has offset 6).

The definition of A032091 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032091.P8218564403113866467

`ogf(2/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))`
-/

namespace A032091.P8218564403113866467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2] [1, -3, 1, 5, -5, -1, 3, -1] n

end

end A032091.P8218564403113866467

namespace A032091

/-- `ogf(2/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))` -/
def P8218564403113866467.Spec : Prop :=
  ∀ n, P8218564403113866467.a n = A032091 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P8218564403113866467.correct : P8218564403113866467.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032091, Nat.add_sub_cancel, A032091.P8218564403113866467.a, A032091.P3822543457742477574.a, A002624, A002624.P1336598652482183503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A032091

/-! ## A032091.P3822543457742477574

`2*A002624(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A032091

/-- `2*A002624(n)` -/
def P3822543457742477574.Spec : Prop :=
  ∀ n, P3822543457742477574.a n = A032091 (n + 6)

theorem P3822543457742477574.correct : P3822543457742477574.Spec := by
  intro n
  simp only [A032091, Nat.add_sub_cancel]

end A032091

/-! ## A032091.P538214416110001586

`∑[∑[∑[1+or(n, (-1)^n)]]]`
-/

namespace A032091.P538214416110001586
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.lor (n : ℤ) ((-1) ^ n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032091.P538214416110001586

namespace A032091

/-- `∑[∑[∑[1+or(n, (-1)^n)]]]` -/
def P538214416110001586.Spec : Prop :=
  ∀ n, P538214416110001586.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P10161993709287271557

`∑[∑[∑[(n+2)*char[2*n]]]]`
-/

namespace A032091.P10161993709287271557
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (if ∃ j, f4 j = n then 1 else 0)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032091.P10161993709287271557

namespace A032091

/-- `∑[∑[∑[(n+2)*char[2*n]]]]` -/
def P10161993709287271557.Spec : Prop :=
  ∀ n, (P10161993709287271557.a n : ℤ) = A032091 (n + 6)

end A032091

/-! ## A032091.P4291732770386318075

`2*∑[∑[C(floor(n/2)+2, 2)]]`
-/

namespace A032091.P4291732770386318075
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (⌊(n : ℚ) / 2⌋ + 2).toNat 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A032091.P4291732770386318075

namespace A032091

/-- `2*∑[∑[C(floor(n/2)+2, 2)]]` -/
def P4291732770386318075.Spec : Prop :=
  ∀ n, (P4291732770386318075.a n : ℤ) = A032091 (n + 6)

end A032091

/-! ## A032091.P2925056232947981271

`2*∑[∑[round(or(1, n+2)²/8)]]`
-/

namespace A032091.P2925056232947981271
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor 1 (n + 2) ^ 2 : ℚ) / 8)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A032091.P2925056232947981271

namespace A032091

/-- `2*∑[∑[round(or(1, n+2)²/8)]]` -/
def P2925056232947981271.Spec : Prop :=
  ∀ n, P2925056232947981271.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P14633253364033726288

`∑[∑[∑[a(n-2)+2]-a(n-1)]]` with `a(0)=2, a(1)=2`
-/

namespace A032091.P14633253364033726288
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n f3 =>
  f3 (n - 2) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f2 =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032091.P14633253364033726288

namespace A032091

/-- `∑[∑[∑[a(n-2)+2]-a(n-1)]]` -/
def P14633253364033726288.Spec : Prop :=
  ∀ n, P14633253364033726288.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P3353397301898285687

`∑[∑[∑[∑[2-a(n-1)]-a(n-1)]]]` with `a(0)=2`
-/

namespace A032091.P3353397301898285687
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f4 =>
  2 - f4 (n - 1)

def f3 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f3 =>
  ∑ j ∈ Finset.range (n + 1), f4 j - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032091.P3353397301898285687

namespace A032091

/-- `∑[∑[∑[∑[2-a(n-1)]-a(n-1)]]]` -/
def P3353397301898285687.Spec : Prop :=
  ∀ n, P3353397301898285687.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P7595042619883351253

`A005994(n)+A002623(n)`
-/

namespace A032091.P7595042619883351253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005994 n + A002623 n

end

end A032091.P7595042619883351253

namespace A032091

/-- `A005994(n)+A002623(n)` -/
def P7595042619883351253.Spec : Prop :=
  ∀ n, P7595042619883351253.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P12196017178779977552

`2*A052938(n)*A058187(n)`
-/

namespace A032091.P12196017178779977552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A052938 n * A058187 n)

end

end A032091.P12196017178779977552

namespace A032091

/-- `2*A052938(n)*A058187(n)` -/
def P12196017178779977552.Spec : Prop :=
  ∀ n, P12196017178779977552.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P11020770342611807331

`A266769(n)+A055328(n+6)`
-/

namespace A032091.P11020770342611807331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266769 n + A055328 (n + 6)

end

end A032091.P11020770342611807331

namespace A032091

/-- `A266769(n)+A055328(n+6)` -/
def P11020770342611807331.Spec : Prop :=
  ∀ n, P11020770342611807331.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P1812717732773956317

`A032092(n+7)-A005995(n)`
-/

namespace A032091.P1812717732773956317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032092 (n + 7) - A005995 n

end

end A032091.P1812717732773956317

namespace A032091

/-- `A032092(n+7)-A005995(n)` -/
def P1812717732773956317.Spec : Prop :=
  ∀ n, P1812717732773956317.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P13258017192435049302

`A227327(n+1)+A026035(n+2)`
-/

namespace A032091.P13258017192435049302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227327 (n + 1) + A026035 (n + 2)

end

end A032091.P13258017192435049302

namespace A032091

/-- `A227327(n+1)+A026035(n+2)` -/
def P13258017192435049302.Spec : Prop :=
  ∀ n, P13258017192435049302.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P5144303674868988070

`A002623(n)+∑[A168380(n+1)]/2`
-/

namespace A032091.P5144303674868988070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168380 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002623 n : ℚ) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A032091.P5144303674868988070

namespace A032091

/-- `A002623(n)+∑[A168380(n+1)]/2` -/
def P5144303674868988070.Spec : Prop :=
  ∀ n, P5144303674868988070.a n = (A032091 (n + 6) : ℚ)

end A032091

/-! ## A032091.P719412548376316775

`A001752(n+1)-Δ[A001752(n)-a(n-1)]` with `a(0)=1`
-/

namespace A032091.P719412548376316775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A001752 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001752 (n + 1) - (f1 (n + 1) - f1 n)

end

end A032091.P719412548376316775

namespace A032091

/-- `A001752(n+1)-Δ[A001752(n)-a(n-1)]` -/
def P719412548376316775.Spec : Prop :=
  ∀ n, P719412548376316775.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P5083023519556706396

`A001752(n)+A002623(n)-A006918(n)`
-/

namespace A032091.P5083023519556706396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001752 n + (A002623 n - A006918 n)

end

end A032091.P5083023519556706396

namespace A032091

/-- `A001752(n)+A002623(n)-A006918(n)` -/
def P5083023519556706396.Spec : Prop :=
  ∀ n, P5083023519556706396.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P17676552346343462723

`A001752(n+1)+A002624(n)-A002624(n+1)`
-/

namespace A032091.P17676552346343462723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001752 (n + 1) + (A002624 n - A002624 (n + 1))

end

end A032091.P17676552346343462723

namespace A032091

/-- `A001752(n+1)+A002624(n)-A002624(n+1)` -/
def P17676552346343462723.Spec : Prop :=
  ∀ n, P17676552346343462723.a n = A032091 (n + 6)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17676552346343462723.correct : P17676552346343462723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032091] [A032091.P17676552346343462723.a, A032091.P3822543457742477574.a] [A001752, A001752.P12470666414723939498.a, A002624, A002624.P1336598652482183503.a]

end A032091

/-! ## A032091.P10667710051615587956

`2*∑[A006918(n+1)]`
-/

namespace A032091.P10667710051615587956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A032091.P10667710051615587956

namespace A032091

/-- `2*∑[A006918(n+1)]` -/
def P10667710051615587956.Spec : Prop :=
  ∀ n, P10667710051615587956.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P10624652151471172700

`A006918(n+1)+A001752(n)`
-/

namespace A032091.P10624652151471172700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (n + 1) + A001752 n

end

end A032091.P10624652151471172700

namespace A032091

/-- `A006918(n+1)+A001752(n)` -/
def P10624652151471172700.Spec : Prop :=
  ∀ n, P10624652151471172700.a n = A032091 (n + 6)

end A032091

/-! ## A032091.P124477751256986177

`A173196(n+2)+A005994(n)`
-/

namespace A032091.P124477751256986177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (n + 2) + A005994 n

end

end A032091.P124477751256986177

namespace A032091

/-- `A173196(n+2)+A005994(n)` -/
def P124477751256986177.Spec : Prop :=
  ∀ n, P124477751256986177.a n = A032091 (n + 6)

end A032091

/-!
# A032092: Number of reversible strings with n-1 beads of 2 colors. 5 beads are black. String is not palindromic.

The programs for A032092, the canonical program `A032092.P14804674449214355991` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032092 has offset 7).

The definition of A032092 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032092.P14804674449214355991

`ogf((3+x^2)/(1-3x+8x^3-6x^4-6x^5+8x^6-3x^8+x^9))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032092

/-- `ogf((3+x^2)/(1-3x+8x^3-6x^4-6x^5+8x^6-3x^8+x^9))` -/
def P14804674449214355991.Spec : Prop :=
  ∀ n, P14804674449214355991.a n = A032092 (n + 7)

theorem P14804674449214355991.correct : P14804674449214355991.Spec := by
  intro n
  simp only [A032092, Nat.add_sub_cancel]

end A032092

/-! ## A032092.P17259365878144111399

`∑[∑[A023857(or(1, n))]]`
-/

namespace A032092.P17259365878144111399
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023857 (Nat.lor 1 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032092.P17259365878144111399

namespace A032092

/-- `∑[∑[A023857(or(1, n))]]` -/
def P17259365878144111399.Spec : Prop :=
  ∀ n, P17259365878144111399.a n = A032092 (n + 7)

end A032092

/-! ## A032092.P16604826839316113601

`∑[∑[A016061(1+floor(n/2))]]`
-/

namespace A032092.P16604826839316113601
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016061 (1 + ⌊(n : ℚ) / 2⌋).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032092.P16604826839316113601

namespace A032092

/-- `∑[∑[A016061(1+floor(n/2))]]` -/
def P16604826839316113601.Spec : Prop :=
  ∀ n, P16604826839316113601.a n = A032092 (n + 7)

end A032092

/-! ## A032092.P3046294532890930848

`∑[∑[A002623(and(1, n+1)+n)]]`
-/

namespace A032092.P3046294532890930848
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 (Nat.land 1 (n + 1) + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032092.P3046294532890930848

namespace A032092

/-- `∑[∑[A002623(and(1, n+1)+n)]]` -/
def P3046294532890930848.Spec : Prop :=
  ∀ n, P3046294532890930848.a n = A032092 (n + 7)

end A032092

/-! ## A032092.P3537557736928468388

`A032091(n+6)+A005995(n)`
-/

namespace A032092.P3537557736928468388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032091 (n + 6) + A005995 n

end

end A032092.P3537557736928468388

namespace A032092

/-- `A032091(n+6)+A005995(n)` -/
def P3537557736928468388.Spec : Prop :=
  ∀ n, P3537557736928468388.a n = A032092 (n + 7)

end A032092

/-! ## A032092.P774260541620533607

`A011796(n+1)+A381289(n+7)+A011796(n+1)`
-/

namespace A032092.P774260541620533607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011796 (n + 1) + (A381289 (n + 7) + A011796 (n + 1))

end

end A032092.P774260541620533607

namespace A032092

/-- `A011796(n+1)+A381289(n+7)+A011796(n+1)` -/
def P774260541620533607.Spec : Prop :=
  ∀ n, P774260541620533607.a n = A032092 (n + 7)

end A032092

/-! ## A032092.P7556435773913078901

`A001753(n+1)+A001753(n)-A005995(n+1)`
-/

namespace A032092.P7556435773913078901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001753 (n + 1) + (A001753 n - A005995 (n + 1))

end

end A032092.P7556435773913078901

namespace A032092

/-- `A001753(n+1)+A001753(n)-A005995(n+1)` -/
def P7556435773913078901.Spec : Prop :=
  ∀ n, P7556435773913078901.a n = A032092 (n + 7)

/-- Found by the tactic `common_recurrence`. -/
theorem P7556435773913078901.correct : P7556435773913078901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032092, Nat.add_sub_cancel, A032092.P7556435773913078901.a, A032092.P14804674449214355991.a, A001753, A001753.P13219616173929067294.a, A005995, A005995.P16099808019141069959.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [3, 0, 1] [1, -3, 0, 8, -6, -6, 8, 0, -3, 1] [1] [1, -3, 0, 8, -6, -6, 8, 0, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, 0, 3] [1, -3, 0, 8, -6, -6, 8, 0, -3, 1] [1] [1, -3, 0, 8, -6, -6, 8, 0, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -5, 9, -5, -5, 9, -5, 1] [1, 2, 1] [1, -3, 0, 8, -6, -6, 8, 0, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -5, 9, -5, -5, 9, -5, 1] [1, 2, 1] [1, -3, 0, 8, -6, -6, 8, 0, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A032092

/-! ## A032092.P14284573592404269644

`∑[∑[A173196(or(1, n+2))]]`
-/

namespace A032092.P14284573592404269644
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (Nat.lor 1 (n + 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032092.P14284573592404269644

namespace A032092

/-- `∑[∑[A173196(or(1, n+2))]]` -/
def P14284573592404269644.Spec : Prop :=
  ∀ n, P14284573592404269644.a n = A032092 (n + 7)

end A032092

/-! ## A032092.P1908654120671294927

`A005995(n+2)-A005994(n+2)`
-/

namespace A032092.P1908654120671294927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005995 (n + 2) - A005994 (n + 2)

end

end A032092.P1908654120671294927

namespace A032092

/-- `A005995(n+2)-A005994(n+2)` -/
def P1908654120671294927.Spec : Prop :=
  ∀ n, P1908654120671294927.a n = A032092 (n + 7)

end A032092

/-!
# A032093: Number of reversible strings with n-1 beads of 2 colors. 6 beads are black. Strings are not palindromic.

The programs for A032093, the canonical program `A032093.P4455377691887345898` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032093 has offset 8).

The definition of A032093 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032093.P18318710588353891259

`ogf((3-9x+10x^2-6x^3+3x^4-x^5)/(1-7x+18x^2-14x^3-25x^4+63x^5-36x^6-36x^7+63x^8-25x^9-14x^10+18x^11-7x^12+x^13))`
-/

namespace A032093.P18318710588353891259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -9, 10, -6, 3, -1] [1, -7, 18, -14, -25, 63, -36, -36, 63, -25, -14, 18, -7, 1] n

end

end A032093.P18318710588353891259

namespace A032093

/-- `ogf((3-9x+10x^2-6x^3+3x^4-x^5)/(1-7x+18x^2-14x^3-25x^4+63x^5-36x^6-36x^7+63x^8-25x^9-14x^10+18x^11-7x^12+x^13))` -/
def P18318710588353891259.Spec : Prop :=
  ∀ n, P18318710588353891259.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P4455377691887345898

`1/2*(C(n+7, n+1)-C(floor((n+7)/2), floor((n+1)/2)))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032093

/-- `1/2*(C(n+7, n+1)-C(floor((n+7)/2), floor((n+1)/2)))` -/
def P4455377691887345898.Spec : Prop :=
  ∀ n, P4455377691887345898.a n = (A032093 (n + 8) : ℚ)

end A032093

/-! ## A032093.P17812668640305024204

`∑[A032092(n+7)]`
-/

namespace A032093.P17812668640305024204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032092 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032093.P17812668640305024204

namespace A032093

/-- `∑[A032092(n+7)]` -/
def P17812668640305024204.Spec : Prop :=
  ∀ n, P17812668640305024204.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P3205341844924071827

`A001769(n)+2*A038163(n)`
-/

namespace A032093.P3205341844924071827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001769 n + 2 * A038163 n

end

end A032093.P3205341844924071827

namespace A032093

/-- `A001769(n)+2*A038163(n)` -/
def P3205341844924071827.Spec : Prop :=
  ∀ n, P3205341844924071827.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P5781095117134345329

`A018210(n)+2*A028346(n)`
-/

namespace A032093.P5781095117134345329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018210 n + 2 * A028346 n

end

end A032093.P5781095117134345329

namespace A032093

/-- `A018210(n)+2*A028346(n)` -/
def P5781095117134345329.Spec : Prop :=
  ∀ n, P5781095117134345329.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P3656773545383770802

`A032094(n+9)-A018211(n)`
-/

namespace A032093.P3656773545383770802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032094 (n + 9) - A018211 n

end

end A032093.P3656773545383770802

namespace A032093

/-- `A032094(n+9)-A018211(n)` -/
def P3656773545383770802.Spec : Prop :=
  ∀ n, P3656773545383770802.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P1915724044452986596

`∑[A032091(n+6)+A005995(n)]`
-/

namespace A032093.P1915724044452986596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032091 (n + 6) + A005995 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032093.P1915724044452986596

namespace A032093

/-- `∑[A032091(n+6)+A005995(n)]` -/
def P1915724044452986596.Spec : Prop :=
  ∀ n, P1915724044452986596.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P15056893968894519832

`A096338(n+1)+2*A299335(n)`
-/

namespace A032093.P15056893968894519832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096338 (n + 1) + 2 * A299335 n

end

end A032093.P15056893968894519832

namespace A032093

/-- `A096338(n+1)+2*A299335(n)` -/
def P15056893968894519832.Spec : Prop :=
  ∀ n, P15056893968894519832.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P5881166937540992051

`A000580(n+8)-(A018211(n+1)+A018211(n))`
-/

namespace A032093.P5881166937540992051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 8) - (A018211 (n + 1) + A018211 n)

end

end A032093.P5881166937540992051

namespace A032093

/-- `A000580(n+8)-(A018211(n+1)+A018211(n))` -/
def P5881166937540992051.Spec : Prop :=
  ∀ n, P5881166937540992051.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P4082246925748832195

`∑[A005995(n+2)-A005994(n+2)]`
-/

namespace A032093.P4082246925748832195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005995 (n + 2) - A005994 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032093.P4082246925748832195

namespace A032093

/-- `∑[A005995(n+2)-A005994(n+2)]` -/
def P4082246925748832195.Spec : Prop :=
  ∀ n, P4082246925748832195.a n = A032093 (n + 8)

end A032093

/-! ## A032093.P14671345673237783185

`A034877(A000096(n+4)+6)`
-/

namespace A032093.P14671345673237783185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034877 (A000096 (n + 4) + 6).toNat

end

end A032093.P14671345673237783185

namespace A032093

/-- `A034877(A000096(n+4)+6)` -/
def P14671345673237783185.Spec : Prop :=
  ∀ n, P14671345673237783185.a n = A032093 (n + 8)

end A032093

/-!
# A032094: Number of reversible strings with n-1 beads of 2 colors. 7 beads are black. String is not palindromic.

The programs for A032094, the canonical program `A032094.P1520495427252306651` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032094 has offset 9).

The definition of A032094 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032094.P4412774192369965597

`ogf((4+4x^2)/(1-4x+2x^2+12x^3-17x^4-8x^5+28x^6-8x^7-17x^8+12x^9+2x^10-4x^11+x^12))`
-/

namespace A032094.P4412774192369965597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 0, 4] [1, -4, 2, 12, -17, -8, 28, -8, -17, 12, 2, -4, 1] n

end

end A032094.P4412774192369965597

namespace A032094

/-- `ogf((4+4x^2)/(1-4x+2x^2+12x^3-17x^4-8x^5+28x^6-8x^7-17x^8+12x^9+2x^10-4x^11+x^12))` -/
def P4412774192369965597.Spec : Prop :=
  ∀ n, P4412774192369965597.a n = A032094 (n + 9)

/-- Found by the tactic `common_recurrence`. -/
theorem P4412774192369965597.correct : P4412774192369965597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032094, Nat.add_sub_cancel, A032094.P4412774192369965597.a, A032094.P1520495427252306651.a, A031164, A031164.P3459973101546889219.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [4, 0, 4] [1, -4, 2, 12, -17, -8, 28, -8, -17, 12, 2, -4, 1] [1] [1, -4, 2, 12, -17, -8, 28, -8, -17, 12, 2, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 0, 1] [1, -4, 2, 12, -17, -8, 28, -8, -17, 12, 2, -4, 1] [1] [1, -4, 2, 12, -17, -8, 28, -8, -17, 12, 2, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A032094

/-! ## A032094.P1520495427252306651

`4*A031164(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A032094

/-- `4*A031164(n)` -/
def P1520495427252306651.Spec : Prop :=
  ∀ n, P1520495427252306651.a n = A032094 (n + 9)

theorem P1520495427252306651.correct : P1520495427252306651.Spec := by
  intro n
  simp only [A032094, Nat.add_sub_cancel]

end A032094

/-! ## A032094.P3916142530959066593

`∑[∑[A339355(1+n)/2]]`
-/

namespace A032094.P3916142530959066593
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A339355 (1 + n) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032094.P3916142530959066593

namespace A032094

/-- `∑[∑[A339355(1+n)/2]]` -/
def P3916142530959066593.Spec : Prop :=
  ∀ n, P3916142530959066593.a n = (A032094 (n + 9) : ℚ)

end A032094

/-! ## A032094.P7324588963211821762

`A032093(n+8)+A018211(n)`
-/

namespace A032094.P7324588963211821762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032093 (n + 8) + A018211 n

end

end A032094.P7324588963211821762

namespace A032094

/-- `A032093(n+8)+A018211(n)` -/
def P7324588963211821762.Spec : Prop :=
  ∀ n, P7324588963211821762.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P2858274438249687541

`A189976(n+8)+∑[∑[A032092(n+7)]]`
-/

namespace A032094.P2858274438249687541
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032092 (n + 7)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189976 (n + 8) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032094.P2858274438249687541

namespace A032094

/-- `A189976(n+8)+∑[∑[A032092(n+7)]]` -/
def P2858274438249687541.Spec : Prop :=
  ∀ n, P2858274438249687541.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P12482393826798482423

`Δ[A052267(n)-A177747(n)]`
-/

namespace A032094.P12482393826798482423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052267 n - A177747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A032094.P12482393826798482423

namespace A032094

/-- `Δ[A052267(n)-A177747(n)]` -/
def P12482393826798482423.Spec : Prop :=
  ∀ n, P12482393826798482423.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P13201841054259510607

`A000580(n+8)-A018211(n+1)`
-/

namespace A032094.P13201841054259510607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 8) - A018211 (n + 1)

end

end A032094.P13201841054259510607

namespace A032094

/-- `A000580(n+8)-A018211(n+1)` -/
def P13201841054259510607.Spec : Prop :=
  ∀ n, P13201841054259510607.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P5407744157225840819

`A001779(n+1)+A001779(n)-A018211(n+1)`
-/

namespace A032094.P5407744157225840819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001779 (n + 1) + (A001779 n - A018211 (n + 1))

end

end A032094.P5407744157225840819

namespace A032094

/-- `A001779(n+1)+A001779(n)-A018211(n+1)` -/
def P5407744157225840819.Spec : Prop :=
  ∀ n, P5407744157225840819.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P12629605928179854954

`A000581(n+9)-(A018211(n+1)+A000581(n+8))`
-/

namespace A032094.P12629605928179854954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 9) - (A018211 (n + 1) + A000581 (n + 8))

end

end A032094.P12629605928179854954

namespace A032094

/-- `A000581(n+9)-(A018211(n+1)+A000581(n+8))` -/
def P12629605928179854954.Spec : Prop :=
  ∀ n, P12629605928179854954.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P4126877006907028573

`A018211(n+2)-A018210(n+2)`
-/

namespace A032094.P4126877006907028573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018211 (n + 2) - A018210 (n + 2)

end

end A032094.P4126877006907028573

namespace A032094

/-- `A018211(n+2)-A018210(n+2)` -/
def P4126877006907028573.Spec : Prop :=
  ∀ n, P4126877006907028573.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P742396473767001378

`A034852(A000217(n+8)+7)`
-/

namespace A032094.P742396473767001378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034852 (A000217 (n + 8) + 7).toNat

end

end A032094.P742396473767001378

namespace A032094

/-- `A034852(A000217(n+8)+7)` -/
def P742396473767001378.Spec : Prop :=
  ∀ n, P742396473767001378.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P15873844338487706560

`A034877(A167499(n+5)+1)`
-/

namespace A032094.P15873844338487706560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034877 (A167499 (n + 5) + 1).toNat

end

end A032094.P15873844338487706560

namespace A032094

/-- `A034877(A167499(n+5)+1)` -/
def P15873844338487706560.Spec : Prop :=
  ∀ n, P15873844338487706560.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P6067332539528610634

`A034877(A155212(n+3)+1)`
-/

namespace A032094.P6067332539528610634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034877 (A155212 (n + 3) + 1).toNat

end

end A032094.P6067332539528610634

namespace A032094

/-- `A034877(A155212(n+3)+1)` -/
def P6067332539528610634.Spec : Prop :=
  ∀ n, P6067332539528610634.a n = A032094 (n + 9)

end A032094

/-! ## A032094.P11083551331587631567

`A159916(A000217(n+7)+7)`
-/

namespace A032094.P11083551331587631567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159916 (A000217 (n + 7) + 7).toNat

end

end A032094.P11083551331587631567

namespace A032094

/-- `A159916(A000217(n+7)+7)` -/
def P11083551331587631567.Spec : Prop :=
  ∀ n, P11083551331587631567.a n = A032094 (n + 9)

end A032094

/-!
# A032095: Number of reversible strings with n-1 black beads and n-1 white beads. String is not palindromic.

The programs for A032095, the canonical program `A032095.P17238562505437964512` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032095 has offset 1).

The definition of A032095 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A032095.P17238562505437964512

`A005317(A028310(n))-A027306(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A032095

/-- `A005317(A028310(n))-A027306(n)` -/
def P17238562505437964512.Spec : Prop :=
  ∀ n, P17238562505437964512.a n = A032095 (n + 1)

theorem P17238562505437964512.correct : P17238562505437964512.Spec := by
  intro n
  simp only [A032095, Nat.add_sub_cancel]

end A032095

/-! ## A032095.P1799255922477083278

`A088218(n)-A138364(A014681(n))`
-/

namespace A032095.P1799255922477083278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 n - A138364 (A014681 n).toNat

end

end A032095.P1799255922477083278

namespace A032095

/-- `A088218(n)-A138364(A014681(n))` -/
def P1799255922477083278.Spec : Prop :=
  ∀ n, P1799255922477083278.a n = A032095 (n + 1)

end A032095

/-! ## A032095.P11826724726282893016

`A011782(n)+A088218(n)-A027306(n)`
-/

namespace A032095.P11826724726282893016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + (A088218 n - A027306 n)

end

end A032095.P11826724726282893016

namespace A032095

/-- `A011782(n)+A088218(n)-A027306(n)` -/
def P11826724726282893016.Spec : Prop :=
  ∀ n, P11826724726282893016.a n = A032095 (n + 1)

end A032095

/-! ## A032095.P4314911285541810914

`A034852(∑[4*n])^ceil(sin(n)²)`
-/

namespace A032095.P4314911285541810914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034852 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) ^ (⌈Real.sin (n : ℝ) ^ 2⌉ : ℤ)

end

end A032095.P4314911285541810914

namespace A032095

/-- `A034852(∑[4*n])^ceil(sin(n)²)` -/
def P4314911285541810914.Spec : Prop :=
  ∀ n, P4314911285541810914.a n = (A032095 (n + 1) : ℚ)

end A032095

/-! ## A032095.P3326694832868093491

`A034852(A106232(n+1))`
-/

namespace A032095.P3326694832868093491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034852 (A106232 (n + 1)).toNat

end

end A032095.P3326694832868093491

namespace A032095

/-- `A034852(A106232(n+1))` -/
def P3326694832868093491.Spec : Prop :=
  ∀ n, P3326694832868093491.a n = A032095 (n + 1)

end A032095

/-! ## A032095.P8137228702234716178

`A034877((n-1)*2*n)`
-/

namespace A032095.P8137228702234716178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034877 (((n : ℤ) - 1) * (2 * n : ℤ)).toNat

end

end A032095.P8137228702234716178

namespace A032095

/-- `A034877((n-1)*2*n)` -/
def P8137228702234716178.Spec : Prop :=
  ∀ n, P8137228702234716178.a n = A032095 (n + 1)

end A032095

/-! ## A032095.P11378259293644389593

`A143596(A002061(n))`
-/

namespace A032095.P11378259293644389593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143596 (A002061 n).toNat

end

end A032095.P11378259293644389593

namespace A032095

/-- `A143596(A002061(n))` -/
def P11378259293644389593.Spec : Prop :=
  ∀ n, P11378259293644389593.a n = A032095 (n + 1)

end A032095

/-!
# A032096: "BHK" (reversible, identity, unlabeled) transform of 2,2,2,2,...

The programs for A032096, the canonical program `A032096.P2211039898956355850` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032096 has offset 1).

The definition of A032096 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032096.P8029898016068826149

`ogf((2-5x-4x^2+15x^3)/(1-4x+12x^3-9x^4))`
-/

namespace A032096.P8029898016068826149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -5, -4, 15] [1, -4, 0, 12, -9] n

end

end A032096.P8029898016068826149

namespace A032096

/-- `ogf((2-5x-4x^2+15x^3)/(1-4x+12x^3-9x^4))` -/
def P8029898016068826149.Spec : Prop :=
  ∀ n, P8029898016068826149.a n = A032096 (n + 1)

end A032096

/-! ## A032096.P2211039898956355850

`1/6*((-1)^(n+1)-5)*3^floor((n+1)/2)+3^n+2`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032096

/-- `1/6*((-1)^(n+1)-5)*3^floor((n+1)/2)+3^n+2` -/
def P2211039898956355850.Spec : Prop :=
  ∀ n, P2211039898956355850.a n = (A032096 (n + 1) : ℚ)

end A032096

/-! ## A032096.P16091602738477842812

`4*a(n-1)-12*a(n-3)+9*a(n-4)` with `a(0)=2, a(1)=3, a(2)=8, a(3)=23`
-/

namespace A032096.P16091602738477842812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 8, 23] fun n a =>
  4 * a (n - 1) - 12 * a (n - 3) + 9 * a (n - 4)

end

end A032096.P16091602738477842812

namespace A032096

/-- `4*a(n-1)-12*a(n-3)+9*a(n-4)` -/
def P16091602738477842812.Spec : Prop :=
  ∀ n, P16091602738477842812.a n = A032096 (n + 1)

end A032096

/-! ## A032096.P11494913001168712851

`record[A000244(A053735(n))-n+1]`
-/

namespace A032096.P11494913001168712851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A053735 n).toNat - (n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032096.P11494913001168712851

namespace A032096

/-- `record[A000244(A053735(n))-n+1]` -/
def P11494913001168712851.Spec : Prop :=
  ∀ n, P11494913001168712851.a n = A032096 (n + 1)

end A032096

/-! ## A032096.P12647216895982091877

`record[A030102(n)*A038500(n+1)+2]`
-/

namespace A032096.P12647216895982091877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030102 n * A038500 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A032096.P12647216895982091877

namespace A032096

/-- `record[A030102(n)*A038500(n+1)+2]` -/
def P12647216895982091877.Spec : Prop :=
  ∀ n, P12647216895982091877.a n = A032096 (n + 1)

end A032096

/-!
# A032097: "BHK" (reversible, identity, unlabeled) transform of 2,1,1,1,...

The programs for A032097, the canonical program `A032097.P6565567909403197490` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032097 has offset 1).

The definition of A032097 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032097.P6565567909403197490

`ogf((2-8x+9x^2+x^3-4x^4+x^5)/(1-5x+7x^2-x^3-3x^4+x^5))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032097

/-- `ogf((2-8x+9x^2+x^3-4x^4+x^5)/(1-5x+7x^2-x^3-3x^4+x^5))` -/
def P6565567909403197490.Spec : Prop :=
  ∀ n, P6565567909403197490.a n = A032097 (n + 1)

theorem P6565567909403197490.correct : P6565567909403197490.Spec := by
  intro n
  simp only [A032097, Nat.add_sub_cancel]

end A032097

/-! ## A032097.P1611958979588345420

`A250111(Δ[n²])+1`
-/

namespace A032097.P1611958979588345420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250111 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A032097.P1611958979588345420

namespace A032097

/-- `A250111(Δ[n²])+1` -/
def P1611958979588345420.Spec : Prop :=
  ∀ n, P1611958979588345420.a n = A032097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1611958979588345420.correct : P1611958979588345420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032097] [A032097.P1611958979588345420.f1, A032097.P1611958979588345420.a, A032097.P6565567909403197490.a] [A250111, A250111.P9353700149167756063.a]

end A032097

/-! ## A032097.P10695584995795538863

`A094292(n+1)+a(n-1)` with `a(0)=2, a(1)=2`
-/

namespace A032097.P10695584995795538863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  A094292 (n + 1) + a (n - 1)

end

end A032097.P10695584995795538863

namespace A032097

/-- `A094292(n+1)+a(n-1)` -/
def P10695584995795538863.Spec : Prop :=
  ∀ n, P10695584995795538863.a n = A032097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10695584995795538863.correct : P10695584995795538863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032097] [A032097.P10695584995795538863.a, A032097.P6565567909403197490.a] [A094292, A094292.P13575932326503500226.a]

end A032097

/-! ## A032097.P1091170355123022284

`A032090(A361871(n+2))`
-/

namespace A032097.P1091170355123022284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032090 (A361871 (n + 2)).toNat

end

end A032097.P1091170355123022284

namespace A032097

/-- `A032090(A361871(n+2))` -/
def P1091170355123022284.Spec : Prop :=
  ∀ n, P1091170355123022284.a n = A032097 (n + 1)

end A032097

/-! ## A032097.P15818866727528037418

`A254667(n+1)+A056014(n+2)-n`
-/

namespace A032097.P15818866727528037418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 (n + 1) + (A056014 (n + 2) - (n : ℤ))

end

end A032097.P15818866727528037418

namespace A032097

/-- `A254667(n+1)+A056014(n+2)-n` -/
def P15818866727528037418.Spec : Prop :=
  ∀ n, P15818866727528037418.a n = A032097 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15818866727528037418.correct : P15818866727528037418.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032097, Nat.add_sub_cancel, A032097.P15818866727528037418.a, A032097.P6565567909403197490.a, A056014, A056014.P5555984189579534083.a, A254667, A254667.P2919535167425035099.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, -8, 9, 1, -4, 1] [1, -5, 7, -1, -3, 1] [1, -2, 1] [1, -7, 18, -20, 6, 6, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 2, -2, 1] [1, -2, 1] [1, -5, 7, -1, -3, 1] [1, -7, 18, -20, 6, 6, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A032097

/-! ## A032097.P13345686960144557589

`A056014(n+2)+A233583(n+2)-n`
-/

namespace A032097.P13345686960144557589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056014 (n + 2) + (A233583 (n + 2) - (n : ℤ))

end

end A032097.P13345686960144557589

namespace A032097

/-- `A056014(n+2)+A233583(n+2)-n` -/
def P13345686960144557589.Spec : Prop :=
  ∀ n, P13345686960144557589.a n = A032097 (n + 1)

end A032097

/-! ## A032097.P2004215082428738759

`A020695(2*n)+1-A060312(2*(n+1))`
-/

namespace A032097.P2004215082428738759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (2 * n) + (1 - A060312 (2 * (n + 1)))

end

end A032097.P2004215082428738759

namespace A032097

/-- `A020695(2*n)+1-A060312(2*(n+1))` -/
def P2004215082428738759.Spec : Prop :=
  ∀ n, P2004215082428738759.a n = A032097 (n + 1)

end A032097

/-! ## A032097.P7771986918825383035

`A032089(A131507(∑[n+1]+2))`
-/

namespace A032097.P7771986918825383035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032089 (A131507 (∑ j ∈ Finset.range (n + 1), f1 j + 2)).toNat

end

end A032097.P7771986918825383035

namespace A032097

/-- `A032089(A131507(∑[n+1]+2))` -/
def P7771986918825383035.Spec : Prop :=
  ∀ n, P7771986918825383035.a n = A032097 (n + 1)

end A032097

/-!
# A032098: "BHK" (reversible, identity, unlabeled) transform of 3,3,3,3,...

The programs for A032098, the canonical program `A032098.P15718788751338354415` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032098 has offset 1).

The definition of A032098 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032098.P15718788751338354415

`ogf((3-15x+21x^2)/(1-7x+14x^2-8x^3))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032098

/-- `ogf((3-15x+21x^2)/(1-7x+14x^2-8x^3))` -/
def P15718788751338354415.Spec : Prop :=
  ∀ n, P15718788751338354415.a n = A032098 (n + 1)

theorem P15718788751338354415.correct : P15718788751338354415.Spec := by
  intro n
  simp only [A032098, Nat.add_sub_cancel]

end A032098

/-! ## A032098.P15359683592542954272

`3*(2^(2*(n+1)-3)-2^(n-1)+1)`
-/

namespace A032098.P15359683592542954272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 3 : ℤ) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1)

end

end A032098.P15359683592542954272

namespace A032098

/-- `3*(2^(2*(n+1)-3)-2^(n-1)+1)` -/
def P15359683592542954272.Spec : Prop :=
  ∀ n, P15359683592542954272.a n = (A032098 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15359683592542954272.correct : P15359683592542954272.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032098, Nat.add_sub_cancel, A032098.P15359683592542954272.a, A032098.P15718788751338354415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A032098

/-! ## A032098.P4253362312140971136

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=3, a(1)=6, a(2)=21`
-/

namespace A032098.P4253362312140971136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 6, 21] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A032098.P4253362312140971136

namespace A032098

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P4253362312140971136.Spec : Prop :=
  ∀ n, P4253362312140971136.a n = A032098 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4253362312140971136.correct : P4253362312140971136.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032098, Nat.add_sub_cancel, A032098.P4253362312140971136.a, A032098.P15718788751338354415.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A032098

/-! ## A032098.P922550094438422062

`3*(1+C(2^n, 2))`
-/

namespace A032098.P922550094438422062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (1 + Nat.choose (2 ^ n) 2)

end

end A032098.P922550094438422062

namespace A032098

/-- `3*(1+C(2^n, 2))` -/
def P922550094438422062.Spec : Prop :=
  ∀ n, (P922550094438422062.a n : ℤ) = A032098 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P922550094438422062.correct : P922550094438422062.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032098, Nat.add_sub_cancel, A032098.P922550094438422062.a, A032098.P15718788751338354415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A032098

/-! ## A032098.P4938660330693877620

`lcm(3, C(2^n, 2)+1)`
-/

namespace A032098.P4938660330693877620
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (Nat.choose (2 ^ n) 2 + 1)

end

end A032098.P4938660330693877620

namespace A032098

/-- `lcm(3, C(2^n, 2)+1)` -/
def P4938660330693877620.Spec : Prop :=
  ∀ n, (P4938660330693877620.a n : ℤ) = A032098 (n + 1)

end A032098

/-! ## A032098.P4277507053407182138

`∑{#}[2, C(2^n, 2)+#]`
-/

namespace A032098.P4277507053407182138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (2 ^ n) 2 + k)

end

end A032098.P4277507053407182138

namespace A032098

/-- `∑{#}[2, C(2^n, 2)+#]` -/
def P4277507053407182138.Spec : Prop :=
  ∀ n, (P4277507053407182138.a n : ℤ) = A032098 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4277507053407182138.correct : P4277507053407182138.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032098, Nat.add_sub_cancel, A032098.P4277507053407182138.f1, A032098.P4277507053407182138.a, A032098.P15718788751338354415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A032098

/-! ## A032098.P9208094965452827894

`∑[C(3*ceil(2^(n-1)), 2)]`
-/

namespace A032098.P9208094965452827894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032098.P9208094965452827894

namespace A032098

/-- `∑[C(3*ceil(2^(n-1)), 2)]` -/
def P9208094965452827894.Spec : Prop :=
  ∀ n, (P9208094965452827894.a n : ℤ) = A032098 (n + 1)

end A032098

/-! ## A032098.P7240712094776638562

`∑{#}[2, 3*C(2^n-1, #)]`
-/

namespace A032098.P7240712094776638562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 * Nat.choose ((2 ^ n : ℤ) - 1).toNat k

end

end A032098.P7240712094776638562

namespace A032098

/-- `∑{#}[2, 3*C(2^n-1, #)]` -/
def P7240712094776638562.Spec : Prop :=
  ∀ n, (P7240712094776638562.a n : ℤ) = A032098 (n + 1)

end A032098

/-! ## A032098.P6678961004550260280

`C(2^n, 2)+4^n-(2^n-3)`
-/

namespace A032098.P6678961004550260280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 ^ n) 2 + 4 ^ n : ℤ) - ((2 ^ n : ℤ) - 3)

end

end A032098.P6678961004550260280

namespace A032098

/-- `C(2^n, 2)+4^n-(2^n-3)` -/
def P6678961004550260280.Spec : Prop :=
  ∀ n, P6678961004550260280.a n = A032098 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6678961004550260280.correct : P6678961004550260280.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032098, Nat.add_sub_cancel, A032098.P6678961004550260280.a, A032098.P15718788751338354415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A032098

/-! ## A032098.P11899883969045199215

`3-Δ[2*(3*a(n-1)-4*a(n-2))]` with `a(0)=1, a(1)=1`
-/

namespace A032098.P11899883969045199215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * (3 * f1 (n - 1) - 4 * f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (f1 (n + 1) - f1 n)

end

end A032098.P11899883969045199215

namespace A032098

/-- `3-Δ[2*(3*a(n-1)-4*a(n-2))]` -/
def P11899883969045199215.Spec : Prop :=
  ∀ n, P11899883969045199215.a n = A032098 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11899883969045199215.correct : P11899883969045199215.Spec := by
  sequence_tactic Tactics.keepers_merged [A032098] [A032098.P11899883969045199215.f1, A032098.P11899883969045199215.a, A032098.P15718788751338354415.a] []

end A032098

/-! ## A032098.P3608293716347505485

`Δ[A134057(n)]+3`
-/

namespace A032098.P3608293716347505485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 3

end

end A032098.P3608293716347505485

namespace A032098

/-- `Δ[A134057(n)]+3` -/
def P3608293716347505485.Spec : Prop :=
  ∀ n, P3608293716347505485.a n = A032098 (n + 1)

end A032098

/-! ## A032098.P15397743527630036503

`A135094(2*n)+3`
-/

namespace A032098.P15397743527630036503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135094 (2 * n) + 3

end

end A032098.P15397743527630036503

namespace A032098

/-- `A135094(2*n)+3` -/
def P15397743527630036503.Spec : Prop :=
  ∀ n, P15397743527630036503.a n = A032098 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15397743527630036503.correct : P15397743527630036503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A032098] [A032098.P15397743527630036503.a, A032098.P15718788751338354415.a] [A135094, A135094.P1605669083351685691.a]

end A032098

/-! ## A032098.P14035829042564739011

`3*A006516(n)+3`
-/

namespace A032098.P14035829042564739011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006516 n + 3

end

end A032098.P14035829042564739011

namespace A032098

/-- `3*A006516(n)+3` -/
def P14035829042564739011.Spec : Prop :=
  ∀ n, P14035829042564739011.a n = A032098 (n + 1)

end A032098

/-! ## A032098.P17951267604548259433

`(A169726(n)+5)/2`
-/

namespace A032098.P17951267604548259433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169726 n + 5 : ℚ) / 2

end

end A032098.P17951267604548259433

namespace A032098

/-- `(A169726(n)+5)/2` -/
def P17951267604548259433.Spec : Prop :=
  ∀ n, P17951267604548259433.a n = (A032098 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17951267604548259433.correct : P17951267604548259433.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032098, Nat.add_sub_cancel, A032098.P17951267604548259433.a, A032098.P15718788751338354415.a, A169726, A169726.P11086986432710171647.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, -15, 21] [1, -7, 14, -8] [1] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A032098

/-! ## A032098.P6120618413586286427

`3*A170939(n)/2`
-/

namespace A032098.P6120618413586286427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A170939 n : ℚ) / 2

end

end A032098.P6120618413586286427

namespace A032098

/-- `3*A170939(n)/2` -/
def P6120618413586286427.Spec : Prop :=
  ∀ n, P6120618413586286427.a n = (A032098 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6120618413586286427.correct : P6120618413586286427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A032098, Nat.add_sub_cancel, A032098.P6120618413586286427.a, A032098.P15718788751338354415.a, A170939, A170939.P5981676099895761958.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, -15, 21] [1, -7, 14, -8] [1] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A032098

/-! ## A032098.P1427815262441015193

`Δ[3*(A006095(n)+n)]`
-/

namespace A032098.P1427815262441015193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A006095 n + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A032098.P1427815262441015193

namespace A032098

/-- `Δ[3*(A006095(n)+n)]` -/
def P1427815262441015193.Spec : Prop :=
  ∀ n, P1427815262441015193.a n = A032098 (n + 1)

end A032098

/-! ## A032098.P7810957090997296456

`3*C(A000079(n), 2)+3`
-/

namespace A032098.P7810957090997296456
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose (A000079 n).toNat 2 + 3

end

end A032098.P7810957090997296456

namespace A032098

/-- `3*C(A000079(n), 2)+3` -/
def P7810957090997296456.Spec : Prop :=
  ∀ n, (P7810957090997296456.a n : ℤ) = A032098 (n + 1)

end A032098

/-! ## A032098.P18219099209513039769

`3*C(A000225(n)+1, 2)+3`
-/

namespace A032098.P18219099209513039769
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose (A000225 n + 1).toNat 2 + 3

end

end A032098.P18219099209513039769

namespace A032098

/-- `3*C(A000225(n)+1, 2)+3` -/
def P18219099209513039769.Spec : Prop :=
  ∀ n, (P18219099209513039769.a n : ℤ) = A032098 (n + 1)

end A032098

/-! ## A032098.P3063828694617222584

`A170939(n)+A134169(n)`
-/

namespace A032098.P3063828694617222584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170939 n + A134169 n

end

end A032098.P3063828694617222584

namespace A032098

/-- `A170939(n)+A134169(n)` -/
def P3063828694617222584.Spec : Prop :=
  ∀ n, P3063828694617222584.a n = A032098 (n + 1)

end A032098

/-! ## A032098.P12959902310622724791

`A394960(n)+A161168(n)`
-/

namespace A032098.P12959902310622724791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394960 n + A161168 n

end

end A032098.P12959902310622724791

namespace A032098

/-- `A394960(n)+A161168(n)` -/
def P12959902310622724791.Spec : Prop :=
  ∀ n, P12959902310622724791.a n = A032098 (n + 1)

end A032098

/-!
# A032099: "BHK" (reversible, identity, unlabeled) transform of 1,2,3,4,...

The programs for A032099, the canonical program `A032099.P4370127730867099229` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A032099 has offset 1).

The definition of A032099 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A032099.P4370127730867099229

`ogf((1-3x+5x^3-3x^5+x^6)/(1-5x+5x^2+10x^3-22x^4+10x^5+5x^6-5x^7+x^8))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A032099

/-- `ogf((1-3x+5x^3-3x^5+x^6)/(1-5x+5x^2+10x^3-22x^4+10x^5+5x^6-5x^7+x^8))` -/
def P4370127730867099229.Spec : Prop :=
  ∀ n, P4370127730867099229.a n = A032099 (n + 1)

theorem P4370127730867099229.correct : P4370127730867099229.Spec := by
  intro n
  simp only [A032099, Nat.add_sub_cancel]

end A032099

/-! ## A032099.P9217517832218233789

`∑[A056014(n)+∑[A192352(n+1)]]`
-/

namespace A032099.P9217517832218233789
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192352 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056014 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A032099.P9217517832218233789

namespace A032099

/-- `∑[A056014(n)+∑[A192352(n+1)]]` -/
def P9217517832218233789.Spec : Prop :=
  ∀ n, P9217517832218233789.a n = A032099 (n + 1)

end A032099

/-! ## A032099.P8985304539786268955

`A285304(A358937(n))+n`
-/

namespace A032099.P8985304539786268955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285304 (A358937 n).toNat + (n : ℤ)

end

end A032099.P8985304539786268955

namespace A032099

/-- `A285304(A358937(n))+n` -/
def P8985304539786268955.Spec : Prop :=
  ∀ n, P8985304539786268955.a n = A032099 (n + 1)

end A032099

