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
import Seq.B000.C016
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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B007.C000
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
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A023800: Xenodromes: all digits in base 5 are different.

The programs for A023800, there is no canonical definition to state claims against.
-/

/-! ## A023800.P12129117918769790649

`eq[0, A107846(A007091(n))]`
-/

namespace A023800.P12129117918769790649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A007091 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023800.P12129117918769790649

/-! ## A023800.P11286381029898550720

`eq[0, A107846(A054047(n))]`
-/

namespace A023800.P11286381029898550720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A054047 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023800.P11286381029898550720

/-! ## A023800.P10107141129139739459

`eq[0, A107846(A001744(n+1))]`
-/

namespace A023800.P10107141129139739459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A001744 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023800.P10107141129139739459

/-! ## A023800.P9455417708866631452

`eq[0, A107846(A014263(n+1))]`
-/

namespace A023800.P9455417708866631452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A014263 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023800.P9455417708866631452

/-! ## A023800.P13230434321311933757

`eq[0, A107846(A072960(n+1))]`
-/

namespace A023800.P13230434321311933757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A072960 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023800.P13230434321311933757

/-! ## A023800.P6252831158480597609

`eq[0, A107846(A080228(n+1))]`
-/

namespace A023800.P6252831158480597609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A080228 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023800.P6252831158480597609

/-!
# A023801: Xenodromes: numbers such that all digits in base 6 are different.

The programs for A023801, there is no canonical definition to state claims against.
-/

/-! ## A023801.P16442369879700797976

`eq[1, A178788(A007092(n))]`
-/

namespace A023801.P16442369879700797976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 (A007092 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023801.P16442369879700797976

/-! ## A023801.P324280207362593166

`eq[0, A107846(record[A222248(n)])]`
-/

namespace A023801.P324280207362593166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222248 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023801.P324280207362593166

/-! ## A023801.P16649375788238490794

`eq[0, A107846(A202267(1+n))]`
-/

namespace A023801.P16649375788238490794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A202267 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023801.P16649375788238490794

/-! ## A023801.P9421328058165886828

`eq[1, A178788(A084984(n+1))]`
-/

namespace A023801.P9421328058165886828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 (A084984 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023801.P9421328058165886828

/-! ## A023801.P12992899136818511345

`eq[A137564(A276138(n+1)), A276138(n+1)]`
-/

namespace A023801.P12992899136818511345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (A276138 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276138 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023801.P12992899136818511345

/-! ## A023801.P10200781807040132213

`eq[1, A178788(A137386(n+1))]`
-/

namespace A023801.P10200781807040132213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 (A137386 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023801.P10200781807040132213

/-!
# A023802: Xenodromes: all digits in base 7 are different.

The programs for A023802, there is no canonical definition to state claims against.
-/

/-! ## A023802.P1368217629234185112

`eq[0, A107846(A007093(n))]`
-/

namespace A023802.P1368217629234185112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A007093 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023802.P1368217629234185112

/-! ## A023802.P3634103984576578704

`eq[0, A107846(A028374(n+1))]`
-/

namespace A023802.P3634103984576578704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A028374 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023802.P3634103984576578704

/-! ## A023802.P11006552091549787675

`eq[0, A107846(A168501(n+1))]`
-/

namespace A023802.P11006552091549787675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A168501 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023802.P11006552091549787675

/-! ## A023802.P11178586940222493590

`eq[0, A107846(A307913(n+1))]`
-/

namespace A023802.P11178586940222493590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A307913 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023802.P11178586940222493590

/-! ## A023802.P2446004394166939967

`lt[A321800(A007093(n)), A000007(n)]`
-/

namespace A023802.P2446004394166939967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321800 (A007093 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023802.P2446004394166939967

/-!
# A023803: Xenodromes: all digits in base 8 are different.

The programs for A023803, there is no canonical definition to state claims against.
-/

/-! ## A023803.P2862435221708400785

`eq[0, A107846(A007094(n))]`
-/

namespace A023803.P2862435221708400785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A007094 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023803.P2862435221708400785

/-! ## A023803.P12556065192286980854

`eq[0, A107846(A008541(n+1))]`
-/

namespace A023803.P12556065192286980854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A008541 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023803.P12556065192286980854

/-! ## A023803.P16983165297507746342

`lt[A107846(A007094(n)), A283149(n+1)]`
-/

namespace A023803.P16983165297507746342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A007094 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283149 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023803.P16983165297507746342

/-! ## A023803.P11494406625262483896

`eq[0, A107846(A008539(n+1))]`
-/

namespace A023803.P11494406625262483896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A008539 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023803.P11494406625262483896

/-! ## A023803.P3270009987174563333

`A043094(n)+A032741(A186729(n+1))`
-/

namespace A023803.P3270009987174563333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043094 n + A032741 (A186729 (n + 1)).toNat

end

end A023803.P3270009987174563333

/-! ## A023803.P17110779089721462335

`eq[1, A058281(A092352(n))]`
-/

namespace A023803.P17110779089721462335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058281 (A092352 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023803.P17110779089721462335

/-! ## A023803.P13054723095471283230

`A303776(A303775(comp[9*(n+1)]))`
-/

namespace A023803.P13054723095471283230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303776 (A303775 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A023803.P13054723095471283230

/-!
# A023804: Xenodromes: all digits in base 9 are different.

The programs for A023804, there is no canonical definition to state claims against.
-/

/-! ## A023804.P1836777793202091435

`eq[0, A107846(A007095(n))]`
-/

namespace A023804.P1836777793202091435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A007095 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023804.P1836777793202091435

/-! ## A023804.P1855738536194220545

`eq[0, A107846(A052383(1+n))]`
-/

namespace A023804.P1855738536194220545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A052383 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023804.P1855738536194220545

/-! ## A023804.P11364612812103072630

`eq[0, A107846(A052405(n+1))]`
-/

namespace A023804.P11364612812103072630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A052405 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023804.P11364612812103072630

/-! ## A023804.P10244361593913642022

`eq[1, A178788(A052413(n+1))]`
-/

namespace A023804.P10244361593913642022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 (A052413 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023804.P10244361593913642022

/-! ## A023804.P4310049429407324666

`eq[A052414(n+1), A137564(A052414(n+1))]`
-/

namespace A023804.P4310049429407324666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (A052414 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023804.P4310049429407324666

/-! ## A023804.P15382618451630726017

`eq[A052421(n+1), A137564(A052421(n+1))]`
-/

namespace A023804.P15382618451630726017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052421 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (A052421 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023804.P15382618451630726017

/-! ## A023804.P4637936512047838165

`eq[A052419(n+1), A320485(A052419(n+1))]`
-/

namespace A023804.P4637936512047838165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320485 (A052419 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023804.P4637936512047838165

/-! ## A023804.P18325184668980455515

`lt[n, A073731(lt[1, A262087(n)])]`
-/

namespace A023804.P18325184668980455515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262087 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073731 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) < f4 j) n + 10)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A023804.P18325184668980455515

/-! ## A023804.P14117634041693938560

`A136602(record[A331162(A008611(n))])`
-/

namespace A023804.P14117634041693938560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331162 (A008611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136602 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A023804.P14117634041693938560

/-!
# A023805: Xenodromes: all digits in base 11 are different.

The programs for A023805, the canonical program `A023805.P16094860154420374150` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023805 has offset 1).

The definition of A023805 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023805.P2012786314163934960

`comp[12*A095161(n)]`
-/

namespace A023805.P2012786314163934960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A095161 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P2012786314163934960

namespace A023805

/-- `comp[12*A095161(n)]` -/
def P2012786314163934960.Spec : Prop :=
  ∀ n, (P2012786314163934960.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P1773799173785206787

`comp[12*A185095(n)]`
-/

namespace A023805.P1773799173785206787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A185095 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P1773799173785206787

namespace A023805

/-- `comp[12*A185095(n)]` -/
def P1773799173785206787.Spec : Prop :=
  ∀ n, (P1773799173785206787.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P13593587780714107213

`comp[12*A196416(n)]`
-/

namespace A023805.P13593587780714107213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A196416 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P13593587780714107213

namespace A023805

/-- `comp[12*A196416(n)]` -/
def P13593587780714107213.Spec : Prop :=
  ∀ n, (P13593587780714107213.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P2044958399547219419

`comp[12*A034253(n+1)]`
-/

namespace A023805.P2044958399547219419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A034253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P2044958399547219419

namespace A023805

/-- `comp[12*A034253(n+1)]` -/
def P2044958399547219419.Spec : Prop :=
  ∀ n, (P2044958399547219419.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P748464324502394513

`comp[12*A137760(n+1)]`
-/

namespace A023805.P748464324502394513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A137760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P748464324502394513

namespace A023805

/-- `comp[12*A137760(n+1)]` -/
def P748464324502394513.Spec : Prop :=
  ∀ n, (P748464324502394513.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P7050560063038928548

`comp[12*A214018(n+1)]`
-/

namespace A023805.P7050560063038928548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A214018 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P7050560063038928548

namespace A023805

/-- `comp[12*A214018(n+1)]` -/
def P7050560063038928548.Spec : Prop :=
  ∀ n, (P7050560063038928548.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P18332487976509286772

`comp[12*A230764(n+1)]`
-/

namespace A023805.P18332487976509286772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A230764 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P18332487976509286772

namespace A023805

/-- `comp[12*A230764(n+1)]` -/
def P18332487976509286772.Spec : Prop :=
  ∀ n, (P18332487976509286772.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P17153176678642229216

`comp[12*A335519(n+1)]`
-/

namespace A023805.P17153176678642229216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A335519 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P17153176678642229216

namespace A023805

/-- `comp[12*A335519(n+1)]` -/
def P17153176678642229216.Spec : Prop :=
  ∀ n, (P17153176678642229216.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P9206347052526818853

`comp[12*A326154(n+2)]`
-/

namespace A023805.P9206347052526818853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A326154 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P9206347052526818853

namespace A023805

/-- `comp[12*A326154(n+2)]` -/
def P9206347052526818853.Spec : Prop :=
  ∀ n, (P9206347052526818853.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P17344672141636997541

`comp[lcm(12, A226629(n+1))]`
-/

namespace A023805.P17344672141636997541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 12 (A226629 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A023805.P17344672141636997541

namespace A023805

/-- `comp[lcm(12, A226629(n+1))]` -/
def P17344672141636997541.Spec : Prop :=
  ∀ n, (P17344672141636997541.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P16094860154420374150

`comp[∑[12*A078650(2^n)]]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023805

/-- `comp[∑[12*A078650(2^n)]]` -/
def P16094860154420374150.Spec : Prop :=
  ∀ n, (P16094860154420374150.a n : ℤ) = A023805 (n + 1)

theorem P16094860154420374150.correct : P16094860154420374150.Spec := by
  intro n
  simp only [A023805, Nat.add_sub_cancel]

end A023805

/-! ## A023805.P16359943129307468969

`comp[A092517(4*(4*n+3))]`
-/

namespace A023805.P16359943129307468969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092517 (4 * (4 * n + 3))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P16359943129307468969

namespace A023805

/-- `comp[A092517(4*(4*n+3))]` -/
def P16359943129307468969.Spec : Prop :=
  ∀ n, (P16359943129307468969.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P9612093001991863508

`comp[12*A067029(3*n+2)]`
-/

namespace A023805.P9612093001991863508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A067029 (3 * n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P9612093001991863508

namespace A023805

/-- `comp[12*A067029(3*n+2)]` -/
def P9612093001991863508.Spec : Prop :=
  ∀ n, (P9612093001991863508.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P13833622824129095979

`lt[A230404(A230399(n)), 3]`
-/

namespace A023805.P13833622824129095979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230404 (A230399 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A023805.P13833622824129095979

namespace A023805

/-- `lt[A230404(A230399(n)), 3]` -/
def P13833622824129095979.Spec : Prop :=
  ∀ n, (P13833622824129095979.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P9934634069829122642

`comp[12*A113993(A002262(n))]`
-/

namespace A023805.P9934634069829122642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A113993 (A002262 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P9934634069829122642

namespace A023805

/-- `comp[12*A113993(A002262(n))]` -/
def P9934634069829122642.Spec : Prop :=
  ∀ n, (P9934634069829122642.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P4243218035363782877

`lt[atan(A259965(n)), A051725(n)]`
-/

namespace A023805.P4243218035363782877
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A259965 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A023805.P4243218035363782877

namespace A023805

/-- `lt[atan(A259965(n)), A051725(n)]` -/
def P4243218035363782877.Spec : Prop :=
  ∀ n, (P4243218035363782877.a n : ℤ) = A023805 (n + 1)

end A023805

/-! ## A023805.P12834893447556284059

`comp[3*(n+1)*A123932(A000108(n))]`
-/

namespace A023805.P12834893447556284059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℤ) * A123932 (A000108 n).toNat)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023805.P12834893447556284059

namespace A023805

/-- `comp[3*(n+1)*A123932(A000108(n))]` -/
def P12834893447556284059.Spec : Prop :=
  ∀ n, (P12834893447556284059.a n : ℤ) = A023805 (n + 1)

end A023805

/-!
# A023806: Xenodromes: all digits in base 12 are different.

The programs for A023806, the canonical program `A023806.P3856621330274670461` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023806 has offset 1).

The definition of A023806 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023806.P5802641033514248305

`comp[13*A225634(n)]`
-/

namespace A023806.P5802641033514248305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A225634 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P5802641033514248305

namespace A023806

/-- `comp[13*A225634(n)]` -/
def P5802641033514248305.Spec : Prop :=
  ∀ n, (P5802641033514248305.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P1425256852285722391

`comp[13*A034356(n+1)]`
-/

namespace A023806.P1425256852285722391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A034356 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P1425256852285722391

namespace A023806

/-- `comp[13*A034356(n+1)]` -/
def P1425256852285722391.Spec : Prop :=
  ∀ n, (P1425256852285722391.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P1043909880795235254

`comp[13*A206437(n+1)]`
-/

namespace A023806.P1043909880795235254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A206437 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P1043909880795235254

namespace A023806

/-- `comp[13*A206437(n+1)]` -/
def P1043909880795235254.Spec : Prop :=
  ∀ n, (P1043909880795235254.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P14363318683780124559

`comp[13*A318360(n+1)]`
-/

namespace A023806.P14363318683780124559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A318360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P14363318683780124559

namespace A023806

/-- `comp[13*A318360(n+1)]` -/
def P14363318683780124559.Spec : Prop :=
  ∀ n, (P14363318683780124559.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P10153038154682347509

`comp[13*A324931(n+1)]`
-/

namespace A023806.P10153038154682347509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A324931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P10153038154682347509

namespace A023806

/-- `comp[13*A324931(n+1)]` -/
def P10153038154682347509.Spec : Prop :=
  ∀ n, (P10153038154682347509.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P17532008890950985194

`comp[13*A355813(n+1)]`
-/

namespace A023806.P17532008890950985194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A355813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P17532008890950985194

namespace A023806

/-- `comp[13*A355813(n+1)]` -/
def P17532008890950985194.Spec : Prop :=
  ∀ n, (P17532008890950985194.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P16047004914239161135

`comp[13*A367579(n+1)]`
-/

namespace A023806.P16047004914239161135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A367579 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P16047004914239161135

namespace A023806

/-- `comp[13*A367579(n+1)]` -/
def P16047004914239161135.Spec : Prop :=
  ∀ n, (P16047004914239161135.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P11819715160102933618

`comp[13*(A383460(n)+1)]`
-/

namespace A023806.P11819715160102933618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * (A383460 n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P11819715160102933618

namespace A023806

/-- `comp[13*(A383460(n)+1)]` -/
def P11819715160102933618.Spec : Prop :=
  ∀ n, (P11819715160102933618.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P15178878508613053678

`comp[13*A366636(2*n+1)]`
-/

namespace A023806.P15178878508613053678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A366636 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023806.P15178878508613053678

namespace A023806

/-- `comp[13*A366636(2*n+1)]` -/
def P15178878508613053678.Spec : Prop :=
  ∀ n, (P15178878508613053678.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P3856621330274670461

`comp[13*A008480(3*n+4)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023806

/-- `comp[13*A008480(3*n+4)]` -/
def P3856621330274670461.Spec : Prop :=
  ∀ n, (P3856621330274670461.a n : ℤ) = A023806 (n + 1)

theorem P3856621330274670461.correct : P3856621330274670461.Spec := by
  intro n
  simp only [A023806, Nat.add_sub_cancel]

end A023806

/-! ## A023806.P9445781723405699987

`lt[A107502(((2*(n+1)-(n+2))/gcd(2, n))²), 2]`
-/

namespace A023806.P9445781723405699987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107502 (SequenceMachineLib.roundAway ((((2 * (n + 1) : ℤ) - (n + 2 : ℤ) : ℚ) / (Nat.gcd 2 n : ℚ)) ^ 2)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A023806.P9445781723405699987

namespace A023806

/-- `lt[A107502(((2*(n+1)-(n+2))/gcd(2, n))²), 2]` -/
def P9445781723405699987.Spec : Prop :=
  ∀ n, (P9445781723405699987.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P7762781874386554943

`eq[2*n, A106614(2*n)%A171953(n+1)]`
-/

namespace A023806.P7762781874386554943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106614 (2 * n)) (A171953 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A023806.P7762781874386554943

namespace A023806

/-- `eq[2*n, A106614(2*n)%A171953(n+1)]` -/
def P7762781874386554943.Spec : Prop :=
  ∀ n, (P7762781874386554943.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P14633354538292407352

`eq[A106614(n), A261216(A000096(n))]`
-/

namespace A023806.P14633354538292407352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106614 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261216 (A000096 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023806.P14633354538292407352

namespace A023806

/-- `eq[A106614(n), A261216(A000096(n))]` -/
def P14633354538292407352.Spec : Prop :=
  ∀ n, (P14633354538292407352.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P7442945340727627708

`eq[A106614(n), A261216(A000217(n))]`
-/

namespace A023806.P7442945340727627708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106614 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261216 (A000217 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023806.P7442945340727627708

namespace A023806

/-- `eq[A106614(n), A261216(A000217(n))]` -/
def P7442945340727627708.Spec : Prop :=
  ∀ n, (P7442945340727627708.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P6990827554287037982

`A113763(A028310(n))%A123399(n+1)`
-/

namespace A023806.P6990827554287037982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113763 (A028310 n).toNat) (A123399 (n + 1))

end

end A023806.P6990827554287037982

namespace A023806

/-- `A113763(A028310(n))%A123399(n+1)` -/
def P6990827554287037982.Spec : Prop :=
  ∀ n, P6990827554287037982.a n = A023806 (n + 1)

end A023806

/-! ## A023806.P10785646303984358801

`lt[A107498(n²), 2]`
-/

namespace A023806.P10785646303984358801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107498 (n ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A023806.P10785646303984358801

namespace A023806

/-- `lt[A107498(n²), 2]` -/
def P10785646303984358801.Spec : Prop :=
  ∀ n, (P10785646303984358801.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P12848819953518505509

`lt[A107500(n²), 2]`
-/

namespace A023806.P12848819953518505509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107500 (n ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A023806.P12848819953518505509

namespace A023806

/-- `lt[A107500(n²), 2]` -/
def P12848819953518505509.Spec : Prop :=
  ∀ n, (P12848819953518505509.a n : ℤ) = A023806 (n + 1)

end A023806

/-! ## A023806.P7893882350549842405

`lt[A107502(n²), 2]`
-/

namespace A023806.P7893882350549842405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107502 (n ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A023806.P7893882350549842405

namespace A023806

/-- `lt[A107502(n²), 2]` -/
def P7893882350549842405.Spec : Prop :=
  ∀ n, (P7893882350549842405.a n : ℤ) = A023806 (n + 1)

end A023806

/-!
# A023807: Xenodromes: all digits in base 13 are different.

The programs for A023807, the canonical program `A023807.P955337341818787670` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023807 has offset 1).

The definition of A023807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023807.P10294131500321428340

`comp[14*A103922(n)]`
-/

namespace A023807.P10294131500321428340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A103922 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023807.P10294131500321428340

namespace A023807

/-- `comp[14*A103922(n)]` -/
def P10294131500321428340.Spec : Prop :=
  ∀ n, (P10294131500321428340.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P12747458579617701191

`comp[14*A177862(n)]`
-/

namespace A023807.P12747458579617701191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A177862 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023807.P12747458579617701191

namespace A023807

/-- `comp[14*A177862(n)]` -/
def P12747458579617701191.Spec : Prop :=
  ∀ n, (P12747458579617701191.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P2415661789361347896

`comp[A052410(T(n-1,k)+T(n-1,k-1))]` with `a(0)=14`
-/

namespace A023807.P2415661789361347896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [14] fun n f1 =>
  A052410 (SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023807.P2415661789361347896

namespace A023807

/-- `comp[A052410(T(n-1,k)+T(n-1,k-1))]` -/
def P2415661789361347896.Spec : Prop :=
  ∀ n, (P2415661789361347896.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P11242777701033063310

`comp[14*A114733(n+1)]`
-/

namespace A023807.P11242777701033063310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A114733 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023807.P11242777701033063310

namespace A023807

/-- `comp[14*A114733(n+1)]` -/
def P11242777701033063310.Spec : Prop :=
  ∀ n, (P11242777701033063310.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P13485175405325021047

`comp[14*A300383(n+1)]`
-/

namespace A023807.P13485175405325021047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A300383 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023807.P13485175405325021047

namespace A023807

/-- `comp[14*A300383(n+1)]` -/
def P13485175405325021047.Spec : Prop :=
  ∀ n, (P13485175405325021047.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P9697276261080496296

`comp[14*A397358(n+1)]`
-/

namespace A023807.P9697276261080496296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A397358 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023807.P9697276261080496296

namespace A023807

/-- `comp[14*A397358(n+1)]` -/
def P9697276261080496296.Spec : Prop :=
  ∀ n, (P9697276261080496296.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P1412955770547847084

`lt[A280193(n)^A016355(n), 2]`
-/

namespace A023807.P1412955770547847084
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280193 n : ℚ) ^ (A016355 n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A023807.P1412955770547847084

namespace A023807

/-- `lt[A280193(n)^A016355(n), 2]` -/
def P1412955770547847084.Spec : Prop :=
  ∀ n, (P1412955770547847084.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P5222278256783485247

`comp[Δ[A042967(A007090(n+1))]]`
-/

namespace A023807.P5222278256783485247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042967 (A007090 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023807.P5222278256783485247

namespace A023807

/-- `comp[Δ[A042967(A007090(n+1))]]` -/
def P5222278256783485247.Spec : Prop :=
  ∀ n, (P5222278256783485247.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P9750873228371417232

`comp[14*A056239(A138204(n+1))]`
-/

namespace A023807.P9750873228371417232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A056239 (A138204 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023807.P9750873228371417232

namespace A023807

/-- `comp[14*A056239(A138204(n+1))]` -/
def P9750873228371417232.Spec : Prop :=
  ∀ n, (P9750873228371417232.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P12614681605335015635

`lt[A055396(n+1)^A016355(n), 2]`
-/

namespace A023807.P12614681605335015635
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055396 (n + 1) : ℚ) ^ (A016355 n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A023807.P12614681605335015635

namespace A023807

/-- `lt[A055396(n+1)^A016355(n), 2]` -/
def P12614681605335015635.Spec : Prop :=
  ∀ n, (P12614681605335015635.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P13742204405563744353

`lt[A016402(n)-(ϕ-n), A014681(n)]`
-/

namespace A023807.P13742204405563744353
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A016402 n : ℝ) - (Real.goldenRatio - (n : ℝ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A023807.P13742204405563744353

namespace A023807

/-- `lt[A016402(n)-(ϕ-n), A014681(n)]` -/
def P13742204405563744353.Spec : Prop :=
  ∀ n, (P13742204405563744353.a n : ℤ) = A023807 (n + 1)

end A023807

/-! ## A023807.P15955829020762714652

`record[A210247(4*n+1)+A008611(n)]`
-/

namespace A023807.P15955829020762714652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210247 (4 * n + 1) + A008611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023807.P15955829020762714652

namespace A023807

/-- `record[A210247(4*n+1)+A008611(n)]` -/
def P15955829020762714652.Spec : Prop :=
  ∀ n, P15955829020762714652.a n = A023807 (n + 1)

end A023807

/-! ## A023807.P17961448290836859164

`record[A155940(n+1)-A000034(n)]`
-/

namespace A023807.P17961448290836859164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155940 (n + 1) - A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023807.P17961448290836859164

namespace A023807

/-- `record[A155940(n+1)-A000034(n)]` -/
def P17961448290836859164.Spec : Prop :=
  ∀ n, P17961448290836859164.a n = A023807 (n + 1)

end A023807

/-! ## A023807.P955337341818787670

`lt[A247555(2*n), A087508(A109048(9*n+14))]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023807

/-- `lt[A247555(2*n), A087508(A109048(9*n+14))]` -/
def P955337341818787670.Spec : Prop :=
  ∀ n, (P955337341818787670.a n : ℤ) = A023807 (n + 1)

theorem P955337341818787670.correct : P955337341818787670.Spec := by
  intro n
  simp only [A023807, Nat.add_sub_cancel]

end A023807

/-! ## A023807.P4850500706551009434

`A003056(∑[n]+1)+floor((n-1)/13)`
-/

namespace A023807.P4850500706551009434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + ⌊((n : ℤ) - 1 : ℚ) / 13⌋

end

end A023807.P4850500706551009434

namespace A023807

/-- `A003056(∑[n]+1)+floor((n-1)/13)` -/
def P4850500706551009434.Spec : Prop :=
  ∀ n, P4850500706551009434.a n = A023807 (n + 1)

end A023807

/-! ## A023807.P5815027811042309532

`eq[A000982(n), A106608(A000982(n))]`
-/

namespace A023807.P5815027811042309532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106608 (A000982 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023807.P5815027811042309532

namespace A023807

/-- `eq[A000982(n), A106608(A000982(n))]` -/
def P5815027811042309532.Spec : Prop :=
  ∀ n, (P5815027811042309532.a n : ℤ) = A023807 (n + 1)

end A023807

/-!
# A023808: Xenodromes: all digits in base 14 are different.

The programs for A023808, the canonical program `A023808.P7040097913653818230` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023808 has offset 1).

The definition of A023808 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023808.P148921612897477124

`comp[15*A224697(n)]`
-/

namespace A023808.P148921612897477124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A224697 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P148921612897477124

namespace A023808

/-- `comp[15*A224697(n)]` -/
def P148921612897477124.Spec : Prop :=
  ∀ n, (P148921612897477124.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P7944174732638654554

`comp[15*A234922(n+1)]`
-/

namespace A023808.P7944174732638654554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A234922 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P7944174732638654554

namespace A023808

/-- `comp[15*A234922(n+1)]` -/
def P7944174732638654554.Spec : Prop :=
  ∀ n, (P7944174732638654554.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P7650945190866863273

`comp[15*A266531(n+1)]`
-/

namespace A023808.P7650945190866863273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A266531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P7650945190866863273

namespace A023808

/-- `comp[15*A266531(n+1)]` -/
def P7650945190866863273.Spec : Prop :=
  ∀ n, (P7650945190866863273.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P1991765192019985670

`comp[15*A305556(n+1)]`
-/

namespace A023808.P1991765192019985670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A305556 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P1991765192019985670

namespace A023808

/-- `comp[15*A305556(n+1)]` -/
def P1991765192019985670.Spec : Prop :=
  ∀ n, (P1991765192019985670.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P3621355979783034642

`comp[15*A375030(n+1)]`
-/

namespace A023808.P3621355979783034642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A375030 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P3621355979783034642

namespace A023808

/-- `comp[15*A375030(n+1)]` -/
def P3621355979783034642.Spec : Prop :=
  ∀ n, (P3621355979783034642.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P2718015252978093053

`comp[15*A379046(n+1)]`
-/

namespace A023808.P2718015252978093053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A379046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P2718015252978093053

namespace A023808

/-- `comp[15*A379046(n+1)]` -/
def P2718015252978093053.Spec : Prop :=
  ∀ n, (P2718015252978093053.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P11544804686868266882

`comp[15*A385581(n+1)]`
-/

namespace A023808.P11544804686868266882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A385581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P11544804686868266882

namespace A023808

/-- `comp[15*A385581(n+1)]` -/
def P11544804686868266882.Spec : Prop :=
  ∀ n, (P11544804686868266882.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P16060186128094705680

`comp[15*A000120(2*n+1)]`
-/

namespace A023808.P16060186128094705680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A000120 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P16060186128094705680

namespace A023808

/-- `comp[15*A000120(2*n+1)]` -/
def P16060186128094705680.Spec : Prop :=
  ∀ n, (P16060186128094705680.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P10676445063427587077

`comp[record[A195035(A286001(n+1))]]`
-/

namespace A023808.P10676445063427587077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195035 (A286001 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P10676445063427587077

namespace A023808

/-- `comp[record[A195035(A286001(n+1))]]` -/
def P10676445063427587077.Spec : Prop :=
  ∀ n, (P10676445063427587077.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P6340561938048922208

`comp[15*A032741(A060546(2*(n+1)))]`
-/

namespace A023808.P6340561938048922208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A032741 (A060546 (2 * (n + 1))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P6340561938048922208

namespace A023808

/-- `comp[15*A032741(A060546(2*(n+1)))]` -/
def P6340561938048922208.Spec : Prop :=
  ∀ n, (P6340561938048922208.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P4296582838453424880

`lt[A010815(A023172(n+1)), A159852(2*n)]`
-/

namespace A023808.P4296582838453424880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A023172 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159852 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023808.P4296582838453424880

namespace A023808

/-- `lt[A010815(A023172(n+1)), A159852(2*n)]` -/
def P4296582838453424880.Spec : Prop :=
  ∀ n, (P4296582838453424880.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P15089767638145172606

`comp[∑[15-A180649(n)]]`
-/

namespace A023808.P15089767638145172606
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 - A180649 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P15089767638145172606

namespace A023808

/-- `comp[∑[15-A180649(n)]]` -/
def P15089767638145172606.Spec : Prop :=
  ∀ n, (P15089767638145172606.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P7040097913653818230

`comp[5*∏{e}[4*3^n, #+1]]`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A023808

/-- `comp[5*∏{e}[4*3^n, #+1]]` -/
def P7040097913653818230.Spec : Prop :=
  ∀ n, (P7040097913653818230.a n : ℤ) = A023808 (n + 1)

theorem P7040097913653818230.correct : P7040097913653818230.Spec := by
  intro n
  simp only [A023808, Nat.add_sub_cancel]

end A023808

/-! ## A023808.P8230871160235400857

`comp[15*A352533(n+3)]`
-/

namespace A023808.P8230871160235400857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A352533 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P8230871160235400857

namespace A023808

/-- `comp[15*A352533(n+3)]` -/
def P8230871160235400857.Spec : Prop :=
  ∀ n, (P8230871160235400857.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P17356557502863475067

`comp[15*A047875(2*n+1)]`
-/

namespace A023808.P17356557502863475067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A047875 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023808.P17356557502863475067

namespace A023808

/-- `comp[15*A047875(2*n+1)]` -/
def P17356557502863475067.Spec : Prop :=
  ∀ n, (P17356557502863475067.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P4796457437978073466

`lt[A010815(A028982(n+1)), A003893(n)]`
-/

namespace A023808.P4796457437978073466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A028982 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003893 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023808.P4796457437978073466

namespace A023808

/-- `lt[A010815(A028982(n+1)), A003893(n)]` -/
def P4796457437978073466.Spec : Prop :=
  ∀ n, (P4796457437978073466.a n : ℤ) = A023808 (n + 1)

end A023808

/-! ## A023808.P5315722906536150078

`lt[A010815(A341983(n+4)), A003893(n)]`
-/

namespace A023808.P5315722906536150078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A341983 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003893 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023808.P5315722906536150078

namespace A023808

/-- `lt[A010815(A341983(n+4)), A003893(n)]` -/
def P5315722906536150078.Spec : Prop :=
  ∀ n, (P5315722906536150078.a n : ℤ) = A023808 (n + 1)

end A023808

/-!
# A023809: Xenodromes: all digits in base 15 are different.

The programs for A023809, the canonical program `A023809.P3270166655072433697` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023809 has offset 1).

The definition of A023809 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023809.P16552345055549805232

`comp[16*A112061(n+1)]`
-/

namespace A023809.P16552345055549805232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A112061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023809.P16552345055549805232

namespace A023809

/-- `comp[16*A112061(n+1)]` -/
def P16552345055549805232.Spec : Prop :=
  ∀ n, (P16552345055549805232.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P17291920912046757422

`comp[16*A162911(n+1)]`
-/

namespace A023809.P17291920912046757422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A162911 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023809.P17291920912046757422

namespace A023809

/-- `comp[16*A162911(n+1)]` -/
def P17291920912046757422.Spec : Prop :=
  ∀ n, (P17291920912046757422.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P7964169274962491359

`comp[16*A191857(n+1)]`
-/

namespace A023809.P7964169274962491359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A191857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023809.P7964169274962491359

namespace A023809

/-- `comp[16*A191857(n+1)]` -/
def P7964169274962491359.Spec : Prop :=
  ∀ n, (P7964169274962491359.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P2474676476348506465

`comp[16*A208825(n+1)]`
-/

namespace A023809.P2474676476348506465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A208825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023809.P2474676476348506465

namespace A023809

/-- `comp[16*A208825(n+1)]` -/
def P2474676476348506465.Spec : Prop :=
  ∀ n, (P2474676476348506465.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P16381510157255993174

`comp[16*A299755(n+1)]`
-/

namespace A023809.P16381510157255993174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A299755 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023809.P16381510157255993174

namespace A023809

/-- `comp[16*A299755(n+1)]` -/
def P16381510157255993174.Spec : Prop :=
  ∀ n, (P16381510157255993174.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P10613919768880012960

`comp[16*A329631(n+1)]`
-/

namespace A023809.P10613919768880012960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A329631 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023809.P10613919768880012960

namespace A023809

/-- `comp[16*A329631(n+1)]` -/
def P10613919768880012960.Spec : Prop :=
  ∀ n, (P10613919768880012960.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P7164563605422213445

`lt[n², 3*A000118(n²)]`
-/

namespace A023809.P7164563605422213445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A023809.P7164563605422213445

namespace A023809

/-- `lt[n², 3*A000118(n²)]` -/
def P7164563605422213445.Spec : Prop :=
  ∀ n, (P7164563605422213445.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P9679036454775859966

`comp[16*A046053(3*n+2)]`
-/

namespace A023809.P9679036454775859966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A046053 (3 * n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023809.P9679036454775859966

namespace A023809

/-- `comp[16*A046053(3*n+2)]` -/
def P9679036454775859966.Spec : Prop :=
  ∀ n, (P9679036454775859966.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P8812709515834270232

`A051628(2^floor(abs(1-n)/15))+n`
-/

namespace A023809.P8812709515834270232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051628 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(|1 - (n : ℤ)| : ℚ) / 15⌋ : ℤ))).toNat + (n : ℤ)

end

end A023809.P8812709515834270232

namespace A023809

/-- `A051628(2^floor(abs(1-n)/15))+n` -/
def P8812709515834270232.Spec : Prop :=
  ∀ n, P8812709515834270232.a n = A023809 (n + 1)

end A023809

/-! ## A023809.P3270166655072433697

`lt[A071178(A253563(n)), 5]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023809

/-- `lt[A071178(A253563(n)), 5]` -/
def P3270166655072433697.Spec : Prop :=
  ∀ n, (P3270166655072433697.a n : ℤ) = A023809 (n + 1)

theorem P3270166655072433697.correct : P3270166655072433697.Spec := by
  intro n
  simp only [A023809, Nat.add_sub_cancel]

end A023809

/-! ## A023809.P12903441852770740785

`lt[A011848(n), A000118(n²)]`
-/

namespace A023809.P12903441852770740785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011848 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P12903441852770740785

namespace A023809

/-- `lt[A011848(n), A000118(n²)]` -/
def P12903441852770740785.Spec : Prop :=
  ∀ n, (P12903441852770740785.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P4810747619397495779

`lt[A036404(n), A000118(n²)]`
-/

namespace A023809.P4810747619397495779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036404 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P4810747619397495779

namespace A023809

/-- `lt[A036404(n), A000118(n²)]` -/
def P4810747619397495779.Spec : Prop :=
  ∀ n, (P4810747619397495779.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P4847110724020916608

`lt[A054925(n), A000118(n²)]`
-/

namespace A023809.P4847110724020916608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054925 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P4847110724020916608

namespace A023809

/-- `lt[A054925(n), A000118(n²)]` -/
def P4847110724020916608.Spec : Prop :=
  ∀ n, (P4847110724020916608.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P5688002422623198781

`lt[A083854(n), A000118(n²)]`
-/

namespace A023809.P5688002422623198781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083854 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P5688002422623198781

namespace A023809

/-- `lt[A083854(n), A000118(n²)]` -/
def P5688002422623198781.Spec : Prop :=
  ∀ n, (P5688002422623198781.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P14418862953204989099

`lt[A147685(n), A000118(n²)]`
-/

namespace A023809.P14418862953204989099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147685 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P14418862953204989099

namespace A023809

/-- `lt[A147685(n), A000118(n²)]` -/
def P14418862953204989099.Spec : Prop :=
  ∀ n, (P14418862953204989099.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P10959053111644537276

`lt[A004526(n)², A000118(n²)]`
-/

namespace A023809.P10959053111644537276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P10959053111644537276

namespace A023809

/-- `lt[A004526(n)², A000118(n²)]` -/
def P10959053111644537276.Spec : Prop :=
  ∀ n, (P10959053111644537276.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P6332620572094211847

`lt[A026741(n)², A000118(n²)]`
-/

namespace A023809.P6332620572094211847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P6332620572094211847

namespace A023809

/-- `lt[A026741(n)², A000118(n²)]` -/
def P6332620572094211847.Spec : Prop :=
  ∀ n, (P6332620572094211847.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P5249856188288168934

`lt[A004125(n+1), A000118(n²)]`
-/

namespace A023809.P5249856188288168934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004125 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P5249856188288168934

namespace A023809

/-- `lt[A004125(n+1), A000118(n²)]` -/
def P5249856188288168934.Spec : Prop :=
  ∀ n, (P5249856188288168934.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P7919460958923791082

`lt[A006995(n+1), A000118(n²)]`
-/

namespace A023809.P7919460958923791082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P7919460958923791082

namespace A023809

/-- `lt[A006995(n+1), A000118(n²)]` -/
def P7919460958923791082.Spec : Prop :=
  ∀ n, (P7919460958923791082.a n : ℤ) = A023809 (n + 1)

end A023809

/-! ## A023809.P1069472826548207986

`lt[A014190(n+1), A000118(n²)]`
-/

namespace A023809.P1069472826548207986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023809.P1069472826548207986

namespace A023809

/-- `lt[A014190(n+1), A000118(n²)]` -/
def P1069472826548207986.Spec : Prop :=
  ∀ n, (P1069472826548207986.a n : ℤ) = A023809 (n + 1)

end A023809

/-!
# A023810: Xenodromes: all digits in base 16 are different.

The programs for A023810, the canonical program `A023810.P2950296800096099102` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023810 has offset 1).

The definition of A023810 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 241 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023810.P876912871620545934

`comp[17*A119704(n)]`
-/

namespace A023810.P876912871620545934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A119704 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P876912871620545934

namespace A023810

/-- `comp[17*A119704(n)]` -/
def P876912871620545934.Spec : Prop :=
  ∀ n, (P876912871620545934.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P12161353634001383318

`comp[17*A112868(n+1)]`
-/

namespace A023810.P12161353634001383318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A112868 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P12161353634001383318

namespace A023810

/-- `comp[17*A112868(n+1)]` -/
def P12161353634001383318.Spec : Prop :=
  ∀ n, (P12161353634001383318.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P18068890075580701324

`comp[17*A273263(n+1)]`
-/

namespace A023810.P18068890075580701324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A273263 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P18068890075580701324

namespace A023810

/-- `comp[17*A273263(n+1)]` -/
def P18068890075580701324.Spec : Prop :=
  ∀ n, (P18068890075580701324.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P2278983394799626840

`comp[A008599(A228720(1+n))]`
-/

namespace A023810.P2278983394799626840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008599 (A228720 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P2278983394799626840

namespace A023810

/-- `comp[A008599(A228720(1+n))]` -/
def P2278983394799626840.Spec : Prop :=
  ∀ n, (P2278983394799626840.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P2950296800096099102

`record[A106618(n)%A309002(n+1)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023810

/-- `record[A106618(n)%A309002(n+1)]` -/
def P2950296800096099102.Spec : Prop :=
  ∀ n, P2950296800096099102.a n = A023810 (n + 1)

theorem P2950296800096099102.correct : P2950296800096099102.Spec := by
  intro n
  simp only [A023810, Nat.add_sub_cancel]

end A023810

/-! ## A023810.P17336958312297870121

`record[n-val(A309002(A028310(n)), 17)]`
-/

namespace A023810.P17336958312297870121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.valuation (A309002 (A028310 n).toNat).toNat 17 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023810.P17336958312297870121

namespace A023810

/-- `record[n-val(A309002(A028310(n)), 17)]` -/
def P17336958312297870121.Spec : Prop :=
  ∀ n, P17336958312297870121.a n = A023810 (n + 1)

end A023810

/-! ## A023810.P12204027049365773793

`lt[A067401(n+1), A190134(n+3)]`
-/

namespace A023810.P12204027049365773793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190134 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A023810.P12204027049365773793

namespace A023810

/-- `lt[A067401(n+1), A190134(n+3)]` -/
def P12204027049365773793.Spec : Prop :=
  ∀ n, (P12204027049365773793.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P9690172366284065956

`eq[A106618(n), A268820(A000217(n))]`
-/

namespace A023810.P9690172366284065956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106618 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268820 (A000217 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023810.P9690172366284065956

namespace A023810

/-- `eq[A106618(n), A268820(A000217(n))]` -/
def P9690172366284065956.Spec : Prop :=
  ∀ n, (P9690172366284065956.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P15441424267212004784

`eq[A106618(n), A160638(A160638(n))]`
-/

namespace A023810.P15441424267212004784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106618 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160638 (A160638 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023810.P15441424267212004784

namespace A023810

/-- `eq[A106618(n), A160638(A160638(n))]` -/
def P15441424267212004784.Spec : Prop :=
  ∀ n, (P15441424267212004784.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P12238136946776730887

`eq[A106618(n), A217558(A217558(n))]`
-/

namespace A023810.P12238136946776730887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106618 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217558 (A217558 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023810.P12238136946776730887

namespace A023810

/-- `eq[A106618(n), A217558(A217558(n))]` -/
def P12238136946776730887.Spec : Prop :=
  ∀ n, (P12238136946776730887.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P9006792102353293024

`eq[A325852(A106618(n)), A325852(n)]`
-/

namespace A023810.P9006792102353293024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325852 (A106618 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325852 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023810.P9006792102353293024

namespace A023810

/-- `eq[A325852(A106618(n)), A325852(n)]` -/
def P9006792102353293024.Spec : Prop :=
  ∀ n, (P9006792102353293024.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P3353603510851768647

`comp[17*A070939(n)]`
-/

namespace A023810.P3353603510851768647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A070939 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P3353603510851768647

namespace A023810

/-- `comp[17*A070939(n)]` -/
def P3353603510851768647.Spec : Prop :=
  ∀ n, (P3353603510851768647.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P18433872486864466645

`comp[17*A211100(n)]`
-/

namespace A023810.P18433872486864466645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A211100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P18433872486864466645

namespace A023810

/-- `comp[17*A211100(n)]` -/
def P18433872486864466645.Spec : Prop :=
  ∀ n, (P18433872486864466645.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P3506864884735794673

`comp[17*A001511(n+1)]`
-/

namespace A023810.P3506864884735794673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A001511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P3506864884735794673

namespace A023810

/-- `comp[17*A001511(n+1)]` -/
def P3506864884735794673.Spec : Prop :=
  ∀ n, (P3506864884735794673.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P7517698840321617275

`comp[17*A084320(n+1)]`
-/

namespace A023810.P7517698840321617275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A084320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P7517698840321617275

namespace A023810

/-- `comp[17*A084320(n+1)]` -/
def P7517698840321617275.Spec : Prop :=
  ∀ n, (P7517698840321617275.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P15937782007623972421

`comp[17*A100833(n+1)]`
-/

namespace A023810.P15937782007623972421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A100833 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P15937782007623972421

namespace A023810

/-- `comp[17*A100833(n+1)]` -/
def P15937782007623972421.Spec : Prop :=
  ∀ n, (P15937782007623972421.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P4146728227784327298

`comp[17*A279345(n+2)]`
-/

namespace A023810.P4146728227784327298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * A279345 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P4146728227784327298

namespace A023810

/-- `comp[17*A279345(n+2)]` -/
def P4146728227784327298.Spec : Prop :=
  ∀ n, (P4146728227784327298.a n : ℤ) = A023810 (n + 1)

end A023810

/-! ## A023810.P7066463444812420014

`comp[17*Δ[lt[A213727(n), 1]]]`
-/

namespace A023810.P7066463444812420014
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213727 n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A023810.P7066463444812420014

namespace A023810

/-- `comp[17*Δ[lt[A213727(n), 1]]]` -/
def P7066463444812420014.Spec : Prop :=
  ∀ n, (P7066463444812420014.a n : ℤ) = A023810 (n + 1)

end A023810

/-!
# A023811: Largest metadrome (number with digits in strict ascending order) in base n.

The programs for A023811, there is no canonical definition to state claims against.
-/

/-! ## A023811.P9283687110110402028

`A058128(n+1)-1`
-/

namespace A023811.P9283687110110402028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058128 (n + 1) - 1

end

end A023811.P9283687110110402028

/-! ## A023811.P11471195688919176822

`∑{#}[n-1, (n-#)*(n+1)^#]`
-/

namespace A023811.P11471195688919176822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ)) * ((n + 1) ^ k : ℤ)

end

end A023811.P11471195688919176822

/-! ## A023811.P10530251579630974988

`(n+1)*A060073(A028310(n)+1)-1`
-/

namespace A023811.P10530251579630974988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A060073 (A028310 n + 1).toNat - 1

end

end A023811.P10530251579630974988

/-! ## A023811.P11204372110351709328

`sqrt(A168077(n))*A221741(A028310(n))`
-/

namespace A023811.P11204372110351709328
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A168077 n : ℝ) * (A221741 (A028310 n).toNat : ℝ)

end

end A023811.P11204372110351709328

/-! ## A023811.P4810284529814656990

`A062808(n+1)/(n+1)`
-/

namespace A023811.P4810284529814656990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062808 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A023811.P4810284529814656990

/-!
# A023813: a(n) = n^(n*(n+1)/2).

The programs for A023813, the canonical program `A023813.P10934357083677290797` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023813 has offset 0).

The definition of A023813 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023813.P10934357083677290797

`n^((n²+n)/2)`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A023813

/-- `n^((n²+n)/2)` -/
def P10934357083677290797.Spec : Prop :=
  ∀ n, P10934357083677290797.a n = (A023813 n : ℝ)

end A023813

/-! ## A023813.P15664851769237755085

`n^(n*(n+1)/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A023813.P15664851769237755085
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) ^ ((n * (n + 1) : ℚ) / 2 : ℝ)

end

end A023813.P15664851769237755085

namespace A023813

/-- `n^(n*(n+1)/2)` -/
def P15664851769237755085.Spec : Prop :=
  ∀ n, P15664851769237755085.a n = (A023813 n : ℝ)

end A023813

/-! ## A023813.P2111666670721452450

`n^∑[and(n, n)]`
-/

namespace A023813.P2111666670721452450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A023813.P2111666670721452450

namespace A023813

/-- `n^∑[and(n, n)]` -/
def P2111666670721452450.Spec : Prop :=
  ∀ n, (P2111666670721452450.a n : ℤ) = A023813 n

end A023813

/-! ## A023813.P12373551622071083514

`n^C(n+1, 2)`
-/

namespace A023813.P12373551622071083514
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.choose (n + 1) 2

end

end A023813.P12373551622071083514

namespace A023813

/-- `n^C(n+1, 2)` -/
def P12373551622071083514.Spec : Prop :=
  ∀ n, (P12373551622071083514.a n : ℤ) = A023813 n

end A023813

/-! ## A023813.P16464160667992241576

`∏{d}[2^n, n^log2(#)]`
-/

namespace A023813.P16464160667992241576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), (n : ℝ) ^ (Real.logb 2 (d : ℝ))

end

end A023813.P16464160667992241576

namespace A023813

/-- `∏{d}[2^n, n^log2(#)]` -/
def P16464160667992241576.Spec : Prop :=
  ∀ n, P16464160667992241576.a n = (A023813 n : ℝ)

end A023813

/-!
# A023814: Number of associative binary operations on an n-set; number of labeled semigroups.

The programs for A023814, there is no canonical definition to state claims against.
-/

/-! ## A023814.P12905000550012298406

`A023815(n)+A079242(n)+A079240(n)`
-/

namespace A023814.P12905000550012298406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023815 n + (A079242 n + A079240 n)

end

end A023814.P12905000550012298406

/-! ## A023814.P5177751358746970309

`A002489(n)-(A079195(n)+A079192(n))`
-/

namespace A023814.P5177751358746970309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002489 n - (A079195 n + A079192 n)

end

end A023814.P5177751358746970309

/-! ## A023814.P3582534501846265562

`A256411(∑[n]+floor(acot(n)))`
-/

namespace A023814.P3582534501846265562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256411 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌊SequenceMachineLib.acot (n : ℝ)⌋).toNat

end

end A023814.P3582534501846265562

/-!
# A023815: Number of binary operations on an n-set that are commutative and associative; labeled commutative semigroups.

The programs for A023815, there is no canonical definition to state claims against.
-/

/-! ## A023815.P442701978957147487

`n^∑[n]-A079195(n)`
-/

namespace A023815.P442701978957147487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - A079195 n

end

end A023815.P442701978957147487

/-! ## A023815.P13930055373423674035

`abs(A079195(n)-A023813(n))`
-/

namespace A023815.P13930055373423674035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A079195 n - A023813 n|

end

end A023815.P13930055373423674035

/-! ## A023815.P943187110883184907

`A023814(n)-(A079242(n)+A079240(n))`
-/

namespace A023815.P943187110883184907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023814 n - (A079242 n + A079240 n)

end

end A023815.P943187110883184907

/-! ## A023815.P12612014855686147120

`A391157(∑[n]+n)`
-/

namespace A023815.P12612014855686147120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391157 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A023815.P12612014855686147120

/-!
# A023816: Sum of exponents in prime-power factorization of C(2n,n).

The programs for A023816, the canonical program `A023816.P10013856517239639057` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023816 has offset 0).

The definition of A023816 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023816.P10013856517239639057

`A022559(2*n)-2*A022559(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023816

/-- `A022559(2*n)-2*A022559(n)` -/
def P10013856517239639057.Spec : Prop :=
  ∀ n, P10013856517239639057.a n = A023816 n

theorem P10013856517239639057.correct : P10013856517239639057.Spec := by
  intro n
  simp only [A023816]

end A023816

/-! ## A023816.P14016191836479643077

`A023978(n)-A023819(n)`
-/

namespace A023816.P14016191836479643077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023978 n - A023819 n

end

end A023816.P14016191836479643077

namespace A023816

/-- `A023978(n)-A023819(n)` -/
def P14016191836479643077.Spec : Prop :=
  ∀ n, P14016191836479643077.a n = A023816 n

/-- Found by the tactic `unfold_references`. -/
theorem P14016191836479643077.correct : P14016191836479643077.Spec := by
  intro n
  simp only [A023816, Nat.add_sub_cancel, A023816.P14016191836479643077.a, A023816.P10013856517239639057.a, A022559, A022559.P10554250414511796107.a, A023819, A023819.P15358664152866393371.a, A023978, A023978.P11474590108139116730.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023816

/-! ## A023816.P6808588289196153244

`A023980(n)-A023834(n)`
-/

namespace A023816.P6808588289196153244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023980 n - A023834 n

end

end A023816.P6808588289196153244

namespace A023816

/-- `A023980(n)-A023834(n)` -/
def P6808588289196153244.Spec : Prop :=
  ∀ n, P6808588289196153244.a n = A023816 n

/-- Found by the tactic `unfold_references`. -/
theorem P6808588289196153244.correct : P6808588289196153244.Spec := by
  intro n
  simp only [A023816, Nat.add_sub_cancel, A023816.P6808588289196153244.a, A023816.P10013856517239639057.a, A022559, A022559.P10554250414511796107.a, A023834, A023834.P16787518251000114194.a, A023980, A023980.P13035758360106054050.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023816

/-! ## A023816.P11018794185524567895

`A023826(n)-A023990(n)`
-/

namespace A023816.P11018794185524567895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023826 n - A023990 n

end

end A023816.P11018794185524567895

namespace A023816

/-- `A023826(n)-A023990(n)` -/
def P11018794185524567895.Spec : Prop :=
  ∀ n, P11018794185524567895.a n = A023816 n

/-- Found by the tactic `unfold_references`. -/
theorem P11018794185524567895.correct : P11018794185524567895.Spec := by
  intro n
  simp only [A023816, Nat.add_sub_cancel, A023816.P11018794185524567895.a, A023816.P10013856517239639057.a, A022559, A022559.P10554250414511796107.a, A023826, A023826.P15834259250542609692.a, A023990, A023990.P3946053488396366451.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023978, A023978.P11474590108139116730.a, A023980, A023980.P13035758360106054050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023816

/-! ## A023816.P12930019691308679645

`A023834(n)-A023986(n)`
-/

namespace A023816.P12930019691308679645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023834 n - A023986 n

end

end A023816.P12930019691308679645

namespace A023816

/-- `A023834(n)-A023986(n)` -/
def P12930019691308679645.Spec : Prop :=
  ∀ n, P12930019691308679645.a n = A023816 n

/-- Found by the tactic `unfold_references`. -/
theorem P12930019691308679645.correct : P12930019691308679645.Spec := by
  intro n
  simp only [A023816, Nat.add_sub_cancel, A023816.P12930019691308679645.a, A023816.P10013856517239639057.a, A022559, A022559.P10554250414511796107.a, A023834, A023834.P16787518251000114194.a, A023986, A023986.P6172043282524275894.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023816

/-! ## A023816.P7292722414902511118

`A023982(n)-A023847(n)`
-/

namespace A023816.P7292722414902511118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023982 n - A023847 n

end

end A023816.P7292722414902511118

namespace A023816

/-- `A023982(n)-A023847(n)` -/
def P7292722414902511118.Spec : Prop :=
  ∀ n, P7292722414902511118.a n = A023816 n

/-- Found by the tactic `unfold_references`. -/
theorem P7292722414902511118.correct : P7292722414902511118.Spec := by
  intro n
  simp only [A023816, Nat.add_sub_cancel, A023816.P7292722414902511118.a, A023816.P10013856517239639057.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023982, A023982.P10936420451098235543.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023816

/-! ## A023816.P10094222102130572569

`A023979(n)-A023980(n)`
-/

namespace A023816.P10094222102130572569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023979 n - A023980 n

end

end A023816.P10094222102130572569

namespace A023816

/-- `A023979(n)-A023980(n)` -/
def P10094222102130572569.Spec : Prop :=
  ∀ n, P10094222102130572569.a n = A023816 n

/-- Found by the tactic `unfold_references`. -/
theorem P10094222102130572569.correct : P10094222102130572569.Spec := by
  intro n
  simp only [A023816, Nat.add_sub_cancel, A023816.P10094222102130572569.a, A023816.P10013856517239639057.a, A022559, A022559.P10554250414511796107.a, A023979, A023979.P10012353997069429693.a, A023980, A023980.P13035758360106054050.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023816

/-! ## A023816.P10337738033001387949

`A023993(n+1)-A023824(n+1)`
-/

namespace A023816.P10337738033001387949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023993 (n + 1) - A023824 (n + 1)

end

end A023816.P10337738033001387949

namespace A023816

/-- `A023993(n+1)-A023824(n+1)` -/
def P10337738033001387949.Spec : Prop :=
  ∀ n, P10337738033001387949.a n = A023816 n

end A023816

/-! ## A023816.P12977051131794534517

`A023982(n)-(A023987(n)+A023819(n))`
-/

namespace A023816.P12977051131794534517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023982 n - (A023987 n + A023819 n)

end

end A023816.P12977051131794534517

namespace A023816

/-- `A023982(n)-(A023987(n)+A023819(n))` -/
def P12977051131794534517.Spec : Prop :=
  ∀ n, P12977051131794534517.a n = A023816 n

/-- Found by the tactic `unfold_references`. -/
theorem P12977051131794534517.correct : P12977051131794534517.Spec := by
  intro n
  simp only [A023816, Nat.add_sub_cancel, A023816.P12977051131794534517.a, A023816.P10013856517239639057.a, A022559, A022559.P10554250414511796107.a, A023819, A023819.P15358664152866393371.a, A023982, A023982.P10936420451098235543.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023847, A023847.P14275358432901394298.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023816

/-! ## A023816.P93186868563984698

`A023979(n)-(A023990(n)+A023978(n))`
-/

namespace A023816.P93186868563984698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023979 n - (A023990 n + A023978 n)

end

end A023816.P93186868563984698

namespace A023816

/-- `A023979(n)-(A023990(n)+A023978(n))` -/
def P93186868563984698.Spec : Prop :=
  ∀ n, P93186868563984698.a n = A023816 n

/-- Found by the tactic `unfold_references`. -/
theorem P93186868563984698.correct : P93186868563984698.Spec := by
  intro n
  simp only [A023816, Nat.add_sub_cancel, A023816.P93186868563984698.a, A023816.P10013856517239639057.a, A022559, A022559.P10554250414511796107.a, A023978, A023978.P11474590108139116730.a, A023979, A023979.P10012353997069429693.a, A023990, A023990.P3946053488396366451.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023980, A023980.P13035758360106054050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023816

/-! ## A023816.P16166957997301016890

`A182921(2*n)`
-/

namespace A023816.P16166957997301016890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182921 (2 * n)

end

end A023816.P16166957997301016890

namespace A023816

/-- `A182921(2*n)` -/
def P16166957997301016890.Spec : Prop :=
  ∀ n, P16166957997301016890.a n = A023816 n

end A023816

/-! ## A023816.P10772649503734402297

`A081399(n)+∑{e}[xor(2*n, -2), #]-1`
-/

namespace A023816.P10772649503734402297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 n + (((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ) - 1)

end

end A023816.P10772649503734402297

namespace A023816

/-- `A081399(n)+∑{e}[xor(2*n, -2), #]-1` -/
def P10772649503734402297.Spec : Prop :=
  ∀ n, P10772649503734402297.a n = A023816 n

end A023816

/-! ## A023816.P14435252465940815678

`A081399(n)+A001222(n+1)`
-/

namespace A023816.P14435252465940815678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 n + A001222 (n + 1)

end

end A023816.P14435252465940815678

namespace A023816

/-- `A081399(n)+A001222(n+1)` -/
def P14435252465940815678.Spec : Prop :=
  ∀ n, P14435252465940815678.a n = A023816 n

end A023816

/-! ## A023816.P7144025492527348535

`A001222(n+1)+A137687(n)+A137686(n)`
-/

namespace A023816.P7144025492527348535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + (A137687 n + A137686 n)

end

end A023816.P7144025492527348535

namespace A023816

/-- `A001222(n+1)+A137687(n)+A137686(n)` -/
def P7144025492527348535.Spec : Prop :=
  ∀ n, P7144025492527348535.a n = A023816 n

end A023816

/-! ## A023816.P10260171418861539554

`A022559(n+1)+A081399(n)-A022559(n)`
-/

namespace A023816.P10260171418861539554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (n + 1) + (A081399 n - A022559 n)

end

end A023816.P10260171418861539554

namespace A023816

/-- `A022559(n+1)+A081399(n)-A022559(n)` -/
def P10260171418861539554.Spec : Prop :=
  ∀ n, P10260171418861539554.a n = A023816 n

end A023816

/-! ## A023816.P8858822959675061576

`A001221(n+1)+A081399(n)+A046660(n+1)`
-/

namespace A023816.P8858822959675061576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + (A081399 n + A046660 (n + 1))

end

end A023816.P8858822959675061576

namespace A023816

/-- `A001221(n+1)+A081399(n)+A046660(n+1)` -/
def P8858822959675061576.Spec : Prop :=
  ∀ n, P8858822959675061576.a n = A023816 n

end A023816

/-! ## A023816.P12675379203693021377

`A048621(A004277(n))`
-/

namespace A023816.P12675379203693021377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048621 (A004277 n).toNat

end

end A023816.P12675379203693021377

namespace A023816

/-- `A048621(A004277(n))` -/
def P12675379203693021377.Spec : Prop :=
  ∀ n, P12675379203693021377.a n = A023816 n

end A023816

/-!
# A023817: Sum of exponents in prime-power factorization of C(2n,n-1).

The programs for A023817, the canonical program `A023817.P4585500228112988024` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023817 has offset 1).

The definition of A023817 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023817.P4585500228112988024

`A023816(n+1)-A076191(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023817

/-- `A023816(n+1)-A076191(n+1)` -/
def P4585500228112988024.Spec : Prop :=
  ∀ n, P4585500228112988024.a n = A023817 (n + 1)

theorem P4585500228112988024.correct : P4585500228112988024.Spec := by
  intro n
  simp only [A023817, Nat.add_sub_cancel]

end A023817

/-! ## A023817.P8399643381636287676

`A023991(n+1)-A023819(n+1)`
-/

namespace A023817.P8399643381636287676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023991 (n + 1) - A023819 (n + 1)

end

end A023817.P8399643381636287676

namespace A023817

/-- `A023991(n+1)-A023819(n+1)` -/
def P8399643381636287676.Spec : Prop :=
  ∀ n, P8399643381636287676.a n = A023817 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8399643381636287676.correct : P8399643381636287676.Spec := by
  intro n
  simp only [A023817, Nat.add_sub_cancel, A023817.P8399643381636287676.a, A023817.P4585500228112988024.a, A023816, A023816.P10013856517239639057.a, A023819, A023819.P15358664152866393371.a, A023991, A023991.P11280942998713057946.a, A076191, A076191.P10842715607879630508.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A022559, A022559.P10554250414511796107.a, A023978, A023978.P11474590108139116730.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023817

/-! ## A023817.P3698260631727464290

`A001222(n+1)+A023816(n+1)-A001222(n+2)`
-/

namespace A023817.P3698260631727464290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + (A023816 (n + 1) - A001222 (n + 2))

end

end A023817.P3698260631727464290

namespace A023817

/-- `A001222(n+1)+A023816(n+1)-A001222(n+2)` -/
def P3698260631727464290.Spec : Prop :=
  ∀ n, P3698260631727464290.a n = A023817 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3698260631727464290.correct : P3698260631727464290.Spec := by
  intro n
  simp only [A023817, Nat.add_sub_cancel, A023817.P3698260631727464290.a, A023817.P4585500228112988024.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023816, A023816.P10013856517239639057.a, A076191, A076191.P10842715607879630508.a, A022559, A022559.P10554250414511796107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023817

/-! ## A023817.P10937093926887822527

`A023816(n)+Δ[A081399(n)]`
-/

namespace A023817.P10937093926887822527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 n + (f1 (n + 1) - f1 n)

end

end A023817.P10937093926887822527

namespace A023817

/-- `A023816(n)+Δ[A081399(n)]` -/
def P10937093926887822527.Spec : Prop :=
  ∀ n, P10937093926887822527.a n = A023817 (n + 1)

end A023817

/-! ## A023817.P2868820142588139410

`A081399(n+1)+A001222(n+1)`
-/

namespace A023817.P2868820142588139410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 (n + 1) + A001222 (n + 1)

end

end A023817.P2868820142588139410

namespace A023817

/-- `A081399(n+1)+A001222(n+1)` -/
def P2868820142588139410.Spec : Prop :=
  ∀ n, P2868820142588139410.a n = A023817 (n + 1)

end A023817

/-! ## A023817.P3254518524875831051

`Δ[A081399(n)]+A023982(n)-A023847(n)`
-/

namespace A023817.P3254518524875831051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A023982 n - A023847 n)

end

end A023817.P3254518524875831051

namespace A023817

/-- `Δ[A081399(n)]+A023982(n)-A023847(n)` -/
def P3254518524875831051.Spec : Prop :=
  ∀ n, P3254518524875831051.a n = A023817 (n + 1)

end A023817

/-! ## A023817.P15251103700345738075

`A081399(n+1)+A023816(n)-A081399(n)`
-/

namespace A023817.P15251103700345738075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 (n + 1) + (A023816 n - A081399 n)

end

end A023817.P15251103700345738075

namespace A023817

/-- `A081399(n+1)+A023816(n)-A081399(n)` -/
def P15251103700345738075.Spec : Prop :=
  ∀ n, P15251103700345738075.a n = A023817 (n + 1)

end A023817

/-! ## A023817.P4246764626662593558

`A022559(n+1)+A081399(n+1)-A022559(n)`
-/

namespace A023817.P4246764626662593558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (n + 1) + (A081399 (n + 1) - A022559 n)

end

end A023817.P4246764626662593558

namespace A023817

/-- `A022559(n+1)+A081399(n+1)-A022559(n)` -/
def P4246764626662593558.Spec : Prop :=
  ∀ n, P4246764626662593558.a n = A023817 (n + 1)

end A023817

/-! ## A023817.P17687842704661579898

`A001221(n+1)+A081399(n+1)+A046660(n+1)`
-/

namespace A023817.P17687842704661579898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + (A081399 (n + 1) + A046660 (n + 1))

end

end A023817.P17687842704661579898

namespace A023817

/-- `A001221(n+1)+A081399(n+1)+A046660(n+1)` -/
def P17687842704661579898.Spec : Prop :=
  ∀ n, P17687842704661579898.a n = A023817 (n + 1)

end A023817

/-! ## A023817.P6779614449943011588

`A001222(n+1)+A137687(n+1)+A137686(n+1)`
-/

namespace A023817.P6779614449943011588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + (A137687 (n + 1) + A137686 (n + 1))

end

end A023817.P6779614449943011588

namespace A023817

/-- `A001222(n+1)+A137687(n+1)+A137686(n+1)` -/
def P6779614449943011588.Spec : Prop :=
  ∀ n, P6779614449943011588.a n = A023817 (n + 1)

end A023817

/-! ## A023817.P5207921175486372303

`A048621(2*n+1)+A001222(n+1)+1-A001222(n+2)`
-/

namespace A023817.P5207921175486372303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048621 (2 * n + 1) + (A001222 (n + 1) + 1 - A001222 (n + 2))

end

end A023817.P5207921175486372303

namespace A023817

/-- `A048621(2*n+1)+A001222(n+1)+1-A001222(n+2)` -/
def P5207921175486372303.Spec : Prop :=
  ∀ n, P5207921175486372303.a n = A023817 (n + 1)

end A023817

/-!
# A023818: Sum of exponents in prime-power factorization of C(2n,n-2).

The programs for A023818, the canonical program `A023818.P1614633070137310882` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023818 has offset 2).

The definition of A023818 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023818.P1614633070137310882

`A022559(2*(n+2))-(A022559(n+4)+A022559(n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023818

/-- `A022559(2*(n+2))-(A022559(n+4)+A022559(n))` -/
def P1614633070137310882.Spec : Prop :=
  ∀ n, P1614633070137310882.a n = A023818 (n + 2)

theorem P1614633070137310882.correct : P1614633070137310882.Spec := by
  intro n
  simp only [A023818, Nat.add_sub_cancel]

end A023818

/-! ## A023818.P606782716009015255

`A132896(A090288(1+n))`
-/

namespace A023818.P606782716009015255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A090288 (1 + n)).toNat

end

end A023818.P606782716009015255

namespace A023818

/-- `A132896(A090288(1+n))` -/
def P606782716009015255.Spec : Prop :=
  ∀ n, P606782716009015255.a n = A023818 (n + 2)

end A023818

/-!
# A023819: Sum of exponents in prime-power factorization of C(3n,n).

The programs for A023819, the canonical program `A023819.P15358664152866393371` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023819 has offset 0).

The definition of A023819 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023819.P15358664152866393371

`A022559(3*n)-A022559(2*n)-A022559(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023819

/-- `A022559(3*n)-A022559(2*n)-A022559(n)` -/
def P15358664152866393371.Spec : Prop :=
  ∀ n, P15358664152866393371.a n = A023819 n

theorem P15358664152866393371.correct : P15358664152866393371.Spec := by
  intro n
  simp only [A023819]

end A023819

/-! ## A023819.P3033691451021535061

`A023978(n)-A023816(n)`
-/

namespace A023819.P3033691451021535061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023978 n - A023816 n

end

end A023819.P3033691451021535061

namespace A023819

/-- `A023978(n)-A023816(n)` -/
def P3033691451021535061.Spec : Prop :=
  ∀ n, P3033691451021535061.a n = A023819 n

/-- Found by the tactic `unfold_references`. -/
theorem P3033691451021535061.correct : P3033691451021535061.Spec := by
  intro n
  simp only [A023819, Nat.add_sub_cancel, A023819.P3033691451021535061.a, A023819.P15358664152866393371.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023978, A023978.P11474590108139116730.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023819

/-! ## A023819.P3632026917447239499

`A023980(n)-A023826(n)`
-/

namespace A023819.P3632026917447239499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023980 n - A023826 n

end

end A023819.P3632026917447239499

namespace A023819

/-- `A023980(n)-A023826(n)` -/
def P3632026917447239499.Spec : Prop :=
  ∀ n, P3632026917447239499.a n = A023819 n

/-- Found by the tactic `unfold_references`. -/
theorem P3632026917447239499.correct : P3632026917447239499.Spec := by
  intro n
  simp only [A023819, Nat.add_sub_cancel, A023819.P3632026917447239499.a, A023819.P15358664152866393371.a, A022559, A022559.P10554250414511796107.a, A023826, A023826.P15834259250542609692.a, A023980, A023980.P13035758360106054050.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023819

/-! ## A023819.P5503273616222571124

`A023834(n)-A023990(n)`
-/

namespace A023819.P5503273616222571124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023834 n - A023990 n

end

end A023819.P5503273616222571124

namespace A023819

/-- `A023834(n)-A023990(n)` -/
def P5503273616222571124.Spec : Prop :=
  ∀ n, P5503273616222571124.a n = A023819 n

/-- Found by the tactic `unfold_references`. -/
theorem P5503273616222571124.correct : P5503273616222571124.Spec := by
  intro n
  simp only [A023819, Nat.add_sub_cancel, A023819.P5503273616222571124.a, A023819.P15358664152866393371.a, A022559, A022559.P10554250414511796107.a, A023834, A023834.P16787518251000114194.a, A023990, A023990.P3946053488396366451.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023978, A023978.P11474590108139116730.a, A023980, A023980.P13035758360106054050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023819

/-! ## A023819.P12234359777641495761

`A023983(n)-A023847(n)`
-/

namespace A023819.P12234359777641495761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023983 n - A023847 n

end

end A023819.P12234359777641495761

namespace A023819

/-- `A023983(n)-A023847(n)` -/
def P12234359777641495761.Spec : Prop :=
  ∀ n, P12234359777641495761.a n = A023819 n

/-- Found by the tactic `unfold_references`. -/
theorem P12234359777641495761.correct : P12234359777641495761.Spec := by
  intro n
  simp only [A023819, Nat.add_sub_cancel, A023819.P12234359777641495761.a, A023819.P15358664152866393371.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023983, A023983.P6771169843760342550.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023819

/-! ## A023819.P1257544806159650578

`A023847(n)-A023987(n)`
-/

namespace A023819.P1257544806159650578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023847 n - A023987 n

end

end A023819.P1257544806159650578

namespace A023819

/-- `A023847(n)-A023987(n)` -/
def P1257544806159650578.Spec : Prop :=
  ∀ n, P1257544806159650578.a n = A023819 n

/-- Found by the tactic `unfold_references`. -/
theorem P1257544806159650578.correct : P1257544806159650578.Spec := by
  intro n
  simp only [A023819, Nat.add_sub_cancel, A023819.P1257544806159650578.a, A023819.P15358664152866393371.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023819

/-! ## A023819.P289399344094744189

`A023847(n)+A023852(n)-A023854(n)`
-/

namespace A023819.P289399344094744189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023847 n + (A023852 n - A023854 n)

end

end A023819.P289399344094744189

namespace A023819

/-- `A023847(n)+A023852(n)-A023854(n)` -/
def P289399344094744189.Spec : Prop :=
  ∀ n, P289399344094744189.a n = A023819 n

/-- Found by the tactic `unfold_references`. -/
theorem P289399344094744189.correct : P289399344094744189.Spec := by
  intro n
  simp only [A023819, Nat.add_sub_cancel, A023819.P289399344094744189.a, A023819.P15358664152866393371.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023852, A023852.P8552689552939452037.a, A023854, A023854.P5029670943387420428.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023819

/-! ## A023819.P10778824672518459103

`A023982(n)-(A023987(n)+A023816(n))`
-/

namespace A023819.P10778824672518459103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023982 n - (A023987 n + A023816 n)

end

end A023819.P10778824672518459103

namespace A023819

/-- `A023982(n)-(A023987(n)+A023816(n))` -/
def P10778824672518459103.Spec : Prop :=
  ∀ n, P10778824672518459103.a n = A023819 n

/-- Found by the tactic `unfold_references`. -/
theorem P10778824672518459103.correct : P10778824672518459103.Spec := by
  intro n
  simp only [A023819, Nat.add_sub_cancel, A023819.P10778824672518459103.a, A023819.P15358664152866393371.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023982, A023982.P10936420451098235543.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023847, A023847.P14275358432901394298.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023819

/-!
# A023820: Sum of exponents in prime-power factorization of C(3n,n-1).

The programs for A023820, the canonical program `A023820.P10715927609906608587` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023820 has offset 1).

The definition of A023820 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023820.P10715927609906608587

`A023819(n+1)-A001222(2*(n+1)+1)+A001222(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023820

/-- `A023819(n+1)-A001222(2*(n+1)+1)+A001222(n+1)` -/
def P10715927609906608587.Spec : Prop :=
  ∀ n, P10715927609906608587.a n = A023820 (n + 1)

theorem P10715927609906608587.correct : P10715927609906608587.Spec := by
  intro n
  simp only [A023820, Nat.add_sub_cancel]

end A023820

/-! ## A023820.P1627555244496407409

`A023835(n+1)-(A023990(n+1)+1)`
-/

namespace A023820.P1627555244496407409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023835 (n + 1) - (A023990 (n + 1) + 1)

end

end A023820.P1627555244496407409

namespace A023820

/-- `A023835(n+1)-(A023990(n+1)+1)` -/
def P1627555244496407409.Spec : Prop :=
  ∀ n, P1627555244496407409.a n = A023820 (n + 1)

end A023820

/-! ## A023820.P7533929285075769140

`A023850(n+1)-(A023987(n+1)+1)`
-/

namespace A023820.P7533929285075769140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023850 (n + 1) - (A023987 (n + 1) + 1)

end

end A023820.P7533929285075769140

namespace A023820

/-- `A023850(n+1)-(A023987(n+1)+1)` -/
def P7533929285075769140.Spec : Prop :=
  ∀ n, P7533929285075769140.a n = A023820 (n + 1)

end A023820

/-! ## A023820.P13810088798930176181

`A023817(n+1)+A023835(n+1)-A023831(n+1)`
-/

namespace A023820.P13810088798930176181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023817 (n + 1) + (A023835 (n + 1) - A023831 (n + 1))

end

end A023820.P13810088798930176181

namespace A023820

/-- `A023817(n+1)+A023835(n+1)-A023831(n+1)` -/
def P13810088798930176181.Spec : Prop :=
  ∀ n, P13810088798930176181.a n = A023820 (n + 1)

end A023820

/-! ## A023820.P13883522098531229573

`A022559(3*(n+1))-(A022559(2*n+3)+A022559(n))`
-/

namespace A023820.P13883522098531229573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (3 * (n + 1)) - (A022559 (2 * n + 3) + A022559 n)

end

end A023820.P13883522098531229573

namespace A023820

/-- `A022559(3*(n+1))-(A022559(2*n+3)+A022559(n))` -/
def P13883522098531229573.Spec : Prop :=
  ∀ n, P13883522098531229573.a n = A023820 (n + 1)

end A023820

/-! ## A023820.P6525874440806498086

`A023823(n+1)-Δ[A023816(n+1)]`
-/

namespace A023820.P6525874440806498086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023823 (n + 1) - (f1 (n + 1) - f1 n)

end

end A023820.P6525874440806498086

namespace A023820

/-- `A023823(n+1)-Δ[A023816(n+1)]` -/
def P6525874440806498086.Spec : Prop :=
  ∀ n, P6525874440806498086.a n = A023820 (n + 1)

end A023820

/-! ## A023820.P10562276573594700431

`Δ[∑[A023823(n+1)]-A023991(n+1)]`
-/

namespace A023820.P10562276573594700431
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023823 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A023991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023820.P10562276573594700431

namespace A023820

/-- `Δ[∑[A023823(n+1)]-A023991(n+1)]` -/
def P10562276573594700431.Spec : Prop :=
  ∀ n, P10562276573594700431.a n = A023820 (n + 1)

end A023820

/-! ## A023820.P10859303239245920950

`A023823(n+1)-Δ[A048621(A317108(n+1))]`
-/

namespace A023820.P10859303239245920950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048621 (A317108 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023823 (n + 1) - (f1 (n + 1) - f1 n)

end

end A023820.P10859303239245920950

namespace A023820

/-- `A023823(n+1)-Δ[A048621(A317108(n+1))]` -/
def P10859303239245920950.Spec : Prop :=
  ∀ n, P10859303239245920950.a n = A023820 (n + 1)

end A023820

/-! ## A023820.P1008431606174980066

`A023823(n+1)-Δ[A048621(A317440(n+1))]`
-/

namespace A023820.P1008431606174980066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048621 (A317440 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023823 (n + 1) - (f1 (n + 1) - f1 n)

end

end A023820.P1008431606174980066

namespace A023820

/-- `A023823(n+1)-Δ[A048621(A317440(n+1))]` -/
def P1008431606174980066.Spec : Prop :=
  ∀ n, P1008431606174980066.a n = A023820 (n + 1)

end A023820

/-!
# A023821: Sum of exponents in prime-power factorization of C(3n,n-2).

The programs for A023821, the canonical program `A023821.P17015590277751869267` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023821 has offset 2).

The definition of A023821 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023821.P17015590277751869267

`A023820(n+2)-A001222(2*(n+2)+2)+A001222(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023821

/-- `A023820(n+2)-A001222(2*(n+2)+2)+A001222(n+1)` -/
def P17015590277751869267.Spec : Prop :=
  ∀ n, P17015590277751869267.a n = A023821 (n + 2)

theorem P17015590277751869267.correct : P17015590277751869267.Spec := by
  intro n
  simp only [A023821, Nat.add_sub_cancel]

end A023821

/-! ## A023821.P4974410803381250805

`A132896(A235332(n+1)+4)`
-/

namespace A023821.P4974410803381250805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A235332 (n + 1) + 4).toNat

end

end A023821.P4974410803381250805

namespace A023821

/-- `A132896(A235332(n+1)+4)` -/
def P4974410803381250805.Spec : Prop :=
  ∀ n, P4974410803381250805.a n = A023821 (n + 2)

end A023821

/-!
# A023822: Sum of exponents in prime-power factorization of C(3n,n-3).

The programs for A023822, the canonical program `A023822.P15982397064296015085` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023822 has offset 3).

The definition of A023822 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023822.P15982397064296015085

`A023821(n+3)-A001222(2*(n+3)+3)+A001222(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A023822

/-- `A023821(n+3)-A001222(2*(n+3)+3)+A001222(n+1)` -/
def P15982397064296015085.Spec : Prop :=
  ∀ n, P15982397064296015085.a n = A023822 (n + 3)

theorem P15982397064296015085.correct : P15982397064296015085.Spec := by
  intro n
  simp only [A023822, Nat.add_sub_cancel]

end A023822

/-! ## A023822.P8207199957456549797

`A132896(A026060(n+5)-A000292(n))`
-/

namespace A023822.P8207199957456549797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A026060 (n + 5) - A000292 n).toNat

end

end A023822.P8207199957456549797

namespace A023822

/-- `A132896(A026060(n+5)-A000292(n))` -/
def P8207199957456549797.Spec : Prop :=
  ∀ n, P8207199957456549797.a n = A023822 (n + 3)

end A023822

/-!
# A023823: Sum of exponents in prime-power factorization of C(3n,n+1).

The programs for A023823, the canonical program `A023823.P9003728533759637221` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023823 has offset 1).

The definition of A023823 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023823.P9003728533759637221

`A023819(n+1)+A001222(2*(n+1))-A001222(n+2)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023823

/-- `A023819(n+1)+A001222(2*(n+1))-A001222(n+2)` -/
def P9003728533759637221.Spec : Prop :=
  ∀ n, P9003728533759637221.a n = A023823 (n + 1)

theorem P9003728533759637221.correct : P9003728533759637221.Spec := by
  intro n
  simp only [A023823, Nat.add_sub_cancel]

end A023823

/-! ## A023823.P5839095061552815124

`A023991(n+1)+1-A023816(n+1)`
-/

namespace A023823.P5839095061552815124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023991 (n + 1) + (1 - A023816 (n + 1))

end

end A023823.P5839095061552815124

namespace A023823

/-- `A023991(n+1)+1-A023816(n+1)` -/
def P5839095061552815124.Spec : Prop :=
  ∀ n, P5839095061552815124.a n = A023823 (n + 1)

end A023823

/-! ## A023823.P15017209224948967789

`A023819(n+1)+1-A076191(n+1)`
-/

namespace A023823.P15017209224948967789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023819 (n + 1) + (1 - A076191 (n + 1))

end

end A023823.P15017209224948967789

namespace A023823

/-- `A023819(n+1)+1-A076191(n+1)` -/
def P15017209224948967789.Spec : Prop :=
  ∀ n, P15017209224948967789.a n = A023823 (n + 1)

end A023823

/-! ## A023823.P7326370727002085120

`A023819(n+1)+1-Δ[A001222(n+1)]`
-/

namespace A023823.P7326370727002085120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023819 (n + 1) + (1 - (f1 (n + 1) - f1 n))

end

end A023823.P7326370727002085120

namespace A023823

/-- `A023819(n+1)+1-Δ[A001222(n+1)]` -/
def P7326370727002085120.Spec : Prop :=
  ∀ n, P7326370727002085120.a n = A023823 (n + 1)

end A023823

/-! ## A023823.P7290091658429801734

`A023819(n+1)+A023831(n+1)-A023826(n+1)`
-/

namespace A023823.P7290091658429801734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023819 (n + 1) + (A023831 (n + 1) - A023826 (n + 1))

end

end A023823.P7290091658429801734

namespace A023823

/-- `A023819(n+1)+A023831(n+1)-A023826(n+1)` -/
def P7290091658429801734.Spec : Prop :=
  ∀ n, P7290091658429801734.a n = A023823 (n + 1)

end A023823

/-! ## A023823.P4218968106914280626

`A023831(n+1)+A023853(n+1)-A023854(n+1)`
-/

namespace A023823.P4218968106914280626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023831 (n + 1) + (A023853 (n + 1) - A023854 (n + 1))

end

end A023823.P4218968106914280626

namespace A023823

/-- `A023831(n+1)+A023853(n+1)-A023854(n+1)` -/
def P4218968106914280626.Spec : Prop :=
  ∀ n, P4218968106914280626.a n = A023823 (n + 1)

end A023823

/-! ## A023823.P11633918559797303301

`A023820(n+1)+Δ[A023816(n+1)]`
-/

namespace A023823.P11633918559797303301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023820 (n + 1) + (f1 (n + 1) - f1 n)

end

end A023823.P11633918559797303301

namespace A023823

/-- `A023820(n+1)+Δ[A023816(n+1)]` -/
def P11633918559797303301.Spec : Prop :=
  ∀ n, P11633918559797303301.a n = A023823 (n + 1)

end A023823

/-!
# A023824: Sum of exponents in prime-power factorization of C(3n,n+2).

The programs for A023824, the canonical program `A023824.P17719510781724392525` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023824 has offset 1).

The definition of A023824 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023824.P17719510781724392525

`A023823(n+1)+A001222(2*(n+1)-1)-A001222(n+3)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023824

/-- `A023823(n+1)+A001222(2*(n+1)-1)-A001222(n+3)` -/
def P17719510781724392525.Spec : Prop :=
  ∀ n, P17719510781724392525.a n = A023824 (n + 1)

theorem P17719510781724392525.correct : P17719510781724392525.Spec := by
  intro n
  simp only [A023824, Nat.add_sub_cancel]

end A023824

/-! ## A023824.P6157384013351912110

`A023993(n+1)-A023816(n)`
-/

namespace A023824.P6157384013351912110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023993 (n + 1) - A023816 n

end

end A023824.P6157384013351912110

namespace A023824

/-- `A023993(n+1)-A023816(n)` -/
def P6157384013351912110.Spec : Prop :=
  ∀ n, P6157384013351912110.a n = A023824 (n + 1)

end A023824

/-! ## A023824.P1768637984442428139

`A023991(n+1)-(A076191(n+2)+A076191(n+1))-A023816(n)`
-/

namespace A023824.P1768637984442428139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023991 (n + 1) - (A076191 (n + 2) + A076191 (n + 1)) - A023816 n

end

end A023824.P1768637984442428139

namespace A023824

/-- `A023991(n+1)-(A076191(n+2)+A076191(n+1))-A023816(n)` -/
def P1768637984442428139.Spec : Prop :=
  ∀ n, P1768637984442428139.a n = A023824 (n + 1)

end A023824

/-! ## A023824.P15615371847177962230

`A023993(n+1)-A182921(2*n)`
-/

namespace A023824.P15615371847177962230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023993 (n + 1) - A182921 (2 * n)

end

end A023824.P15615371847177962230

namespace A023824

/-- `A023993(n+1)-A182921(2*n)` -/
def P15615371847177962230.Spec : Prop :=
  ∀ n, P15615371847177962230.a n = A023824 (n + 1)

end A023824

/-! ## A023824.P13057245518904200938

`A132896(A235332(n))`
-/

namespace A023824.P13057245518904200938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A235332 n).toNat

end

end A023824.P13057245518904200938

namespace A023824

/-- `A132896(A235332(n))` -/
def P13057245518904200938.Spec : Prop :=
  ∀ n, P13057245518904200938.a n = A023824 (n + 1)

end A023824

/-!
# A023825: Sum of exponents in prime-power factorization of C(3n,n+3).

The programs for A023825, the canonical program `A023825.P3857081763701164285` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023825 has offset 2).

The definition of A023825 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023825.P3857081763701164285

`A023824(n+2)+A001222(2*(n+2)-2)-A001222(n+5)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A023825

/-- `A023824(n+2)+A001222(2*(n+2)-2)-A001222(n+5)` -/
def P3857081763701164285.Spec : Prop :=
  ∀ n, P3857081763701164285.a n = A023825 (n + 2)

theorem P3857081763701164285.correct : P3857081763701164285.Spec := by
  intro n
  simp only [A023825, Nat.add_sub_cancel]

end A023825

/-! ## A023825.P1044018645409341699

`A132896(A235332(n+1)-1)`
-/

namespace A023825.P1044018645409341699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A235332 (n + 1) - 1).toNat

end

end A023825.P1044018645409341699

namespace A023825

/-- `A132896(A235332(n+1)-1)` -/
def P1044018645409341699.Spec : Prop :=
  ∀ n, P1044018645409341699.a n = A023825 (n + 2)

end A023825

/-!
# A023826: Sum of exponents in prime-power factorization of C(4n,n).

The programs for A023826, the canonical program `A023826.P15834259250542609692` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023826 has offset 0).

The definition of A023826 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023826.P15834259250542609692

`A022559(4*n)-A022559(3*n)-A022559(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023826

/-- `A022559(4*n)-A022559(3*n)-A022559(n)` -/
def P15834259250542609692.Spec : Prop :=
  ∀ n, P15834259250542609692.a n = A023826 n

theorem P15834259250542609692.correct : P15834259250542609692.Spec := by
  intro n
  simp only [A023826]

end A023826

/-! ## A023826.P9385456794431357156

`A023990(n)+A023816(n)`
-/

namespace A023826.P9385456794431357156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023990 n + A023816 n

end

end A023826.P9385456794431357156

namespace A023826

/-- `A023990(n)+A023816(n)` -/
def P9385456794431357156.Spec : Prop :=
  ∀ n, P9385456794431357156.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P9385456794431357156.correct : P9385456794431357156.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P9385456794431357156.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023990, A023990.P3946053488396366451.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023978, A023978.P11474590108139116730.a, A023980, A023980.P13035758360106054050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P14769343035056106067

`A023980(n)-A023819(n)`
-/

namespace A023826.P14769343035056106067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023980 n - A023819 n

end

end A023826.P14769343035056106067

namespace A023826

/-- `A023980(n)-A023819(n)` -/
def P14769343035056106067.Spec : Prop :=
  ∀ n, P14769343035056106067.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P14769343035056106067.correct : P14769343035056106067.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P14769343035056106067.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023819, A023819.P15358664152866393371.a, A023980, A023980.P13035758360106054050.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P9479502491309269301

`A023982(n)-A023837(n)`
-/

namespace A023826.P9479502491309269301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023982 n - A023837 n

end

end A023826.P9479502491309269301

namespace A023826

/-- `A023982(n)-A023837(n)` -/
def P9479502491309269301.Spec : Prop :=
  ∀ n, P9479502491309269301.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P9479502491309269301.correct : P9479502491309269301.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P9479502491309269301.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023837, A023837.P5350256569569073344.a, A023982, A023982.P10936420451098235543.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P12602605503557677508

`A023979(n)-A023978(n)`
-/

namespace A023826.P12602605503557677508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023979 n - A023978 n

end

end A023826.P12602605503557677508

namespace A023826

/-- `A023979(n)-A023978(n)` -/
def P12602605503557677508.Spec : Prop :=
  ∀ n, P12602605503557677508.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P12602605503557677508.correct : P12602605503557677508.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P12602605503557677508.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023978, A023978.P11474590108139116730.a, A023979, A023979.P10012353997069429693.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P6549613400014722119

`A023816(n)+A023847(n)-A023837(n)`
-/

namespace A023826.P6549613400014722119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 n + (A023847 n - A023837 n)

end

end A023826.P6549613400014722119

namespace A023826

/-- `A023816(n)+A023847(n)-A023837(n)` -/
def P6549613400014722119.Spec : Prop :=
  ∀ n, P6549613400014722119.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P6549613400014722119.correct : P6549613400014722119.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P6549613400014722119.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023837, A023837.P5350256569569073344.a, A023847, A023847.P14275358432901394298.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023982, A023982.P10936420451098235543.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P1187036300723904429

`A023847(n)+A023852(n)-A023853(n)`
-/

namespace A023826.P1187036300723904429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023847 n + (A023852 n - A023853 n)

end

end A023826.P1187036300723904429

namespace A023826

/-- `A023847(n)+A023852(n)-A023853(n)` -/
def P1187036300723904429.Spec : Prop :=
  ∀ n, P1187036300723904429.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P1187036300723904429.correct : P1187036300723904429.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P1187036300723904429.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023852, A023852.P8552689552939452037.a, A023853, A023853.P3578139371174769499.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P428747366297649856

`A023980(n)+A023987(n)-A023847(n)`
-/

namespace A023826.P428747366297649856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023980 n + (A023987 n - A023847 n)

end

end A023826.P428747366297649856

namespace A023826

/-- `A023980(n)+A023987(n)-A023847(n)` -/
def P428747366297649856.Spec : Prop :=
  ∀ n, P428747366297649856.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P428747366297649856.correct : P428747366297649856.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P428747366297649856.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023980, A023980.P13035758360106054050.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023819, A023819.P15358664152866393371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P10342923598132165491

`A023979(n)+A023982(n)-A023981(n)`
-/

namespace A023826.P10342923598132165491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023979 n + (A023982 n - A023981 n)

end

end A023826.P10342923598132165491

namespace A023826

/-- `A023979(n)+A023982(n)-A023981(n)` -/
def P10342923598132165491.Spec : Prop :=
  ∀ n, P10342923598132165491.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P10342923598132165491.correct : P10342923598132165491.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P10342923598132165491.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023979, A023979.P10012353997069429693.a, A023981, A023981.P8513506632808306074.a, A023982, A023982.P10936420451098235543.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P12082674696187217447

`A023979(n)+A023987(n)-A023982(n)`
-/

namespace A023826.P12082674696187217447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023979 n + (A023987 n - A023982 n)

end

end A023826.P12082674696187217447

namespace A023826

/-- `A023979(n)+A023987(n)-A023982(n)` -/
def P12082674696187217447.Spec : Prop :=
  ∀ n, P12082674696187217447.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P12082674696187217447.correct : P12082674696187217447.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P12082674696187217447.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023979, A023979.P10012353997069429693.a, A023982, A023982.P10936420451098235543.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023819, A023819.P15358664152866393371.a, A023847, A023847.P14275358432901394298.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-! ## A023826.P17987390482969319972

`A023979(n)+A023990(n)-A023980(n)`
-/

namespace A023826.P17987390482969319972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023979 n + (A023990 n - A023980 n)

end

end A023826.P17987390482969319972

namespace A023826

/-- `A023979(n)+A023990(n)-A023980(n)` -/
def P17987390482969319972.Spec : Prop :=
  ∀ n, P17987390482969319972.a n = A023826 n

/-- Found by the tactic `unfold_references`. -/
theorem P17987390482969319972.correct : P17987390482969319972.Spec := by
  intro n
  simp only [A023826, Nat.add_sub_cancel, A023826.P17987390482969319972.a, A023826.P15834259250542609692.a, A022559, A022559.P10554250414511796107.a, A023979, A023979.P10012353997069429693.a, A023980, A023980.P13035758360106054050.a, A023990, A023990.P3946053488396366451.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023978, A023978.P11474590108139116730.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023826

/-!
# A023827: Sum of exponents in prime-power factorization of C(4n,n-1).

The programs for A023827, the canonical program `A023827.P2733761786903889434` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023827 has offset 1).

The definition of A023827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023827.P2733761786903889434

`A023826(n+1)-A001222(3*(n+1)+1)+A001222(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023827

/-- `A023826(n+1)-A001222(3*(n+1)+1)+A001222(n+1)` -/
def P2733761786903889434.Spec : Prop :=
  ∀ n, P2733761786903889434.a n = A023827 (n + 1)

theorem P2733761786903889434.correct : P2733761786903889434.Spec := by
  intro n
  simp only [A023827, Nat.add_sub_cancel]

end A023827

/-! ## A023827.P353968640323463421

`A022559(4*(n+1))-A022559(3*(n+1)+1)-A022559(n)`
-/

namespace A023827.P353968640323463421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (4 * (n + 1)) - A022559 (3 * (n + 1) + 1) - A022559 n

end

end A023827.P353968640323463421

namespace A023827

/-- `A022559(4*(n+1))-A022559(3*(n+1)+1)-A022559(n)` -/
def P353968640323463421.Spec : Prop :=
  ∀ n, P353968640323463421.a n = A023827 (n + 1)

end A023827

/-! ## A023827.P169616863401641224

`A022559(4*(n+1))-(A022559(3*n+4)+A022559(n))`
-/

namespace A023827.P169616863401641224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (4 * (n + 1)) - (A022559 (3 * n + 4) + A022559 n)

end

end A023827.P169616863401641224

namespace A023827

/-- `A022559(4*(n+1))-(A022559(3*n+4)+A022559(n))` -/
def P169616863401641224.Spec : Prop :=
  ∀ n, P169616863401641224.a n = A023827 (n + 1)

end A023827

/-! ## A023827.P8500814525998270256

`A132896(A139277(n+1)+1)`
-/

namespace A023827.P8500814525998270256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A139277 (n + 1) + 1).toNat

end

end A023827.P8500814525998270256

namespace A023827

/-- `A132896(A139277(n+1)+1)` -/
def P8500814525998270256.Spec : Prop :=
  ∀ n, P8500814525998270256.a n = A023827 (n + 1)

end A023827

/-!
# A023828: Sum of exponents in prime-power factorization of C(4n,n-2).

The programs for A023828, the canonical program `A023828.P17231470390843408716` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023828 has offset 2).

The definition of A023828 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023828.P17231470390843408716

`A023827(n+2)-A001222(3*(n+2)+2)+A001222(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023828

/-- `A023827(n+2)-A001222(3*(n+2)+2)+A001222(n+1)` -/
def P17231470390843408716.Spec : Prop :=
  ∀ n, P17231470390843408716.a n = A023828 (n + 2)

theorem P17231470390843408716.correct : P17231470390843408716.Spec := by
  intro n
  simp only [A023828, Nat.add_sub_cancel]

end A023828

/-! ## A023828.P7643019356545621843

`A132896(A139277(n+2)+2)`
-/

namespace A023828.P7643019356545621843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A139277 (n + 2) + 2).toNat

end

end A023828.P7643019356545621843

namespace A023828

/-- `A132896(A139277(n+2)+2)` -/
def P7643019356545621843.Spec : Prop :=
  ∀ n, P7643019356545621843.a n = A023828 (n + 2)

end A023828

/-!
# A023829: Sum of exponents in prime-power factorization of C(4n,n-3).

The programs for A023829, the canonical program `A023829.P17369024304238667941` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023829 has offset 3).

The definition of A023829 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023829.P17369024304238667941

`A023828(n+3)-A001222(3*(n+3)+3)+A001222(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A023829

/-- `A023828(n+3)-A001222(3*(n+3)+3)+A001222(n+1)` -/
def P17369024304238667941.Spec : Prop :=
  ∀ n, P17369024304238667941.a n = A023829 (n + 3)

theorem P17369024304238667941.correct : P17369024304238667941.Spec := by
  intro n
  simp only [A023829, Nat.add_sub_cancel]

end A023829

/-! ## A023829.P14390720548056909034

`A132896(A139277(n+3)+3)`
-/

namespace A023829.P14390720548056909034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A139277 (n + 3) + 3).toNat

end

end A023829.P14390720548056909034

namespace A023829

/-- `A132896(A139277(n+3)+3)` -/
def P14390720548056909034.Spec : Prop :=
  ∀ n, P14390720548056909034.a n = A023829 (n + 3)

end A023829

/-!
# A023830: Sum of exponents in prime-power factorization of C(4n,n-4).

The programs for A023830, the canonical program `A023830.P15633288561888369434` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023830 has offset 4).

The definition of A023830 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023830.P15633288561888369434

`A023829(n+4)-A001222(3*(n+4)+4)+A001222(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A023830

/-- `A023829(n+4)-A001222(3*(n+4)+4)+A001222(n+1)` -/
def P15633288561888369434.Spec : Prop :=
  ∀ n, P15633288561888369434.a n = A023830 (n + 4)

theorem P15633288561888369434.correct : P15633288561888369434.Spec := by
  intro n
  simp only [A023830, Nat.add_sub_cancel]

end A023830

/-! ## A023830.P5987181243671787923

`A132896(A139277(n+4)+4)`
-/

namespace A023830.P5987181243671787923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A139277 (n + 4) + 4).toNat

end

end A023830.P5987181243671787923

namespace A023830

/-- `A132896(A139277(n+4)+4)` -/
def P5987181243671787923.Spec : Prop :=
  ∀ n, P5987181243671787923.a n = A023830 (n + 4)

end A023830

/-!
# A023831: Sum of exponents in prime-power factorization of C(4n,n+1).

The programs for A023831, the canonical program `A023831.P4827670749398913338` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023831 has offset 1).

The definition of A023831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023831.P4827670749398913338

`A023826(n+1)+A001222(3*(n+1))-A001222(n+2)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023831

/-- `A023826(n+1)+A001222(3*(n+1))-A001222(n+2)` -/
def P4827670749398913338.Spec : Prop :=
  ∀ n, P4827670749398913338.a n = A023831 (n + 1)

theorem P4827670749398913338.correct : P4827670749398913338.Spec := by
  intro n
  simp only [A023831, Nat.add_sub_cancel]

end A023831

/-! ## A023831.P14149913374094670833

`A023817(n+1)+A023990(n+1)+1`
-/

namespace A023831.P14149913374094670833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023817 (n + 1) + (A023990 (n + 1) + 1)

end

end A023831.P14149913374094670833

namespace A023831

/-- `A023817(n+1)+A023990(n+1)+1` -/
def P14149913374094670833.Spec : Prop :=
  ∀ n, P14149913374094670833.a n = A023831 (n + 1)

end A023831

/-! ## A023831.P409787751788161392

`A023826(n+1)+1-A076191(n+1)`
-/

namespace A023831.P409787751788161392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023826 (n + 1) + (1 - A076191 (n + 1))

end

end A023831.P409787751788161392

namespace A023831

/-- `A023826(n+1)+1-A076191(n+1)` -/
def P409787751788161392.Spec : Prop :=
  ∀ n, P409787751788161392.a n = A023831 (n + 1)

end A023831

/-! ## A023831.P988621110131984117

`A023823(n+1)+A023826(n+1)-A023819(n+1)`
-/

namespace A023831.P988621110131984117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023823 (n + 1) + (A023826 (n + 1) - A023819 (n + 1))

end

end A023831.P988621110131984117

namespace A023831

/-- `A023823(n+1)+A023826(n+1)-A023819(n+1)` -/
def P988621110131984117.Spec : Prop :=
  ∀ n, P988621110131984117.a n = A023831 (n + 1)

end A023831

/-! ## A023831.P8516569437151037694

`A023817(n+1)+A023835(n+1)-A023820(n+1)`
-/

namespace A023831.P8516569437151037694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023817 (n + 1) + (A023835 (n + 1) - A023820 (n + 1))

end

end A023831.P8516569437151037694

namespace A023831

/-- `A023817(n+1)+A023835(n+1)-A023820(n+1)` -/
def P8516569437151037694.Spec : Prop :=
  ∀ n, P8516569437151037694.a n = A023831 (n + 1)

end A023831

/-! ## A023831.P3966187439224410544

`A023823(n+1)+A023854(n+1)-A023853(n+1)`
-/

namespace A023831.P3966187439224410544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023823 (n + 1) + (A023854 (n + 1) - A023853 (n + 1))

end

end A023831.P3966187439224410544

namespace A023831

/-- `A023823(n+1)+A023854(n+1)-A023853(n+1)` -/
def P3966187439224410544.Spec : Prop :=
  ∀ n, P3966187439224410544.a n = A023831 (n + 1)

end A023831

/-!
# A023832: Sum of exponents in prime-power factorization of C(4n,n+2).

The programs for A023832, the canonical program `A023832.P9870183925900846614` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023832 has offset 1).

The definition of A023832 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023832.P9870183925900846614

`A023831(n+1)+A001222(3*(n+1)-1)-A001222(n+3)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023832

/-- `A023831(n+1)+A001222(3*(n+1)-1)-A001222(n+3)` -/
def P9870183925900846614.Spec : Prop :=
  ∀ n, P9870183925900846614.a n = A023832 (n + 1)

theorem P9870183925900846614.correct : P9870183925900846614.Spec := by
  intro n
  simp only [A023832, Nat.add_sub_cancel]

end A023832

/-! ## A023832.P12771465699933448042

`A132896(A236267(n+1)+1)`
-/

namespace A023832.P12771465699933448042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A236267 (n + 1) + 1).toNat

end

end A023832.P12771465699933448042

namespace A023832

/-- `A132896(A236267(n+1)+1)` -/
def P12771465699933448042.Spec : Prop :=
  ∀ n, P12771465699933448042.a n = A023832 (n + 1)

end A023832

/-!
# A023833: Sum of exponents in prime-power factorization of C(4n,n+3).

The programs for A023833, the canonical program `A023833.P6706101550866346512` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023833 has offset 1).

The definition of A023833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023833.P6706101550866346512

`A023832(n+1)+A001222(3*(n+1)-2)-A001222(n+4)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A023833

/-- `A023832(n+1)+A001222(3*(n+1)-2)-A001222(n+4)` -/
def P6706101550866346512.Spec : Prop :=
  ∀ n, P6706101550866346512.a n = A023833 (n + 1)

theorem P6706101550866346512.correct : P6706101550866346512.Spec := by
  intro n
  simp only [A023833, Nat.add_sub_cancel]

end A023833

/-! ## A023833.P10261457496004105158

`A132896(A236267(n+1)+2)`
-/

namespace A023833.P10261457496004105158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A236267 (n + 1) + 2).toNat

end

end A023833.P10261457496004105158

namespace A023833

/-- `A132896(A236267(n+1)+2)` -/
def P10261457496004105158.Spec : Prop :=
  ∀ n, P10261457496004105158.a n = A023833 (n + 1)

end A023833

/-!
# A023834: Sum of exponents in prime-power factorization of C(4n,2n).

The programs for A023834, the canonical program `A023834.P16787518251000114194` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023834 has offset 0).

The definition of A023834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023834.P16787518251000114194

`A022559(4*n)-2*A022559(2*n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023834

/-- `A022559(4*n)-2*A022559(2*n)` -/
def P16787518251000114194.Spec : Prop :=
  ∀ n, P16787518251000114194.a n = A023834 n

theorem P16787518251000114194.correct : P16787518251000114194.Spec := by
  intro n
  simp only [A023834]

end A023834

/-! ## A023834.P3657226032117480719

`A023816(2*n)`
-/

namespace A023834.P3657226032117480719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 (2 * n)

end

end A023834.P3657226032117480719

namespace A023834

/-- `A023816(2*n)` -/
def P3657226032117480719.Spec : Prop :=
  ∀ n, P3657226032117480719.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P3657226032117480719.correct : P3657226032117480719.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P3657226032117480719.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P16216113344233908637

`A023986(n)+A023816(n)`
-/

namespace A023834.P16216113344233908637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023986 n + A023816 n

end

end A023834.P16216113344233908637

namespace A023834

/-- `A023986(n)+A023816(n)` -/
def P16216113344233908637.Spec : Prop :=
  ∀ n, P16216113344233908637.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P16216113344233908637.correct : P16216113344233908637.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P16216113344233908637.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023986, A023986.P6172043282524275894.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P11498532202207240200

`A023990(n)+A023819(n)`
-/

namespace A023834.P11498532202207240200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023990 n + A023819 n

end

end A023834.P11498532202207240200

namespace A023834

/-- `A023990(n)+A023819(n)` -/
def P11498532202207240200.Spec : Prop :=
  ∀ n, P11498532202207240200.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P11498532202207240200.correct : P11498532202207240200.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P11498532202207240200.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023819, A023819.P15358664152866393371.a, A023990, A023990.P3946053488396366451.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023978, A023978.P11474590108139116730.a, A023980, A023980.P13035758360106054050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P8376833858577247768

`A023980(n)-A023816(n)`
-/

namespace A023834.P8376833858577247768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023980 n - A023816 n

end

end A023834.P8376833858577247768

namespace A023834

/-- `A023980(n)-A023816(n)` -/
def P8376833858577247768.Spec : Prop :=
  ∀ n, P8376833858577247768.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P8376833858577247768.correct : P8376833858577247768.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P8376833858577247768.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023980, A023980.P13035758360106054050.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P4094015683738490655

`A023983(n)-A023837(n)`
-/

namespace A023834.P4094015683738490655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023983 n - A023837 n

end

end A023834.P4094015683738490655

namespace A023834

/-- `A023983(n)-A023837(n)` -/
def P4094015683738490655.Spec : Prop :=
  ∀ n, P4094015683738490655.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P4094015683738490655.correct : P4094015683738490655.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P4094015683738490655.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023837, A023837.P5350256569569073344.a, A023983, A023983.P6771169843760342550.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023826, A023826.P15834259250542609692.a, A023982, A023982.P10936420451098235543.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P7833233706781372615

`A023985(n)-A023853(n)`
-/

namespace A023834.P7833233706781372615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023985 n - A023853 n

end

end A023834.P7833233706781372615

namespace A023834

/-- `A023985(n)-A023853(n)` -/
def P7833233706781372615.Spec : Prop :=
  ∀ n, P7833233706781372615.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P7833233706781372615.correct : P7833233706781372615.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P7833233706781372615.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023853, A023853.P3578139371174769499.a, A023985, A023985.P1168665927109515625.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P6791923662414564425

`2*A023980(n)-A023979(n)`
-/

namespace A023834.P6791923662414564425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023980 n - A023979 n

end

end A023834.P6791923662414564425

namespace A023834

/-- `2*A023980(n)-A023979(n)` -/
def P6791923662414564425.Spec : Prop :=
  ∀ n, P6791923662414564425.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P6791923662414564425.correct : P6791923662414564425.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P6791923662414564425.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023979, A023979.P10012353997069429693.a, A023980, A023980.P13035758360106054050.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P10210510266451389556

`A023979(n)-(A023816(n)+A023816(n))`
-/

namespace A023834.P10210510266451389556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023979 n - (A023816 n + A023816 n)

end

end A023834.P10210510266451389556

namespace A023834

/-- `A023979(n)-(A023816(n)+A023816(n))` -/
def P10210510266451389556.Spec : Prop :=
  ∀ n, P10210510266451389556.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P10210510266451389556.correct : P10210510266451389556.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P10210510266451389556.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023979, A023979.P10012353997069429693.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P1054841049979515418

`A023847(n)+A023980(n)-A023982(n)`
-/

namespace A023834.P1054841049979515418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023847 n + (A023980 n - A023982 n)

end

end A023834.P1054841049979515418

namespace A023834

/-- `A023847(n)+A023980(n)-A023982(n)` -/
def P1054841049979515418.Spec : Prop :=
  ∀ n, P1054841049979515418.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P1054841049979515418.correct : P1054841049979515418.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P1054841049979515418.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023980, A023980.P13035758360106054050.a, A023982, A023982.P10936420451098235543.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P4310416742866975710

`A023982(n)+A023986(n)-A023847(n)`
-/

namespace A023834.P4310416742866975710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023982 n + (A023986 n - A023847 n)

end

end A023834.P4310416742866975710

namespace A023834

/-- `A023982(n)+A023986(n)-A023847(n)` -/
def P4310416742866975710.Spec : Prop :=
  ∀ n, P4310416742866975710.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P4310416742866975710.correct : P4310416742866975710.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P4310416742866975710.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023982, A023982.P10936420451098235543.a, A023986, A023986.P6172043282524275894.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023816, A023816.P10013856517239639057.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P8906294195081424763

`A023978(2*n)-A023819(2*n)`
-/

namespace A023834.P8906294195081424763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023978 (2 * n) - A023819 (2 * n)

end

end A023834.P8906294195081424763

namespace A023834

/-- `A023978(2*n)-A023819(2*n)` -/
def P8906294195081424763.Spec : Prop :=
  ∀ n, P8906294195081424763.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P8906294195081424763.correct : P8906294195081424763.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P8906294195081424763.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023819, A023819.P15358664152866393371.a, A023978, A023978.P11474590108139116730.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P8531523253858823820

`A023982(2*n)-A023847(2*n)`
-/

namespace A023834.P8531523253858823820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023982 (2 * n) - A023847 (2 * n)

end

end A023834.P8531523253858823820

namespace A023834

/-- `A023982(2*n)-A023847(2*n)` -/
def P8531523253858823820.Spec : Prop :=
  ∀ n, P8531523253858823820.a n = A023834 n

/-- Found by the tactic `unfold_references`. -/
theorem P8531523253858823820.correct : P8531523253858823820.Spec := by
  intro n
  simp only [A023834, Nat.add_sub_cancel, A023834.P8531523253858823820.a, A023834.P16787518251000114194.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023982, A023982.P10936420451098235543.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023834

/-! ## A023834.P7838931907622461683

`A182921(4*n)`
-/

namespace A023834.P7838931907622461683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182921 (4 * n)

end

end A023834.P7838931907622461683

namespace A023834

/-- `A182921(4*n)` -/
def P7838931907622461683.Spec : Prop :=
  ∀ n, P7838931907622461683.a n = A023834 n

end A023834

/-! ## A023834.P9871738376462424736

`A081399(2*n)+A001222(2*n+1)`
-/

namespace A023834.P9871738376462424736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 (2 * n) + A001222 (2 * n + 1)

end

end A023834.P9871738376462424736

namespace A023834

/-- `A081399(2*n)+A001222(2*n+1)` -/
def P9871738376462424736.Spec : Prop :=
  ∀ n, P9871738376462424736.a n = A023834 n

end A023834

/-! ## A023834.P1989295038090865706

`A048621(A008574(n))`
-/

namespace A023834.P1989295038090865706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048621 (A008574 n).toNat

end

end A023834.P1989295038090865706

namespace A023834

/-- `A048621(A008574(n))` -/
def P1989295038090865706.Spec : Prop :=
  ∀ n, P1989295038090865706.a n = A023834 n

end A023834

/-!
# A023835: Sum of exponents in prime-power factorization of C(4n,2n-1).

The programs for A023835, the canonical program `A023835.P8849903208192410256` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023835 has offset 1).

The definition of A023835 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023835.P8849903208192410256

`A023834(n+1)-A001222(2*(n+1)+1)+A001222(2*(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023835

/-- `A023834(n+1)-A001222(2*(n+1)+1)+A001222(2*(n+1))` -/
def P8849903208192410256.Spec : Prop :=
  ∀ n, P8849903208192410256.a n = A023835 (n + 1)

theorem P8849903208192410256.correct : P8849903208192410256.Spec := by
  intro n
  simp only [A023835, Nat.add_sub_cancel]

end A023835

/-! ## A023835.P15823514713915512242

`A023834(n+1)-A076191(2*(n+1))`
-/

namespace A023835.P15823514713915512242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023834 (n + 1) - A076191 (2 * (n + 1))

end

end A023835.P15823514713915512242

namespace A023835

/-- `A023834(n+1)-A076191(2*(n+1))` -/
def P15823514713915512242.Spec : Prop :=
  ∀ n, P15823514713915512242.a n = A023835 (n + 1)

end A023835

/-! ## A023835.P2743895694547808382

`A023820(n+1)+A023831(n+1)-A023817(n+1)`
-/

namespace A023835.P2743895694547808382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023820 (n + 1) + (A023831 (n + 1) - A023817 (n + 1))

end

end A023835.P2743895694547808382

namespace A023835

/-- `A023820(n+1)+A023831(n+1)-A023817(n+1)` -/
def P2743895694547808382.Spec : Prop :=
  ∀ n, P2743895694547808382.a n = A023835 (n + 1)

end A023835

/-! ## A023835.P2483094912352362283

`A023817(2*(n+1))`
-/

namespace A023835.P2483094912352362283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023817 (2 * (n + 1))

end

end A023835.P2483094912352362283

namespace A023835

/-- `A023817(2*(n+1))` -/
def P2483094912352362283.Spec : Prop :=
  ∀ n, P2483094912352362283.a n = A023835 (n + 1)

end A023835

/-! ## A023835.P8214823684391294144

`A023991(2*(n+1))-A023819(2*(n+1))`
-/

namespace A023835.P8214823684391294144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023991 (2 * (n + 1)) - A023819 (2 * (n + 1))

end

end A023835.P8214823684391294144

namespace A023835

/-- `A023991(2*(n+1))-A023819(2*(n+1))` -/
def P8214823684391294144.Spec : Prop :=
  ∀ n, P8214823684391294144.a n = A023835 (n + 1)

end A023835

/-! ## A023835.P7771460057130373196

`A023816(2*(n+1))-A076191(2*(n+1))`
-/

namespace A023835.P7771460057130373196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 (2 * (n + 1)) - A076191 (2 * (n + 1))

end

end A023835.P7771460057130373196

namespace A023835

/-- `A023816(2*(n+1))-A076191(2*(n+1))` -/
def P7771460057130373196.Spec : Prop :=
  ∀ n, P7771460057130373196.a n = A023835 (n + 1)

end A023835

/-!
# A023836: Sum of exponents in prime-power factorization of C(4n,2n-2).

The programs for A023836, the canonical program `A023836.P4434830297620325670` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023836 has offset 1).

The definition of A023836 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023836.P4434830297620325670

`A023835(n+1)-A001222(2*(n+1)+2)+A001222(2*(n+1)-1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023836

/-- `A023835(n+1)-A001222(2*(n+1)+2)+A001222(2*(n+1)-1)` -/
def P4434830297620325670.Spec : Prop :=
  ∀ n, P4434830297620325670.a n = A023836 (n + 1)

theorem P4434830297620325670.correct : P4434830297620325670.Spec := by
  intro n
  simp only [A023836, Nat.add_sub_cancel]

end A023836

/-! ## A023836.P17911179185836424912

`A023818(2*(1+n))`
-/

namespace A023836.P17911179185836424912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023818 (2 * (1 + n))

end

end A023836.P17911179185836424912

namespace A023836

/-- `A023818(2*(1+n))` -/
def P17911179185836424912.Spec : Prop :=
  ∀ n, P17911179185836424912.a n = A023836 (n + 1)

end A023836

/-!
# A023837: Sum of exponents in prime-power factorization of C(5n,n).

The programs for A023837, the canonical program `A023837.P5350256569569073344` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023837 has offset 0).

The definition of A023837 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023837.P5350256569569073344

`A023982(n)-A023826(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023837

/-- `A023982(n)-A023826(n)` -/
def P5350256569569073344.Spec : Prop :=
  ∀ n, P5350256569569073344.a n = A023837 n

theorem P5350256569569073344.correct : P5350256569569073344.Spec := by
  intro n
  simp only [A023837]

end A023837

/-! ## A023837.P2499012818403709078

`A023983(n)-A023834(n)`
-/

namespace A023837.P2499012818403709078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023983 n - A023834 n

end

end A023837.P2499012818403709078

namespace A023837

/-- `A023983(n)-A023834(n)` -/
def P2499012818403709078.Spec : Prop :=
  ∀ n, P2499012818403709078.a n = A023837 n

/-- Found by the tactic `unfold_references`. -/
theorem P2499012818403709078.correct : P2499012818403709078.Spec := by
  intro n
  simp only [A023837, Nat.add_sub_cancel, A023837.P2499012818403709078.a, A023837.P5350256569569073344.a, A023826, A023826.P15834259250542609692.a, A023834, A023834.P16787518251000114194.a, A023982, A023982.P10936420451098235543.a, A023983, A023983.P6771169843760342550.a, A022559, A022559.P10554250414511796107.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023837

/-! ## A023837.P9244804015615387546

`A023847(n)-A023990(n)`
-/

namespace A023837.P9244804015615387546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023847 n - A023990 n

end

end A023837.P9244804015615387546

namespace A023837

/-- `A023847(n)-A023990(n)` -/
def P9244804015615387546.Spec : Prop :=
  ∀ n, P9244804015615387546.a n = A023837 n

/-- Found by the tactic `unfold_references`. -/
theorem P9244804015615387546.correct : P9244804015615387546.Spec := by
  intro n
  simp only [A023837, Nat.add_sub_cancel, A023837.P9244804015615387546.a, A023837.P5350256569569073344.a, A023826, A023826.P15834259250542609692.a, A023847, A023847.P14275358432901394298.a, A023982, A023982.P10936420451098235543.a, A023990, A023990.P3946053488396366451.a, A022559, A022559.P10554250414511796107.a, A023978, A023978.P11474590108139116730.a, A023980, A023980.P13035758360106054050.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023837

/-! ## A023837.P6150392111193627233

`A023981(n)-A023979(n)`
-/

namespace A023837.P6150392111193627233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023981 n - A023979 n

end

end A023837.P6150392111193627233

namespace A023837

/-- `A023981(n)-A023979(n)` -/
def P6150392111193627233.Spec : Prop :=
  ∀ n, P6150392111193627233.a n = A023837 n

/-- Found by the tactic `unfold_references`. -/
theorem P6150392111193627233.correct : P6150392111193627233.Spec := by
  intro n
  simp only [A023837, Nat.add_sub_cancel, A023837.P6150392111193627233.a, A023837.P5350256569569073344.a, A023826, A023826.P15834259250542609692.a, A023979, A023979.P10012353997069429693.a, A023981, A023981.P8513506632808306074.a, A023982, A023982.P10936420451098235543.a, A022559, A022559.P10554250414511796107.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023837

/-! ## A023837.P6046530398404593859

`A023819(n)+A023982(n)-A023980(n)`
-/

namespace A023837.P6046530398404593859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023819 n + (A023982 n - A023980 n)

end

end A023837.P6046530398404593859

namespace A023837

/-- `A023819(n)+A023982(n)-A023980(n)` -/
def P6046530398404593859.Spec : Prop :=
  ∀ n, P6046530398404593859.a n = A023837 n

/-- Found by the tactic `unfold_references`. -/
theorem P6046530398404593859.correct : P6046530398404593859.Spec := by
  intro n
  simp only [A023837, Nat.add_sub_cancel, A023837.P6046530398404593859.a, A023837.P5350256569569073344.a, A023819, A023819.P15358664152866393371.a, A023826, A023826.P15834259250542609692.a, A023980, A023980.P13035758360106054050.a, A023982, A023982.P10936420451098235543.a, A022559, A022559.P10554250414511796107.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023837

/-! ## A023837.P4071091700634600062

`A023978(n)+A023982(n)-A023979(n)`
-/

namespace A023837.P4071091700634600062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023978 n + (A023982 n - A023979 n)

end

end A023837.P4071091700634600062

namespace A023837

/-- `A023978(n)+A023982(n)-A023979(n)` -/
def P4071091700634600062.Spec : Prop :=
  ∀ n, P4071091700634600062.a n = A023837 n

/-- Found by the tactic `unfold_references`. -/
theorem P4071091700634600062.correct : P4071091700634600062.Spec := by
  intro n
  simp only [A023837, Nat.add_sub_cancel, A023837.P4071091700634600062.a, A023837.P5350256569569073344.a, A023826, A023826.P15834259250542609692.a, A023978, A023978.P11474590108139116730.a, A023979, A023979.P10012353997069429693.a, A023982, A023982.P10936420451098235543.a, A022559, A022559.P10554250414511796107.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023837

/-! ## A023837.P7283860536213062544

`A023983(n)-A023816(2*n)`
-/

namespace A023837.P7283860536213062544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023983 n - A023816 (2 * n)

end

end A023837.P7283860536213062544

namespace A023837

/-- `A023983(n)-A023816(2*n)` -/
def P7283860536213062544.Spec : Prop :=
  ∀ n, P7283860536213062544.a n = A023837 n

/-- Found by the tactic `unfold_references`. -/
theorem P7283860536213062544.correct : P7283860536213062544.Spec := by
  intro n
  simp only [A023837, Nat.add_sub_cancel, A023837.P7283860536213062544.a, A023837.P5350256569569073344.a, A023816, A023816.P10013856517239639057.a, A023826, A023826.P15834259250542609692.a, A023982, A023982.P10936420451098235543.a, A023983, A023983.P6771169843760342550.a, A022559, A022559.P10554250414511796107.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023837

/-!
# A023838: Sum of exponents in prime-power factorization of C(5n,n-1).

The programs for A023838, the canonical program `A023838.P16621969469305383869` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023838 has offset 1).

The definition of A023838 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023837, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023838.P16621969469305383869

`A023837(n+1)-A001222(4*(n+1)+1)+A001222(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023838

/-- `A023837(n+1)-A001222(4*(n+1)+1)+A001222(n+1)` -/
def P16621969469305383869.Spec : Prop :=
  ∀ n, P16621969469305383869.a n = A023838 (n + 1)

theorem P16621969469305383869.correct : P16621969469305383869.Spec := by
  intro n
  simp only [A023838, Nat.add_sub_cancel]

end A023838

/-! ## A023838.P3482833939791616918

`A022559(5*(n+1))-(A022559(4*n+5)+A022559(n))`
-/

namespace A023838.P3482833939791616918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (5 * (n + 1)) - (A022559 (4 * n + 5) + A022559 n)

end

end A023838.P3482833939791616918

namespace A023838

/-- `A022559(5*(n+1))-(A022559(4*n+5)+A022559(n))` -/
def P3482833939791616918.Spec : Prop :=
  ∀ n, P3482833939791616918.a n = A023838 (n + 1)

end A023838

/-! ## A023838.P3876961913990149550

`A132896(A144312(n+1)+n)`
-/

namespace A023838.P3876961913990149550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A144312 (n + 1) + (n : ℤ)).toNat

end

end A023838.P3876961913990149550

namespace A023838

/-- `A132896(A144312(n+1)+n)` -/
def P3876961913990149550.Spec : Prop :=
  ∀ n, P3876961913990149550.a n = A023838 (n + 1)

end A023838

/-!
# A023839: Sum of exponents in prime-power factorization of C(5n,n-2).

The programs for A023839, the canonical program `A023839.P2652498098915009727` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023839 has offset 2).

The definition of A023839 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023838, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023839.P2652498098915009727

`A023838(n+2)-A001222(4*(n+2)+2)+A001222(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A023839

/-- `A023838(n+2)-A001222(4*(n+2)+2)+A001222(n+1)` -/
def P2652498098915009727.Spec : Prop :=
  ∀ n, P2652498098915009727.a n = A023839 (n + 2)

theorem P2652498098915009727.correct : P2652498098915009727.Spec := by
  intro n
  simp only [A023839, Nat.add_sub_cancel]

end A023839

/-! ## A023839.P2778807329574905797

`A132896(A144312(n+2)+n)`
-/

namespace A023839.P2778807329574905797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A144312 (n + 2) + (n : ℤ)).toNat

end

end A023839.P2778807329574905797

namespace A023839

/-- `A132896(A144312(n+2)+n)` -/
def P2778807329574905797.Spec : Prop :=
  ∀ n, P2778807329574905797.a n = A023839 (n + 2)

end A023839

/-!
# A023840: Sum of exponents in prime-power factorization of C(5n,n-3).

The programs for A023840, the canonical program `A023840.P14102438472677214006` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023840 has offset 3).

The definition of A023840 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023839, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023840.P14102438472677214006

`A023839(n+3)-A001222(4*(n+3)+3)+A001222(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A023840

/-- `A023839(n+3)-A001222(4*(n+3)+3)+A001222(n+1)` -/
def P14102438472677214006.Spec : Prop :=
  ∀ n, P14102438472677214006.a n = A023840 (n + 3)

theorem P14102438472677214006.correct : P14102438472677214006.Spec := by
  intro n
  simp only [A023840, Nat.add_sub_cancel]

end A023840

/-!
# A023841: Sum of exponents in prime-power factorization of C(5n,n-4).

The programs for A023841, the canonical program `A023841.P8921566957589829579` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023841 has offset 4).

The definition of A023841 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023840, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023841.P8921566957589829579

`A023840(n+4)-A001222(4*(n+4)+4)+A001222(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A023841

/-- `A023840(n+4)-A001222(4*(n+4)+4)+A001222(n+1)` -/
def P8921566957589829579.Spec : Prop :=
  ∀ n, P8921566957589829579.a n = A023841 (n + 4)

theorem P8921566957589829579.correct : P8921566957589829579.Spec := by
  intro n
  simp only [A023841, Nat.add_sub_cancel]

end A023841

/-!
# A023842: Sum of exponents in prime-power factorization of C(5n,n-5).

The programs for A023842, the canonical program `A023842.P1413562960489677720` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023842 has offset 5).

The definition of A023842 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023841, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023842.P1413562960489677720

`A023841(n+5)-A001222(4*(n+5)+5)+A001222(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A023842

/-- `A023841(n+5)-A001222(4*(n+5)+5)+A001222(n+1)` -/
def P1413562960489677720.Spec : Prop :=
  ∀ n, P1413562960489677720.a n = A023842 (n + 5)

theorem P1413562960489677720.correct : P1413562960489677720.Spec := by
  intro n
  simp only [A023842, Nat.add_sub_cancel]

end A023842

/-!
# A023843: Sum of exponents in prime-power factorization of C(5n,n+1).

The programs for A023843, the canonical program `A023843.P15699419849181094773` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023843 has offset 1).

The definition of A023843 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023837, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023843.P15699419849181094773

`A023837(n+1)+A001222(4*(n+1))-A001222(n+2)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023843

/-- `A023837(n+1)+A001222(4*(n+1))-A001222(n+2)` -/
def P15699419849181094773.Spec : Prop :=
  ∀ n, P15699419849181094773.a n = A023843 (n + 1)

theorem P15699419849181094773.correct : P15699419849181094773.Spec := by
  intro n
  simp only [A023843, Nat.add_sub_cancel]

end A023843

/-! ## A023843.P5727602054500264373

`A023837(n+1)+2-A076191(n+1)`
-/

namespace A023843.P5727602054500264373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023837 (n + 1) + (2 - A076191 (n + 1))

end

end A023843.P5727602054500264373

namespace A023843

/-- `A023837(n+1)+2-A076191(n+1)` -/
def P5727602054500264373.Spec : Prop :=
  ∀ n, P5727602054500264373.a n = A023843 (n + 1)

end A023843

/-! ## A023843.P9767717814302537954

`A132896(A144312(n+1)+n+2)`
-/

namespace A023843.P9767717814302537954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A144312 (n + 1) + (n + 2 : ℤ)).toNat

end

end A023843.P9767717814302537954

namespace A023843

/-- `A132896(A144312(n+1)+n+2)` -/
def P9767717814302537954.Spec : Prop :=
  ∀ n, P9767717814302537954.a n = A023843 (n + 1)

end A023843

/-!
# A023844: Sum of exponents in prime-power factorization of C(5n,n+2).

The programs for A023844, the canonical program `A023844.P16963117519615248809` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023844 has offset 1).

The definition of A023844 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023843, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023844.P16963117519615248809

`A023843(n+1)+A001222(4*(n+1)-1)-A001222(n+3)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A023844

/-- `A023843(n+1)+A001222(4*(n+1)-1)-A001222(n+3)` -/
def P16963117519615248809.Spec : Prop :=
  ∀ n, P16963117519615248809.a n = A023844 (n + 1)

theorem P16963117519615248809.correct : P16963117519615248809.Spec := by
  intro n
  simp only [A023844, Nat.add_sub_cancel]

end A023844

/-! ## A023844.P14099950869221485199

`A132896(A167614(5*n+4)+n)`
-/

namespace A023844.P14099950869221485199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A167614 (5 * n + 4) + (n : ℤ)).toNat

end

end A023844.P14099950869221485199

namespace A023844

/-- `A132896(A167614(5*n+4)+n)` -/
def P14099950869221485199.Spec : Prop :=
  ∀ n, P14099950869221485199.a n = A023844 (n + 1)

end A023844

/-!
# A023845: Sum of exponents in prime-power factorization of binomial(5n, n+3).

The programs for A023845, the canonical program `A023845.P1372337927519575379` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023845 has offset 1).

The definition of A023845 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023844, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023845.P1372337927519575379

`A023844(n+1)+A001222(4*(n+1)-2)-A001222(n+4)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A023845

/-- `A023844(n+1)+A001222(4*(n+1)-2)-A001222(n+4)` -/
def P1372337927519575379.Spec : Prop :=
  ∀ n, P1372337927519575379.a n = A023845 (n + 1)

theorem P1372337927519575379.correct : P1372337927519575379.Spec := by
  intro n
  simp only [A023845, Nat.add_sub_cancel]

end A023845

/-! ## A023845.P16728282538883376350

`A132896(A144312(n+1)+n+4)`
-/

namespace A023845.P16728282538883376350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A144312 (n + 1) + (n + 4 : ℤ)).toNat

end

end A023845.P16728282538883376350

namespace A023845

/-- `A132896(A144312(n+1)+n+4)` -/
def P16728282538883376350.Spec : Prop :=
  ∀ n, P16728282538883376350.a n = A023845 (n + 1)

end A023845

/-!
# A023846: Sum of exponents in prime-power factorization of binomial(5n, n+4).

The programs for A023846, the canonical program `A023846.P8613992611959378420` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023846 has offset 1).

The definition of A023846 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023845, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023846.P8613992611959378420

`A023845(n+1)+A001222(4*(n+1)-3)-A001222(n+5)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A023846

/-- `A023845(n+1)+A001222(4*(n+1)-3)-A001222(n+5)` -/
def P8613992611959378420.Spec : Prop :=
  ∀ n, P8613992611959378420.a n = A023846 (n + 1)

theorem P8613992611959378420.correct : P8613992611959378420.Spec := by
  intro n
  simp only [A023846, Nat.add_sub_cancel]

end A023846

/-! ## A023846.P10224252039587860531

`A132896(A052905(5*n+3)-(n+1))`
-/

namespace A023846.P10224252039587860531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A052905 (5 * n + 3) - (n + 1 : ℤ)).toNat

end

end A023846.P10224252039587860531

namespace A023846

/-- `A132896(A052905(5*n+3)-(n+1))` -/
def P10224252039587860531.Spec : Prop :=
  ∀ n, P10224252039587860531.a n = A023846 (n + 1)

end A023846

/-!
# A023847: Sum of exponents in prime-power factorization of binomial(5n, 2n).

The programs for A023847, the canonical program `A023847.P14275358432901394298` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023847 has offset 0).

The definition of A023847 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023847.P722260123791902877

`A023987(n)+A023819(n)`
-/

namespace A023847.P722260123791902877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023987 n + A023819 n

end

end A023847.P722260123791902877

namespace A023847

/-- `A023987(n)+A023819(n)` -/
def P722260123791902877.Spec : Prop :=
  ∀ n, P722260123791902877.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P722260123791902877.correct : P722260123791902877.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P722260123791902877.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023819, A023819.P15358664152866393371.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P2685303777487217207

`A023990(n)+A023837(n)`
-/

namespace A023847.P2685303777487217207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023990 n + A023837 n

end

end A023847.P2685303777487217207

namespace A023847

/-- `A023990(n)+A023837(n)` -/
def P2685303777487217207.Spec : Prop :=
  ∀ n, P2685303777487217207.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P2685303777487217207.correct : P2685303777487217207.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P2685303777487217207.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023837, A023837.P5350256569569073344.a, A023990, A023990.P3946053488396366451.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023826, A023826.P15834259250542609692.a, A023978, A023978.P11474590108139116730.a, A023980, A023980.P13035758360106054050.a, A023982, A023982.P10936420451098235543.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P4336936229435989873

`A023982(n)-A023816(n)`
-/

namespace A023847.P4336936229435989873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023982 n - A023816 n

end

end A023847.P4336936229435989873

namespace A023847

/-- `A023982(n)-A023816(n)` -/
def P4336936229435989873.Spec : Prop :=
  ∀ n, P4336936229435989873.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P4336936229435989873.correct : P4336936229435989873.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P4336936229435989873.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023982, A023982.P10936420451098235543.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P15385802884510016863

`A023983(n)-A023819(n)`
-/

namespace A023847.P15385802884510016863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023983 n - A023819 n

end

end A023847.P15385802884510016863

namespace A023847

/-- `A023983(n)-A023819(n)` -/
def P15385802884510016863.Spec : Prop :=
  ∀ n, P15385802884510016863.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P15385802884510016863.correct : P15385802884510016863.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P15385802884510016863.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023819, A023819.P15358664152866393371.a, A023983, A023983.P6771169843760342550.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P4068344082604164982

`A023837(n)+A023826(n)-A023816(n)`
-/

namespace A023847.P4068344082604164982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023837 n + A023826 n - A023816 n

end

end A023847.P4068344082604164982

namespace A023847

/-- `A023837(n)+A023826(n)-A023816(n)` -/
def P4068344082604164982.Spec : Prop :=
  ∀ n, P4068344082604164982.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P4068344082604164982.correct : P4068344082604164982.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P4068344082604164982.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023826, A023826.P15834259250542609692.a, A023837, A023837.P5350256569569073344.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023982, A023982.P10936420451098235543.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P16159064620565118084

`A023834(n)+A023982(n)-A023980(n)`
-/

namespace A023847.P16159064620565118084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023834 n + (A023982 n - A023980 n)

end

end A023847.P16159064620565118084

namespace A023847

/-- `A023834(n)+A023982(n)-A023980(n)` -/
def P16159064620565118084.Spec : Prop :=
  ∀ n, P16159064620565118084.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P16159064620565118084.correct : P16159064620565118084.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P16159064620565118084.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023834, A023834.P16787518251000114194.a, A023980, A023980.P13035758360106054050.a, A023982, A023982.P10936420451098235543.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P13336545015466702536

`A023982(n)+A023986(n)-A023834(n)`
-/

namespace A023847.P13336545015466702536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023982 n + (A023986 n - A023834 n)

end

end A023847.P13336545015466702536

namespace A023847

/-- `A023982(n)+A023986(n)-A023834(n)` -/
def P13336545015466702536.Spec : Prop :=
  ∀ n, P13336545015466702536.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P13336545015466702536.correct : P13336545015466702536.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P13336545015466702536.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023834, A023834.P16787518251000114194.a, A023982, A023982.P10936420451098235543.a, A023986, A023986.P6172043282524275894.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023816, A023816.P10013856517239639057.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P12331920954059854783

`A023980(n)+A023982(n)-A023979(n)`
-/

namespace A023847.P12331920954059854783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023980 n + (A023982 n - A023979 n)

end

end A023847.P12331920954059854783

namespace A023847

/-- `A023980(n)+A023982(n)-A023979(n)` -/
def P12331920954059854783.Spec : Prop :=
  ∀ n, P12331920954059854783.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P12331920954059854783.correct : P12331920954059854783.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P12331920954059854783.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023979, A023979.P10012353997069429693.a, A023980, A023980.P13035758360106054050.a, A023982, A023982.P10936420451098235543.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P18013049139068705780

`A023981(n)+A023990(n)-A023979(n)`
-/

namespace A023847.P18013049139068705780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023981 n + (A023990 n - A023979 n)

end

end A023847.P18013049139068705780

namespace A023847

/-- `A023981(n)+A023990(n)-A023979(n)` -/
def P18013049139068705780.Spec : Prop :=
  ∀ n, P18013049139068705780.a n = A023847 n

/-- Found by the tactic `unfold_references`. -/
theorem P18013049139068705780.correct : P18013049139068705780.Spec := by
  intro n
  simp only [A023847, Nat.add_sub_cancel, A023847.P18013049139068705780.a, A023847.P14275358432901394298.a, A022559, A022559.P10554250414511796107.a, A023979, A023979.P10012353997069429693.a, A023981, A023981.P8513506632808306074.a, A023990, A023990.P3946053488396366451.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023978, A023978.P11474590108139116730.a, A023980, A023980.P13035758360106054050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023847

/-! ## A023847.P14275358432901394298

`A022559(5*n)-(A022559(2*n)+A022559(3*n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023847

/-- `A022559(5*n)-(A022559(2*n)+A022559(3*n))` -/
def P14275358432901394298.Spec : Prop :=
  ∀ n, P14275358432901394298.a n = A023847 n

theorem P14275358432901394298.correct : P14275358432901394298.Spec := by
  intro n
  simp only [A023847]

end A023847

/-!
# A023848: Sum of exponents in prime-power factorization of binomial(5n, 2n-1).

The programs for A023848, the canonical program `A023848.P4594524187087143151` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023848 has offset 1).

The definition of A023848 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023847, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023848.P4594524187087143151

`A023847(n+1)-A001222(3*(n+1)+1)+A001222(2*(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023848

/-- `A023847(n+1)-A001222(3*(n+1)+1)+A001222(2*(n+1))` -/
def P4594524187087143151.Spec : Prop :=
  ∀ n, P4594524187087143151.a n = A023848 (n + 1)

theorem P4594524187087143151.correct : P4594524187087143151.Spec := by
  intro n
  simp only [A023848, Nat.add_sub_cancel]

end A023848

/-! ## A023848.P6688766548321985291

`A132896(A027379(5*(n+1))-(8*n+9))`
-/

namespace A023848.P6688766548321985291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 (A027379 (5 * (n + 1)) - (8 * n + 9 : ℤ)).toNat

end

end A023848.P6688766548321985291

namespace A023848

/-- `A132896(A027379(5*(n+1))-(8*n+9))` -/
def P6688766548321985291.Spec : Prop :=
  ∀ n, P6688766548321985291.a n = A023848 (n + 1)

end A023848

/-!
# A023849: Sum of exponents in prime-power factorization of binomial(5n, 2n-2).

The programs for A023849, the canonical program `A023849.P13620136702210670755` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023849 has offset 1).

The definition of A023849 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023848, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023849.P13620136702210670755

`A023848(n+1)-A001222(3*(n+1)+2)+A001222(2*(n+1)-1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023849

/-- `A023848(n+1)-A001222(3*(n+1)+2)+A001222(2*(n+1)-1)` -/
def P13620136702210670755.Spec : Prop :=
  ∀ n, P13620136702210670755.a n = A023849 (n + 1)

theorem P13620136702210670755.correct : P13620136702210670755.Spec := by
  intro n
  simp only [A023849, Nat.add_sub_cancel]

end A023849

/-! ## A023849.P17441238651744472369

`A132896(3*n+5+A000217(5*(n+1)))`
-/

namespace A023849.P17441238651744472369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 ((3 * n + 5 : ℤ) + A000217 (5 * (n + 1))).toNat

end

end A023849.P17441238651744472369

namespace A023849

/-- `A132896(3*n+5+A000217(5*(n+1)))` -/
def P17441238651744472369.Spec : Prop :=
  ∀ n, P17441238651744472369.a n = A023849 (n + 1)

end A023849

/-!
# A023850: Sum of exponents in prime-power factorization of binomial(5n, 2n+1).

The programs for A023850, the canonical program `A023850.P6926133530708258885` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023850 has offset 1).

The definition of A023850 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023847, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023850.P6926133530708258885

`A023847(n+1)+A001222(3*(n+1))-A001222(2*(n+1)+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023850

/-- `A023847(n+1)+A001222(3*(n+1))-A001222(2*(n+1)+1)` -/
def P6926133530708258885.Spec : Prop :=
  ∀ n, P6926133530708258885.a n = A023850 (n + 1)

theorem P6926133530708258885.correct : P6926133530708258885.Spec := by
  intro n
  simp only [A023850, Nat.add_sub_cancel]

end A023850

/-! ## A023850.P12212439031033019663

`A023820(n+1)+A023987(n+1)+1`
-/

namespace A023850.P12212439031033019663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023820 (n + 1) + (A023987 (n + 1) + 1)

end

end A023850.P12212439031033019663

namespace A023850

/-- `A023820(n+1)+A023987(n+1)+1` -/
def P12212439031033019663.Spec : Prop :=
  ∀ n, P12212439031033019663.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P11418180605857053883

`A023835(n+1)+A023837(n+1)-A023819(n+1)`
-/

namespace A023850.P11418180605857053883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023835 (n + 1) + (A023837 (n + 1) - A023819 (n + 1))

end

end A023850.P11418180605857053883

namespace A023850

/-- `A023835(n+1)+A023837(n+1)-A023819(n+1)` -/
def P11418180605857053883.Spec : Prop :=
  ∀ n, P11418180605857053883.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P686423896347788080

`A023835(n+1)+A023837(n+1)-(A023978(n+1)-A023816(n+1))`
-/

namespace A023850.P686423896347788080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023835 (n + 1) + (A023837 (n + 1) - (A023978 (n + 1) - A023816 (n + 1)))

end

end A023850.P686423896347788080

namespace A023850

/-- `A023835(n+1)+A023837(n+1)-(A023978(n+1)-A023816(n+1))` -/
def P686423896347788080.Spec : Prop :=
  ∀ n, P686423896347788080.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P1661005998422327981

`A023835(n+1)+A023837(n+1)-(A023980(n+1)-A023826(n+1))`
-/

namespace A023850.P1661005998422327981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023835 (n + 1) + (A023837 (n + 1) - (A023980 (n + 1) - A023826 (n + 1)))

end

end A023850.P1661005998422327981

namespace A023850

/-- `A023835(n+1)+A023837(n+1)-(A023980(n+1)-A023826(n+1))` -/
def P1661005998422327981.Spec : Prop :=
  ∀ n, P1661005998422327981.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P1570190819493801421

`A023835(n+1)+A023837(n+1)-(A023991(n+1)-A023817(n+1))`
-/

namespace A023850.P1570190819493801421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023835 (n + 1) + (A023837 (n + 1) - (A023991 (n + 1) - A023817 (n + 1)))

end

end A023850.P1570190819493801421

namespace A023850

/-- `A023835(n+1)+A023837(n+1)-(A023991(n+1)-A023817(n+1))` -/
def P1570190819493801421.Spec : Prop :=
  ∀ n, P1570190819493801421.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P3726763176751127720

`A023835(n+1)+A023837(n+1)-(A023834(n+1)-A023990(n+1))`
-/

namespace A023850.P3726763176751127720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023835 (n + 1) + (A023837 (n + 1) - (A023834 (n + 1) - A023990 (n + 1)))

end

end A023850.P3726763176751127720

namespace A023850

/-- `A023835(n+1)+A023837(n+1)-(A023834(n+1)-A023990(n+1))` -/
def P3726763176751127720.Spec : Prop :=
  ∀ n, P3726763176751127720.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P880509057875373646

`A023817(n+1)+A023835(n+1)-A023831(n+1)+A023987(n+1)+1`
-/

namespace A023850.P880509057875373646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023817 (n + 1) + (A023835 (n + 1) - A023831 (n + 1)) + (A023987 (n + 1) + 1)

end

end A023850.P880509057875373646

namespace A023850

/-- `A023817(n+1)+A023835(n+1)-A023831(n+1)+A023987(n+1)+1` -/
def P880509057875373646.Spec : Prop :=
  ∀ n, P880509057875373646.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P13876758528774065371

`A023835(n+1)+A023837(n+1)-(A023823(n+1)+A076191(n+1)-1)`
-/

namespace A023850.P13876758528774065371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023835 (n + 1) + (A023837 (n + 1) - (A023823 (n + 1) + (A076191 (n + 1) - 1)))

end

end A023850.P13876758528774065371

namespace A023850

/-- `A023835(n+1)+A023837(n+1)-(A023823(n+1)+A076191(n+1)-1)` -/
def P13876758528774065371.Spec : Prop :=
  ∀ n, P13876758528774065371.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P13974991419319972835

`A022559(3*(n+1))-(A022559(2*n+3)+A022559(n))+A023987(n+1)+1`
-/

namespace A023850.P13974991419319972835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (3 * (n + 1)) - (A022559 (2 * n + 3) + A022559 n) + (A023987 (n + 1) + 1)

end

end A023850.P13974991419319972835

namespace A023850

/-- `A022559(3*(n+1))-(A022559(2*n+3)+A022559(n))+A023987(n+1)+1` -/
def P13974991419319972835.Spec : Prop :=
  ∀ n, P13974991419319972835.a n = A023850 (n + 1)

end A023850

/-! ## A023850.P15184463303294084623

`A023823(n+1)-Δ[A023816(n+1)]+A023987(n+1)+1`
-/

namespace A023850.P15184463303294084623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023823 (n + 1) - (f1 (n + 1) - f1 n) + (A023987 (n + 1) + 1)

end

end A023850.P15184463303294084623

namespace A023850

/-- `A023823(n+1)-Δ[A023816(n+1)]+A023987(n+1)+1` -/
def P15184463303294084623.Spec : Prop :=
  ∀ n, P15184463303294084623.a n = A023850 (n + 1)

end A023850

/-!
# A023851: Sum of exponents in prime-power factorization of binomial(5n, 2n+2).

The programs for A023851, the canonical program `A023851.P10695035649832230325` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023851 has offset 1).

The definition of A023851 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023850, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023851.P10695035649832230325

`A023850(n+1)+A001222(3*(n+1)-1)-A001222(2*(n+1)+2)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023851

/-- `A023850(n+1)+A001222(3*(n+1)-1)-A001222(2*(n+1)+2)` -/
def P10695035649832230325.Spec : Prop :=
  ∀ n, P10695035649832230325.a n = A023851 (n + 1)

theorem P10695035649832230325.correct : P10695035649832230325.Spec := by
  intro n
  simp only [A023851, Nat.add_sub_cancel]

end A023851

/-! ## A023851.P4372502269700567454

`A132896(8*n+7+A000096(5*n+3))`
-/

namespace A023851.P4372502269700567454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132896 ((8 * n + 7 : ℤ) + A000096 (5 * n + 3)).toNat

end

end A023851.P4372502269700567454

namespace A023851

/-- `A132896(8*n+7+A000096(5*n+3))` -/
def P4372502269700567454.Spec : Prop :=
  ∀ n, P4372502269700567454.a n = A023851 (n + 1)

end A023851

/-! ## A023851.P1567479985462681417

`A058033(∑[A319910(n+1)])`
-/

namespace A023851.P1567479985462681417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319910 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058033 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A023851.P1567479985462681417

namespace A023851

/-- `A058033(∑[A319910(n+1)])` -/
def P1567479985462681417.Spec : Prop :=
  ∀ n, P1567479985462681417.a n = A023851 (n + 1)

end A023851

/-!
# A023852: Sum of exponents in prime-power factorization of binomial(6n, n).

The programs for A023852, the canonical program `A023852.P8552689552939452037` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023852 has offset 0).

The definition of A023852 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023852.P8552689552939452037

`A022559(6*n)-A022559(5*n)-A022559(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023852

/-- `A022559(6*n)-A022559(5*n)-A022559(n)` -/
def P8552689552939452037.Spec : Prop :=
  ∀ n, P8552689552939452037.a n = A023852 n

theorem P8552689552939452037.correct : P8552689552939452037.Spec := by
  intro n
  simp only [A023852]

end A023852

/-! ## A023852.P6864352498371080328

`A023854(n)-A023987(n)`
-/

namespace A023852.P6864352498371080328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023854 n - A023987 n

end

end A023852.P6864352498371080328

namespace A023852

/-- `A023854(n)-A023987(n)` -/
def P6864352498371080328.Spec : Prop :=
  ∀ n, P6864352498371080328.a n = A023852 n

/-- Found by the tactic `unfold_references`. -/
theorem P6864352498371080328.correct : P6864352498371080328.Spec := by
  intro n
  simp only [A023852, Nat.add_sub_cancel, A023852.P6864352498371080328.a, A023852.P8552689552939452037.a, A022559, A022559.P10554250414511796107.a, A023854, A023854.P5029670943387420428.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023819, A023819.P15358664152866393371.a, A023847, A023847.P14275358432901394298.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023852

/-! ## A023852.P9912117995894588381

`A023984(n)-A023981(n)`
-/

namespace A023852.P9912117995894588381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023984 n - A023981 n

end

end A023852.P9912117995894588381

namespace A023852

/-- `A023984(n)-A023981(n)` -/
def P9912117995894588381.Spec : Prop :=
  ∀ n, P9912117995894588381.a n = A023852 n

/-- Found by the tactic `unfold_references`. -/
theorem P9912117995894588381.correct : P9912117995894588381.Spec := by
  intro n
  simp only [A023852, Nat.add_sub_cancel, A023852.P9912117995894588381.a, A023852.P8552689552939452037.a, A022559, A022559.P10554250414511796107.a, A023981, A023981.P8513506632808306074.a, A023984, A023984.P15441145881468557615.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023852

/-! ## A023852.P3161886130543923215

`A023984(n)-(A023982(n)+A023978(n))`
-/

namespace A023852.P3161886130543923215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023984 n - (A023982 n + A023978 n)

end

end A023852.P3161886130543923215

namespace A023852

/-- `A023984(n)-(A023982(n)+A023978(n))` -/
def P3161886130543923215.Spec : Prop :=
  ∀ n, P3161886130543923215.a n = A023852 n

/-- Found by the tactic `unfold_references`. -/
theorem P3161886130543923215.correct : P3161886130543923215.Spec := by
  intro n
  simp only [A023852, Nat.add_sub_cancel, A023852.P3161886130543923215.a, A023852.P8552689552939452037.a, A022559, A022559.P10554250414511796107.a, A023978, A023978.P11474590108139116730.a, A023982, A023982.P10936420451098235543.a, A023984, A023984.P15441145881468557615.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023852

/-!
# A023853: Sum of exponents in prime-power factorization of binomial(6n, 2n).

The programs for A023853, the canonical program `A023853.P3578139371174769499` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023853 has offset 0).

The definition of A023853 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023853.P3578139371174769499

`A022559(6*n)-A022559(4*n)-A022559(2*n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023853

/-- `A022559(6*n)-A022559(4*n)-A022559(2*n)` -/
def P3578139371174769499.Spec : Prop :=
  ∀ n, P3578139371174769499.a n = A023853 n

theorem P3578139371174769499.correct : P3578139371174769499.Spec := by
  intro n
  simp only [A023853]

end A023853

/-! ## A023853.P9590478847082290221

`A023985(n)-A023834(n)`
-/

namespace A023853.P9590478847082290221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023985 n - A023834 n

end

end A023853.P9590478847082290221

namespace A023853

/-- `A023985(n)-A023834(n)` -/
def P9590478847082290221.Spec : Prop :=
  ∀ n, P9590478847082290221.a n = A023853 n

/-- Found by the tactic `unfold_references`. -/
theorem P9590478847082290221.correct : P9590478847082290221.Spec := by
  intro n
  simp only [A023853, Nat.add_sub_cancel, A023853.P9590478847082290221.a, A023853.P3578139371174769499.a, A022559, A022559.P10554250414511796107.a, A023834, A023834.P16787518251000114194.a, A023985, A023985.P1168665927109515625.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023853

/-! ## A023853.P13267125928501044555

`A023819(2*n)`
-/

namespace A023853.P13267125928501044555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023819 (2 * n)

end

end A023853.P13267125928501044555

namespace A023853

/-- `A023819(2*n)` -/
def P13267125928501044555.Spec : Prop :=
  ∀ n, P13267125928501044555.a n = A023853 n

/-- Found by the tactic `unfold_references`. -/
theorem P13267125928501044555.correct : P13267125928501044555.Spec := by
  intro n
  simp only [A023853, Nat.add_sub_cancel, A023853.P13267125928501044555.a, A023853.P3578139371174769499.a, A022559, A022559.P10554250414511796107.a, A023819, A023819.P15358664152866393371.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023853

/-! ## A023853.P244262224479924317

`A023978(2*n)-A023816(2*n)`
-/

namespace A023853.P244262224479924317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023978 (2 * n) - A023816 (2 * n)

end

end A023853.P244262224479924317

namespace A023853

/-- `A023978(2*n)-A023816(2*n)` -/
def P244262224479924317.Spec : Prop :=
  ∀ n, P244262224479924317.a n = A023853 n

/-- Found by the tactic `unfold_references`. -/
theorem P244262224479924317.correct : P244262224479924317.Spec := by
  intro n
  simp only [A023853, Nat.add_sub_cancel, A023853.P244262224479924317.a, A023853.P3578139371174769499.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A023978, A023978.P11474590108139116730.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023853

/-! ## A023853.P9769669581217966094

`A023847(2*n)-A023987(2*n)`
-/

namespace A023853.P9769669581217966094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023847 (2 * n) - A023987 (2 * n)

end

end A023853.P9769669581217966094

namespace A023853

/-- `A023847(2*n)-A023987(2*n)` -/
def P9769669581217966094.Spec : Prop :=
  ∀ n, P9769669581217966094.a n = A023853 n

/-- Found by the tactic `unfold_references`. -/
theorem P9769669581217966094.correct : P9769669581217966094.Spec := by
  intro n
  simp only [A023853, Nat.add_sub_cancel, A023853.P9769669581217966094.a, A023853.P3578139371174769499.a, A022559, A022559.P10554250414511796107.a, A023847, A023847.P14275358432901394298.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023819, A023819.P15358664152866393371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023853

/-!
# A023854: Sum of exponents in prime-power factorization of binomial(6n, 3n).

The programs for A023854, the canonical program `A023854.P5029670943387420428` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023854 has offset 0).

The definition of A023854 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023854.P5029670943387420428

`A022559(6*n)-2*A022559(3*n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023854

/-- `A022559(6*n)-2*A022559(3*n)` -/
def P5029670943387420428.Spec : Prop :=
  ∀ n, P5029670943387420428.a n = A023854 n

theorem P5029670943387420428.correct : P5029670943387420428.Spec := by
  intro n
  simp only [A023854]

end A023854

/-! ## A023854.P7073705152974914534

`A023987(n)+A023852(n)`
-/

namespace A023854.P7073705152974914534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023987 n + A023852 n

end

end A023854.P7073705152974914534

namespace A023854

/-- `A023987(n)+A023852(n)` -/
def P7073705152974914534.Spec : Prop :=
  ∀ n, P7073705152974914534.a n = A023854 n

/-- Found by the tactic `unfold_references`. -/
theorem P7073705152974914534.correct : P7073705152974914534.Spec := by
  intro n
  simp only [A023854, Nat.add_sub_cancel, A023854.P7073705152974914534.a, A023854.P5029670943387420428.a, A022559, A022559.P10554250414511796107.a, A023852, A023852.P8552689552939452037.a, A023987, A023987.P15737227295791123908.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A023819, A023819.P15358664152866393371.a, A023847, A023847.P14275358432901394298.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023854

/-! ## A023854.P16366230191596910215

`A023984(n)-2*A023978(n)`
-/

namespace A023854.P16366230191596910215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023984 n - 2 * A023978 n

end

end A023854.P16366230191596910215

namespace A023854

/-- `A023984(n)-2*A023978(n)` -/
def P16366230191596910215.Spec : Prop :=
  ∀ n, P16366230191596910215.a n = A023854 n

/-- Found by the tactic `unfold_references`. -/
theorem P16366230191596910215.correct : P16366230191596910215.Spec := by
  intro n
  simp only [A023854, Nat.add_sub_cancel, A023854.P16366230191596910215.a, A023854.P5029670943387420428.a, A022559, A022559.P10554250414511796107.a, A023978, A023978.P11474590108139116730.a, A023984, A023984.P15441145881468557615.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023854

/-! ## A023854.P10569567154701876702

`A023816(3*n)`
-/

namespace A023854.P10569567154701876702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 (3 * n)

end

end A023854.P10569567154701876702

namespace A023854

/-- `A023816(3*n)` -/
def P10569567154701876702.Spec : Prop :=
  ∀ n, P10569567154701876702.a n = A023854 n

/-- Found by the tactic `unfold_references`. -/
theorem P10569567154701876702.correct : P10569567154701876702.Spec := by
  intro n
  simp only [A023854, Nat.add_sub_cancel, A023854.P10569567154701876702.a, A023854.P5029670943387420428.a, A022559, A022559.P10554250414511796107.a, A023816, A023816.P10013856517239639057.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023854

/-! ## A023854.P6776202581702496058

`A182921(6*n)`
-/

namespace A023854.P6776202581702496058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182921 (6 * n)

end

end A023854.P6776202581702496058

namespace A023854

/-- `A182921(6*n)` -/
def P6776202581702496058.Spec : Prop :=
  ∀ n, P6776202581702496058.a n = A023854 n

end A023854

/-! ## A023854.P17390785466181735146

`A048621(A008458(n))`
-/

namespace A023854.P17390785466181735146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048621 (A008458 n).toNat

end

end A023854.P17390785466181735146

namespace A023854

/-- `A048621(A008458(n))` -/
def P17390785466181735146.Spec : Prop :=
  ∀ n, P17390785466181735146.a n = A023854 n

end A023854

/-!
# A023855: a(n) = 1*(n) + 2*(n-1) + 3*(n-2) + ... + (n+1-k)*k, where k = floor((n+1)/2).

The programs for A023855, the canonical program `A023855.P4144373727227420915` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023855 has offset 1).

The definition of A023855 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023855.P4144373727227420915

`ogf((1+x+2x^2)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A023855

/-- `ogf((1+x+2x^2)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P4144373727227420915.Spec : Prop :=
  ∀ n, P4144373727227420915.a n = A023855 (n + 1)

theorem P4144373727227420915.correct : P4144373727227420915.Spec := by
  intro n
  simp only [A023855, Nat.add_sub_cancel]

end A023855

/-! ## A023855.P13192670889613281281

`(4*(n+1)^3+15*(n+1)²+14*(n+1)+3-3*(n+2)²*(-1)^(n+1))/48`
-/

namespace A023855.P13192670889613281281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * (n + 1) ^ 3 + 15 * (n + 1) ^ 2 + 14 * (n + 1) + 3 : ℤ) - (3 * (n + 2) ^ 2 : ℤ) * (-1) ^ (n + 1) : ℚ) / 48

end

end A023855.P13192670889613281281

namespace A023855

/-- `(4*(n+1)^3+15*(n+1)²+14*(n+1)+3-3*(n+2)²*(-1)^(n+1))/48` -/
def P13192670889613281281.Spec : Prop :=
  ∀ n, P13192670889613281281.a n = (A023855 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13192670889613281281.correct : P13192670889613281281.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023855, Nat.add_sub_cancel, A023855.P13192670889613281281.a, A023855.P4144373727227420915.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A023855

/-! ## A023855.P14070639748978517277

`∑{#}[ceil((n+1)/2)-1, (#+1)*(n+1-#)]`
-/

namespace A023855.P14070639748978517277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / 2⌉ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1 : ℤ) * ((n + 1 : ℤ) - (k : ℤ))

end

end A023855.P14070639748978517277

namespace A023855

/-- `∑{#}[ceil((n+1)/2)-1, (#+1)*(n+1-#)]` -/
def P14070639748978517277.Spec : Prop :=
  ∀ n, P14070639748978517277.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P11609907048159798117

`(n+1)*∑[char[2*n]]+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A023855.P11609907048159798117
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j) + a (n - 2)

end

end A023855.P11609907048159798117

namespace A023855

/-- `(n+1)*∑[char[2*n]]+a(n-2)` -/
def P11609907048159798117.Spec : Prop :=
  ∀ n, (P11609907048159798117.a n : ℤ) = A023855 (n + 1)

end A023855

/-! ## A023855.P9286395386751343023

`a(n-2)+(n+1)*∑[(n+1)%2]` with `a(0)=1, a(1)=2`
-/

namespace A023855.P9286395386751343023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A023855.P9286395386751343023

namespace A023855

/-- `a(n-2)+(n+1)*∑[(n+1)%2]` -/
def P9286395386751343023.Spec : Prop :=
  ∀ n, (P9286395386751343023.a n : ℤ) = A023855 (n + 1)

end A023855

/-! ## A023855.P15375204183099375363

`∑[(n+1)*∑[1-a(n-1)]-a(n-1)]` with `a(0)=1`
-/

namespace A023855.P15375204183099375363
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023855.P15375204183099375363

namespace A023855

/-- `∑[(n+1)*∑[1-a(n-1)]-a(n-1)]` -/
def P15375204183099375363.Spec : Prop :=
  ∀ n, P15375204183099375363.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P569068568582707957

`A023856(n+1)-A008805(n)`
-/

namespace A023855.P569068568582707957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) - A008805 n

end

end A023855.P569068568582707957

namespace A023855

/-- `A023856(n+1)-A008805(n)` -/
def P569068568582707957.Spec : Prop :=
  ∀ n, P569068568582707957.a n = A023855 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P569068568582707957.correct : P569068568582707957.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023855, Nat.add_sub_cancel, A023855.P569068568582707957.a, A023855.P4144373727227420915.a, A008805, A008805.P1560584299711762519.a, A023856, A023856.P12389198903808040631.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023855

/-! ## A023855.P13373990020170516857

`A006918(or(1, n))+A006918(n)`
-/

namespace A023855.P13373990020170516857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (Nat.lor 1 n) + A006918 n

end

end A023855.P13373990020170516857

namespace A023855

/-- `A006918(or(1, n))+A006918(n)` -/
def P13373990020170516857.Spec : Prop :=
  ∀ n, P13373990020170516857.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P5714358239263871488

`A006918(n)+∑[A027656(n)²]`
-/

namespace A023855.P5714358239263871488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023855.P5714358239263871488

namespace A023855

/-- `A006918(n)+∑[A027656(n)²]` -/
def P5714358239263871488.Spec : Prop :=
  ∀ n, P5714358239263871488.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P15957294843956335012

`A093005(n+1)+∑[A245288(n)]`
-/

namespace A023855.P15957294843956335012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245288 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093005 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023855.P15957294843956335012

namespace A023855

/-- `A093005(n+1)+∑[A245288(n)]` -/
def P15957294843956335012.Spec : Prop :=
  ∀ n, P15957294843956335012.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P2823654161693246405

`A023856(n+1)-∑[A027656(n)]`
-/

namespace A023855.P2823654161693246405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023855.P2823654161693246405

namespace A023855

/-- `A023856(n+1)-∑[A027656(n)]` -/
def P2823654161693246405.Spec : Prop :=
  ∀ n, P2823654161693246405.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P4242387332511256891

`A023867(n+1)-A023866(n+1)`
-/

namespace A023855.P4242387332511256891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023867 (n + 1) - A023866 (n + 1)

end

end A023855.P4242387332511256891

namespace A023855

/-- `A023867(n+1)-A023866(n+1)` -/
def P4242387332511256891.Spec : Prop :=
  ∀ n, P4242387332511256891.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P12376924164434023565

`A024862(n+2)-A023856(n+1)`
-/

namespace A023855.P12376924164434023565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024862 (n + 2) - A023856 (n + 1)

end

end A023855.P12376924164434023565

namespace A023855

/-- `A024862(n+2)-A023856(n+1)` -/
def P12376924164434023565.Spec : Prop :=
  ∀ n, P12376924164434023565.a n = A023855 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12376924164434023565.correct : P12376924164434023565.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023855, Nat.add_sub_cancel, A023855.P12376924164434023565.a, A023855.P4144373727227420915.a, A023856, A023856.P12389198903808040631.a, A024862, A024862.P17473357783353871558.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 2, 3] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023855

/-! ## A023855.P6211357644556539602

`A023857(n+1)-2*A008805(n)`
-/

namespace A023855.P6211357644556539602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023857 (n + 1) - 2 * A008805 n

end

end A023855.P6211357644556539602

namespace A023855

/-- `A023857(n+1)-2*A008805(n)` -/
def P6211357644556539602.Spec : Prop :=
  ∀ n, P6211357644556539602.a n = A023855 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6211357644556539602.correct : P6211357644556539602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023855, Nat.add_sub_cancel, A023855.P6211357644556539602.a, A023855.P4144373727227420915.a, A008805, A008805.P1560584299711762519.a, A023857, A023857.P15771684442194399705.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023855

/-! ## A023855.P16228136862444366367

`A023857(n+1)-∑[2*A027656(n)]`
-/

namespace A023855.P16228136862444366367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023857 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023855.P16228136862444366367

namespace A023855

/-- `A023857(n+1)-∑[2*A027656(n)]` -/
def P16228136862444366367.Spec : Prop :=
  ∀ n, P16228136862444366367.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P16419757996776133455

`2*A023856(n+1)-A023857(n+1)`
-/

namespace A023855.P16419757996776133455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023856 (n + 1) - A023857 (n + 1)

end

end A023855.P16419757996776133455

namespace A023855

/-- `2*A023856(n+1)-A023857(n+1)` -/
def P16419757996776133455.Spec : Prop :=
  ∀ n, P16419757996776133455.a n = A023855 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16419757996776133455.correct : P16419757996776133455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023855, Nat.add_sub_cancel, A023855.P16419757996776133455.a, A023855.P4144373727227420915.a, A023856, A023856.P12389198903808040631.a, A023857, A023857.P15771684442194399705.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023855

/-! ## A023855.P3740937504998437556

`2*A213850(n+1)-∑[A049778(n+1)]`
-/

namespace A023855.P3740937504998437556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049778 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213850 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023855.P3740937504998437556

namespace A023855

/-- `2*A213850(n+1)-∑[A049778(n+1)]` -/
def P3740937504998437556.Spec : Prop :=
  ∀ n, P3740937504998437556.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P7327350735192897284

`A023857(n+1)-2*A000217(A008619(n))`
-/

namespace A023855.P7327350735192897284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023857 (n + 1) - 2 * A000217 (A008619 n).toNat

end

end A023855.P7327350735192897284

namespace A023855

/-- `A023857(n+1)-2*A000217(A008619(n))` -/
def P7327350735192897284.Spec : Prop :=
  ∀ n, P7327350735192897284.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P16935588502853772601

`A023856(n+1)+A000292(n+1)-A049779(n+2)`
-/

namespace A023855.P16935588502853772601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) + A000292 (n + 1) - A049779 (n + 2)

end

end A023855.P16935588502853772601

namespace A023855

/-- `A023856(n+1)+A000292(n+1)-A049779(n+2)` -/
def P16935588502853772601.Spec : Prop :=
  ∀ n, P16935588502853772601.a n = A023855 (n + 1)

end A023855

/-! ## A023855.P14354728220356608760

`A295287(n+2)+A295286(n+2)`
-/

namespace A023855.P14354728220356608760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295287 (n + 2) + A295286 (n + 2)

end

end A023855.P14354728220356608760

namespace A023855

/-- `A295287(n+2)+A295286(n+2)` -/
def P14354728220356608760.Spec : Prop :=
  ∀ n, P14354728220356608760.a n = A023855 (n + 1)

end A023855

/-!
# A023856: a(n) = 1*(n+1-1) + 2*(n+1-2) + ... + k*(n+1-k), where k = floor((n+1)/2).

The programs for A023856, the canonical program `A023856.P12389198903808040631` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023856 has offset 1).

The definition of A023856 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023856.P12389198903808040631

`ogf((2+x+x^2)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A023856

/-- `ogf((2+x+x^2)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P12389198903808040631.Spec : Prop :=
  ∀ n, P12389198903808040631.a n = A023856 (n + 1)

theorem P12389198903808040631.correct : P12389198903808040631.Spec := by
  intro n
  simp only [A023856, Nat.add_sub_cancel]

end A023856

/-! ## A023856.P15128792986930131944

`(n+3)*(4*(n+1)²+13*(n+1)+6-3*(n+3)*(-1)^(n+1))/48`
-/

namespace A023856.P15128792986930131944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℤ) * ((4 * (n + 1) ^ 2 + 13 * (n + 1) + 6 : ℤ) - (3 * (n + 3) : ℤ) * (-1) ^ (n + 1)) : ℚ) / 48

end

end A023856.P15128792986930131944

namespace A023856

/-- `(n+3)*(4*(n+1)²+13*(n+1)+6-3*(n+3)*(-1)^(n+1))/48` -/
def P15128792986930131944.Spec : Prop :=
  ∀ n, P15128792986930131944.a n = (A023856 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15128792986930131944.correct : P15128792986930131944.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023856, Nat.add_sub_cancel, A023856.P15128792986930131944.a, A023856.P12389198903808040631.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A023856

/-! ## A023856.P5279271328139236372

`a(n-2)+(n+2)*round((n+1)/2)` with `a(0)=2, a(1)=3`
-/

namespace A023856.P5279271328139236372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 2) + (n + 2 : ℤ) * SequenceMachineLib.roundAway ((n + 1 : ℚ) / 2)

end

end A023856.P5279271328139236372

namespace A023856

/-- `a(n-2)+(n+2)*round((n+1)/2)` -/
def P5279271328139236372.Spec : Prop :=
  ∀ n, P5279271328139236372.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P3265308901543736391

`∑[record[or(2, n)]+a(n-2)]-a(n-1)` with `a(0)=2, a(1)=3`
-/

namespace A023856.P3265308901543736391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A023856.P3265308901543736391

namespace A023856

/-- `∑[record[or(2, n)]+a(n-2)]-a(n-1)` -/
def P3265308901543736391.Spec : Prop :=
  ∀ n, P3265308901543736391.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P13507178198547757672

`∑[∑[∑[2-xor(1, a(n-1))]]]-a(n-1)` with `a(0)=2`
-/

namespace A023856.P13507178198547757672
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f3 =>
  2 - Int.xor 1 (f3 (n - 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A023856.P13507178198547757672

namespace A023856

/-- `∑[∑[∑[2-xor(1, a(n-1))]]]-a(n-1)` -/
def P13507178198547757672.Spec : Prop :=
  ∀ n, P13507178198547757672.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P13160629206259606287

`∑[(n+2)*∑[∑[(-1)^n]]]-a(n-1)` with `a(0)=2`
-/

namespace A023856.P13160629206259606287
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A023856.P13160629206259606287

namespace A023856

/-- `∑[(n+2)*∑[∑[(-1)^n]]]-a(n-1)` -/
def P13160629206259606287.Spec : Prop :=
  ∀ n, P13160629206259606287.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P10816059438114030238

`∑[∑[A014682(n+1)]-a(n-1)]` with `a(0)=2`
-/

namespace A023856.P10816059438114030238
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023856.P10816059438114030238

namespace A023856

/-- `∑[∑[A014682(n+1)]-a(n-1)]` -/
def P10816059438114030238.Spec : Prop :=
  ∀ n, P10816059438114030238.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P15147255720851050057

`A023855(n+1)+A008805(n)`
-/

namespace A023856.P15147255720851050057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023855 (n + 1) + A008805 n

end

end A023856.P15147255720851050057

namespace A023856

/-- `A023855(n+1)+A008805(n)` -/
def P15147255720851050057.Spec : Prop :=
  ∀ n, P15147255720851050057.a n = A023856 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15147255720851050057.correct : P15147255720851050057.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023856, Nat.add_sub_cancel, A023856.P15147255720851050057.a, A023856.P12389198903808040631.a, A008805, A008805.P1560584299711762519.a, A023855, A023855.P4144373727227420915.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023856

/-! ## A023856.P291572267106233718

`A023857(n+1)-A008805(n)`
-/

namespace A023856.P291572267106233718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023857 (n + 1) - A008805 n

end

end A023856.P291572267106233718

namespace A023856

/-- `A023857(n+1)-A008805(n)` -/
def P291572267106233718.Spec : Prop :=
  ∀ n, P291572267106233718.a n = A023856 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P291572267106233718.correct : P291572267106233718.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023856, Nat.add_sub_cancel, A023856.P291572267106233718.a, A023856.P12389198903808040631.a, A008805, A008805.P1560584299711762519.a, A023857, A023857.P15771684442194399705.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023856

/-! ## A023856.P1491272541136057200

`A006918(n)+2*A058187(n)`
-/

namespace A023856.P1491272541136057200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n + 2 * A058187 n

end

end A023856.P1491272541136057200

namespace A023856

/-- `A006918(n)+2*A058187(n)` -/
def P1491272541136057200.Spec : Prop :=
  ∀ n, P1491272541136057200.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P7011896319569930508

`∑[A008805(n)+A027656(n)²]`
-/

namespace A023856.P7011896319569930508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 n + A027656 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023856.P7011896319569930508

namespace A023856

/-- `∑[A008805(n)+A027656(n)²]` -/
def P7011896319569930508.Spec : Prop :=
  ∀ n, P7011896319569930508.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P15348485047993651235

`A023857(n+1)-∑[A027656(n)]`
-/

namespace A023856.P15348485047993651235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023857 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023856.P15348485047993651235

namespace A023856

/-- `A023857(n+1)-∑[A027656(n)]` -/
def P15348485047993651235.Spec : Prop :=
  ∀ n, P15348485047993651235.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P13894508541066174251

`A024862(n+2)-A023855(n+1)`
-/

namespace A023856.P13894508541066174251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024862 (n + 2) - A023855 (n + 1)

end

end A023856.P13894508541066174251

namespace A023856

/-- `A024862(n+2)-A023855(n+1)` -/
def P13894508541066174251.Spec : Prop :=
  ∀ n, P13894508541066174251.a n = A023856 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13894508541066174251.correct : P13894508541066174251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023856, Nat.add_sub_cancel, A023856.P13894508541066174251.a, A023856.P12389198903808040631.a, A023855, A023855.P4144373727227420915.a, A024862, A024862.P17473357783353871558.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 2, 3] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023856

/-! ## A023856.P6208478173021282491

`A024864(n+2)-A024863(n+2)`
-/

namespace A023856.P6208478173021282491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024864 (n + 2) - A024863 (n + 2)

end

end A023856.P6208478173021282491

namespace A023856

/-- `A024864(n+2)-A024863(n+2)` -/
def P6208478173021282491.Spec : Prop :=
  ∀ n, P6208478173021282491.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P13226760751001724858

`A024854(n+2)-2*A008805(n)`
-/

namespace A023856.P13226760751001724858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024854 (n + 2) - 2 * A008805 n

end

end A023856.P13226760751001724858

namespace A023856

/-- `A024854(n+2)-2*A008805(n)` -/
def P13226760751001724858.Spec : Prop :=
  ∀ n, P13226760751001724858.a n = A023856 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13226760751001724858.correct : P13226760751001724858.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023856, Nat.add_sub_cancel, A023856.P13226760751001724858.a, A023856.P12389198903808040631.a, A008805, A008805.P1560584299711762519.a, A024854, A024854.P16240155988284252766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [4, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023856

/-! ## A023856.P8491920937856371163

`2*A023857(n+1)-A024854(n+2)`
-/

namespace A023856.P8491920937856371163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023857 (n + 1) - A024854 (n + 2)

end

end A023856.P8491920937856371163

namespace A023856

/-- `2*A023857(n+1)-A024854(n+2)` -/
def P8491920937856371163.Spec : Prop :=
  ∀ n, P8491920937856371163.a n = A023856 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8491920937856371163.correct : P8491920937856371163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023856, Nat.add_sub_cancel, A023856.P8491920937856371163.a, A023856.P12389198903808040631.a, A023857, A023857.P15771684442194399705.a, A024854, A024854.P16240155988284252766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [4, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023856

/-! ## A023856.P2155876586125760828

`A023857(n+1)-A000217(A008619(n))`
-/

namespace A023856.P2155876586125760828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023857 (n + 1) - A000217 (A008619 n).toNat

end

end A023856.P2155876586125760828

namespace A023856

/-- `A023857(n+1)-A000217(A008619(n))` -/
def P2155876586125760828.Spec : Prop :=
  ∀ n, P2155876586125760828.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P5448599455915555346

`A023855(n+1)+A024854(n+2)-A023857(n+1)`
-/

namespace A023856.P5448599455915555346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023855 (n + 1) + (A024854 (n + 2) - A023857 (n + 1))

end

end A023856.P5448599455915555346

namespace A023856

/-- `A023855(n+1)+A024854(n+2)-A023857(n+1)` -/
def P5448599455915555346.Spec : Prop :=
  ∀ n, P5448599455915555346.a n = A023856 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5448599455915555346.correct : P5448599455915555346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023856, Nat.add_sub_cancel, A023856.P5448599455915555346.a, A023856.P12389198903808040631.a, A023855, A023855.P4144373727227420915.a, A023857, A023857.P15771684442194399705.a, A024854, A024854.P16240155988284252766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [4, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023856

/-! ## A023856.P1538001606604102733

`A000292(n+1)+A023857(n+1)-A049779(n+2)`
-/

namespace A023856.P1538001606604102733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1) + (A023857 (n + 1) - A049779 (n + 2))

end

end A023856.P1538001606604102733

namespace A023856

/-- `A000292(n+1)+A023857(n+1)-A049779(n+2)` -/
def P1538001606604102733.Spec : Prop :=
  ∀ n, P1538001606604102733.a n = A023856 (n + 1)

end A023856

/-! ## A023856.P14756974256118124607

`A000292(n+2)-A023855(n+2)`
-/

namespace A023856.P14756974256118124607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 2) - A023855 (n + 2)

end

end A023856.P14756974256118124607

namespace A023856

/-- `A000292(n+2)-A023855(n+2)` -/
def P14756974256118124607.Spec : Prop :=
  ∀ n, P14756974256118124607.a n = A023856 (n + 1)

end A023856

/-!
# A023857: a(n) = 1*(n+3-1) + 2*(n+3-2) + .... + k*(n+3-k), where k=floor((n+1)/2).

The programs for A023857, the canonical program `A023857.P15771684442194399705` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023857 has offset 1).

The definition of A023857 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023857.P15771684442194399705

`ogf((3+x)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A023857

/-- `ogf((3+x)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P15771684442194399705.Spec : Prop :=
  ∀ n, P15771684442194399705.a n = A023857 (n + 1)

theorem P15771684442194399705.correct : P15771684442194399705.Spec := by
  intro n
  simp only [A023857, Nat.add_sub_cancel]

end A023857

/-! ## A023857.P16123381170653485792

`∑[∑[∑[∑[(-1)^n*(n+1)*(n+3)]]]]`
-/

namespace A023857.P16123381170653485792
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (n + 1 : ℤ) * (n + 3 : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023857.P16123381170653485792

namespace A023857

/-- `∑[∑[∑[∑[(-1)^n*(n+1)*(n+3)]]]]` -/
def P16123381170653485792.Spec : Prop :=
  ∀ n, P16123381170653485792.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P8737742515851393852

`∑[(n+3)*(floor(n/2)+1)]-a(n-1)` with `a(0)=3`
-/

namespace A023857.P8737742515851393852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * (⌊(n : ℚ) / 2⌋ + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A023857.P8737742515851393852

namespace A023857

/-- `∑[(n+3)*(floor(n/2)+1)]-a(n-1)` -/
def P8737742515851393852.Spec : Prop :=
  ∀ n, P8737742515851393852.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P7105882797276556439

`A024305(n+1)-∑[1+floor(n/2)]`
-/

namespace A023857.P7105882797276556439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024305 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023857.P7105882797276556439

namespace A023857

/-- `A024305(n+1)-∑[1+floor(n/2)]` -/
def P7105882797276556439.Spec : Prop :=
  ∀ n, P7105882797276556439.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P4861124110374740333

`A023856(n+1)+C(floor(n/2)+2, 2)`
-/

namespace A023857.P4861124110374740333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) + (Nat.choose (⌊(n : ℚ) / 2⌋ + 2).toNat 2 : ℤ)

end

end A023857.P4861124110374740333

namespace A023857

/-- `A023856(n+1)+C(floor(n/2)+2, 2)` -/
def P4861124110374740333.Spec : Prop :=
  ∀ n, P4861124110374740333.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P7714308061432626381

`A024854(n+2)-C(floor(n/2)+2, 2)`
-/

namespace A023857.P7714308061432626381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024854 (n + 2) - (Nat.choose (⌊(n : ℚ) / 2⌋ + 2).toNat 2 : ℤ)

end

end A023857.P7714308061432626381

namespace A023857

/-- `A024854(n+2)-C(floor(n/2)+2, 2)` -/
def P7714308061432626381.Spec : Prop :=
  ∀ n, P7714308061432626381.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P527520079518963399

`A023856(n+1)+A008805(n)`
-/

namespace A023857.P527520079518963399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) + A008805 n

end

end A023857.P527520079518963399

namespace A023857

/-- `A023856(n+1)+A008805(n)` -/
def P527520079518963399.Spec : Prop :=
  ∀ n, P527520079518963399.a n = A023857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P527520079518963399.correct : P527520079518963399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023857, Nat.add_sub_cancel, A023857.P527520079518963399.a, A023857.P15771684442194399705.a, A008805, A008805.P1560584299711762519.a, A023856, A023856.P12389198903808040631.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023857

/-! ## A023857.P269304164298828555

`A024854(n+2)-A008805(n)`
-/

namespace A023857.P269304164298828555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024854 (n + 2) - A008805 n

end

end A023857.P269304164298828555

namespace A023857

/-- `A024854(n+2)-A008805(n)` -/
def P269304164298828555.Spec : Prop :=
  ∀ n, P269304164298828555.a n = A023857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P269304164298828555.correct : P269304164298828555.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023857, Nat.add_sub_cancel, A023857.P269304164298828555.a, A023857.P15771684442194399705.a, A008805, A008805.P1560584299711762519.a, A024854, A024854.P16240155988284252766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [4, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023857

/-! ## A023857.P10255292279285085760

`A023856(n+1)+∑[A027656(n)]`
-/

namespace A023857.P10255292279285085760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023857.P10255292279285085760

namespace A023857

/-- `A023856(n+1)+∑[A027656(n)]` -/
def P10255292279285085760.Spec : Prop :=
  ∀ n, P10255292279285085760.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P16892903780523552735

`A024854(n+2)-∑[A027656(n)]`
-/

namespace A023857.P16892903780523552735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024854 (n + 2) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023857.P16892903780523552735

namespace A023857

/-- `A024854(n+2)-∑[A027656(n)]` -/
def P16892903780523552735.Spec : Prop :=
  ∀ n, P16892903780523552735.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P6976643142855520472

`A023855(n+1)+2*A008805(n)`
-/

namespace A023857.P6976643142855520472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023855 (n + 1) + 2 * A008805 n

end

end A023857.P6976643142855520472

namespace A023857

/-- `A023855(n+1)+2*A008805(n)` -/
def P6976643142855520472.Spec : Prop :=
  ∀ n, P6976643142855520472.a n = A023857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6976643142855520472.correct : P6976643142855520472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023857, Nat.add_sub_cancel, A023857.P6976643142855520472.a, A023857.P15771684442194399705.a, A008805, A008805.P1560584299711762519.a, A023855, A023855.P4144373727227420915.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023857

/-! ## A023857.P1015964885550518210

`2*A023856(n+1)-A023855(n+1)`
-/

namespace A023857.P1015964885550518210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023856 (n + 1) - A023855 (n + 1)

end

end A023857.P1015964885550518210

namespace A023857

/-- `2*A023856(n+1)-A023855(n+1)` -/
def P1015964885550518210.Spec : Prop :=
  ∀ n, P1015964885550518210.a n = A023857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1015964885550518210.correct : P1015964885550518210.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023857, Nat.add_sub_cancel, A023857.P1015964885550518210.a, A023857.P15771684442194399705.a, A023855, A023855.P4144373727227420915.a, A023856, A023856.P12389198903808040631.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023857

/-! ## A023857.P12286502842976381052

`(A024854(n+2)+A023856(n+1))/2`
-/

namespace A023857.P12286502842976381052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024854 (n + 2) + A023856 (n + 1) : ℚ) / 2

end

end A023857.P12286502842976381052

namespace A023857

/-- `(A024854(n+2)+A023856(n+1))/2` -/
def P12286502842976381052.Spec : Prop :=
  ∀ n, P12286502842976381052.a n = (A023857 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12286502842976381052.correct : P12286502842976381052.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023857, Nat.add_sub_cancel, A023857.P12286502842976381052.a, A023857.P15771684442194399705.a, A023856, A023856.P12389198903808040631.a, A024854, A024854.P16240155988284252766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [4, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023857

/-! ## A023857.P5412881756289954466

`A023856(n+1)+A049779(n+2)-A000292(n+1)`
-/

namespace A023857.P5412881756289954466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) + (A049779 (n + 2) - A000292 (n + 1))

end

end A023857.P5412881756289954466

namespace A023857

/-- `A023856(n+1)+A049779(n+2)-A000292(n+1)` -/
def P5412881756289954466.Spec : Prop :=
  ∀ n, P5412881756289954466.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P15413021145453021571

`A000292(n+1)+A024854(n+2)-A049779(n+2)`
-/

namespace A023857.P15413021145453021571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1) + (A024854 (n + 2) - A049779 (n + 2))

end

end A023857.P15413021145453021571

namespace A023857

/-- `A000292(n+1)+A024854(n+2)-A049779(n+2)` -/
def P15413021145453021571.Spec : Prop :=
  ∀ n, P15413021145453021571.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P18397262868502631670

`A006918(n+1)+2*A058187(n)`
-/

namespace A023857.P18397262868502631670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (n + 1) + 2 * A058187 n

end

end A023857.P18397262868502631670

namespace A023857

/-- `A006918(n+1)+2*A058187(n)` -/
def P18397262868502631670.Spec : Prop :=
  ∀ n, P18397262868502631670.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P2723655169840833974

`∪[A023856(2*(n+1)), A285998(2*(n+1))]`
-/

namespace A023857.P2723655169840833974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285998 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023857.P2723655169840833974

namespace A023857

/-- `∪[A023856(2*(n+1)), A285998(2*(n+1))]` -/
def P2723655169840833974.Spec : Prop :=
  ∀ n, (P2723655169840833974.a n : ℤ) = A023857 (n + 1)

end A023857

/-! ## A023857.P6896224153655405983

`A002623(n+1)+A058187(n)-A058187(n+1)`
-/

namespace A023857.P6896224153655405983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 (n + 1) + (A058187 n - A058187 (n + 1))

end

end A023857.P6896224153655405983

namespace A023857

/-- `A002623(n+1)+A058187(n)-A058187(n+1)` -/
def P6896224153655405983.Spec : Prop :=
  ∀ n, P6896224153655405983.a n = A023857 (n + 1)

end A023857

/-! ## A023857.P4839002579067852624

`A023856(n+1)+A024305(n+2)-A024854(n+3)`
-/

namespace A023857.P4839002579067852624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) + (A024305 (n + 2) - A024854 (n + 3))

end

end A023857.P4839002579067852624

namespace A023857

/-- `A023856(n+1)+A024305(n+2)-A024854(n+3)` -/
def P4839002579067852624.Spec : Prop :=
  ∀ n, P4839002579067852624.a n = A023857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4839002579067852624.correct : P4839002579067852624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023857, Nat.add_sub_cancel, A023857.P4839002579067852624.a, A023857.P15771684442194399705.a, A023856, A023856.P12389198903808040631.a, A024305, A024305.P10787662689341556979.a, A024854, A024854.P16240155988284252766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega, show m + 10 - 2 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 2, -1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023857

/-! ## A023857.P16338795383561622850

`A024854(n+2)+A024854(n+3)-A024305(n+2)`
-/

namespace A023857.P16338795383561622850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024854 (n + 2) + (A024854 (n + 3) - A024305 (n + 2))

end

end A023857.P16338795383561622850

namespace A023857

/-- `A024854(n+2)+A024854(n+3)-A024305(n+2)` -/
def P16338795383561622850.Spec : Prop :=
  ∀ n, P16338795383561622850.a n = A023857 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16338795383561622850.correct : P16338795383561622850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023857, Nat.add_sub_cancel, A023857.P16338795383561622850.a, A023857.P15771684442194399705.a, A024305, A024305.P10787662689341556979.a, A024854, A024854.P16240155988284252766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega, show m + 10 - 2 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 2, -1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [4, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023857

/-!
# A023858: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k = floor((n+1)/2), t = A023531.

The programs for A023858, there is no canonical definition to state claims against.
-/

/-! ## A023858.P14772074044062663973

`A008805(n)-A023859(n+1)`
-/

namespace A023858.P14772074044062663973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 n - A023859 (n + 1)

end

end A023858.P14772074044062663973

/-! ## A023858.P9022745263076056102

`∑[A027656(n)]-A023859(n+1)`
-/

namespace A023858.P9022745263076056102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A023859 (n + 1)

end

end A023858.P9022745263076056102

/-! ## A023858.P1541760195218816829

`A000217(∑[∑[(-1)^n]])-A023859(n+1)`
-/

namespace A023858.P1541760195218816829
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A023859 (n + 1)

end

end A023858.P1541760195218816829

/-! ## A023858.P5785823223423974977

`A023856(n+1)-(A023859(n+1)+A023855(n+1))`
-/

namespace A023858.P5785823223423974977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) - (A023859 (n + 1) + A023855 (n + 1))

end

end A023858.P5785823223423974977

/-! ## A023858.P721399302752634688

`Δ[A006918(n)]-A023859(n+1)`
-/

namespace A023858.P721399302752634688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A023859 (n + 1)

end

end A023858.P721399302752634688

/-!
# A023859: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2), and t = A023532.

The programs for A023859, there is no canonical definition to state claims against.
-/

/-! ## A023859.P8388522883672155628

`A008805(n)-A023858(n+1)`
-/

namespace A023859.P8388522883672155628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 n - A023858 (n + 1)

end

end A023859.P8388522883672155628

/-! ## A023859.P11225784247209556224

`∑[A027656(n)]-A023858(n+1)`
-/

namespace A023859.P11225784247209556224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A023858 (n + 1)

end

end A023859.P11225784247209556224

/-! ## A023859.P8700849182291854942

`C(A008619(n)+1, 2)-A023858(n+1)`
-/

namespace A023859.P8700849182291854942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A008619 n + 1).toNat 2 : ℤ) - A023858 (n + 1)

end

end A023859.P8700849182291854942

/-! ## A023859.P2706507520795880124

`A000217(floor(n/2)+1)-A023858(n+1)`
-/

namespace A023859.P2706507520795880124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (⌊(n : ℚ) / 2⌋ + 1).toNat - A023858 (n + 1)

end

end A023859.P2706507520795880124

/-! ## A023859.P2322310335159179876

`∑[∑[A001057(n+1)]]-A023858(n+1)`
-/

namespace A023859.P2322310335159179876
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A023858 (n + 1)

end

end A023859.P2322310335159179876

/-!
# A023860: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2), t = A000045 (Fibonacci numbers).

The programs for A023860, the canonical program `A023860.P8444578760860381817` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023860 has offset 1).

The definition of A023860 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 476 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023860.P8444578760860381817

`∑[A129361(n)]-A014286(A110654(n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023860

/-- `∑[A129361(n)]-A014286(A110654(n))` -/
def P8444578760860381817.Spec : Prop :=
  ∀ n, P8444578760860381817.a n = A023860 (n + 1)

theorem P8444578760860381817.correct : P8444578760860381817.Spec := by
  intro n
  simp only [A023860, Nat.add_sub_cancel]

end A023860

/-! ## A023860.P18195271147563486742

`round(A023864(n+1)/ϕ)`
-/

namespace A023860.P18195271147563486742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A023864 (n + 1) : ℝ) / Real.goldenRatio)

end

end A023860.P18195271147563486742

namespace A023860

/-- `round(A023864(n+1)/ϕ)` -/
def P18195271147563486742.Spec : Prop :=
  ∀ n, P18195271147563486742.a n = A023860 (n + 1)

end A023860

/-! ## A023860.P12399876249615708836

`A024309(1+n)-A129361(n)`
-/

namespace A023860.P12399876249615708836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024309 (1 + n) - A129361 n

end

end A023860.P12399876249615708836

namespace A023860

/-- `A024309(1+n)-A129361(n)` -/
def P12399876249615708836.Spec : Prop :=
  ∀ n, P12399876249615708836.a n = A023860 (n + 1)

end A023860

/-! ## A023860.P13898653258804318868

`A024861(n+2)-A023864(n+1)`
-/

namespace A023860.P13898653258804318868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024861 (n + 2) - A023864 (n + 1)

end

end A023860.P13898653258804318868

namespace A023860

/-- `A024861(n+2)-A023864(n+1)` -/
def P13898653258804318868.Spec : Prop :=
  ∀ n, P13898653258804318868.a n = A023860 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13898653258804318868.correct : P13898653258804318868.Spec := by
  intro n
  simp only [A023860, Nat.add_sub_cancel, A023860.P13898653258804318868.a, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A014286, A014286.P3857901398610574397.a, A023864, A023864.P1322139053120086111.a, A024861, A024861.P6522082039831877776.a, A110654, A110654.P360289776162656549.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023860

/-! ## A023860.P10593903020955863903

`A024313(n+1)-2*A129361(n)`
-/

namespace A023860.P10593903020955863903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024313 (n + 1) - 2 * A129361 n

end

end A023860.P10593903020955863903

namespace A023860

/-- `A024313(n+1)-2*A129361(n)` -/
def P10593903020955863903.Spec : Prop :=
  ∀ n, P10593903020955863903.a n = A023860 (n + 1)

end A023860

/-! ## A023860.P11409723758070394659

`2*A024309(n+1)-A024313(n+1)`
-/

namespace A023860.P11409723758070394659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A024309 (n + 1) - A024313 (n + 1)

end

end A023860.P11409723758070394659

namespace A023860

/-- `2*A024309(n+1)-A024313(n+1)` -/
def P11409723758070394659.Spec : Prop :=
  ∀ n, P11409723758070394659.a n = A023860 (n + 1)

end A023860

/-! ## A023860.P10877785804890182360

`A023864(n+1)+A023864(n+1)-A023861(n+1)`
-/

namespace A023860.P10877785804890182360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023864 (n + 1) + (A023864 (n + 1) - A023861 (n + 1))

end

end A023860.P10877785804890182360

namespace A023860

/-- `A023864(n+1)+A023864(n+1)-A023861(n+1)` -/
def P10877785804890182360.Spec : Prop :=
  ∀ n, P10877785804890182360.a n = A023860 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10877785804890182360.correct : P10877785804890182360.Spec := by
  intro n
  simp only [A023860, Nat.add_sub_cancel, A023860.P10877785804890182360.a, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A014286, A014286.P3857901398610574397.a, A023861, A023861.P14188661982875319503.a, A023864, A023864.P1322139053120086111.a, A110654, A110654.P360289776162656549.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023860

/-! ## A023860.P11030576411772147136

`A024858(n+2)-A024861(n+2)`
-/

namespace A023860.P11030576411772147136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024858 (n + 2) - A024861 (n + 2)

end

end A023860.P11030576411772147136

namespace A023860

/-- `A024858(n+2)-A024861(n+2)` -/
def P11030576411772147136.Spec : Prop :=
  ∀ n, P11030576411772147136.a n = A023860 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11030576411772147136.correct : P11030576411772147136.Spec := by
  intro n
  simp only [A023860, Nat.add_sub_cancel, A023860.P11030576411772147136.a, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A014286, A014286.P3857901398610574397.a, A024858, A024858.P7566223629686683624.a, A024861, A024861.P6522082039831877776.a, A110654, A110654.P360289776162656549.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, A023864, A023864.P1322139053120086111.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023860

/-! ## A023860.P5065866651889016121

`2*A023864(n+1)-A023861(n+1)`
-/

namespace A023860.P5065866651889016121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023864 (n + 1) - A023861 (n + 1)

end

end A023860.P5065866651889016121

namespace A023860

/-- `2*A023864(n+1)-A023861(n+1)` -/
def P5065866651889016121.Spec : Prop :=
  ∀ n, P5065866651889016121.a n = A023860 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5065866651889016121.correct : P5065866651889016121.Spec := by
  intro n
  simp only [A023860, Nat.add_sub_cancel, A023860.P5065866651889016121.a, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A014286, A014286.P3857901398610574397.a, A023861, A023861.P14188661982875319503.a, A023864, A023864.P1322139053120086111.a, A110654, A110654.P360289776162656549.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023860

/-! ## A023860.P3426423283893967637

`A024309(n+1)-A094585(A099392(n+1))`
-/

namespace A023860.P3426423283893967637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024309 (n + 1) - A094585 (A099392 (n + 1)).toNat

end

end A023860.P3426423283893967637

namespace A023860

/-- `A024309(n+1)-A094585(A099392(n+1))` -/
def P3426423283893967637.Spec : Prop :=
  ∀ n, P3426423283893967637.a n = A023860 (n + 1)

end A023860

/-! ## A023860.P5952445291789101220

`A213576(A080827(n+1))`
-/

namespace A023860.P5952445291789101220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213576 (A080827 (n + 1)).toNat

end

end A023860.P5952445291789101220

namespace A023860

/-- `A213576(A080827(n+1))` -/
def P5952445291789101220.Spec : Prop :=
  ∀ n, P5952445291789101220.a n = A023860 (n + 1)

end A023860

/-! ## A023860.P10111462718254130244

`A024309(n+1)-A204922(A080827(n+1))`
-/

namespace A023860.P10111462718254130244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024309 (n + 1) - A204922 (A080827 (n + 1)).toNat

end

end A023860.P10111462718254130244

namespace A023860

/-- `A024309(n+1)-A204922(A080827(n+1))` -/
def P10111462718254130244.Spec : Prop :=
  ∀ n, P10111462718254130244.a n = A023860 (n + 1)

end A023860

/-!
# A023861: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2) and t = A000032 (Lucas numbers).

The programs for A023861, the canonical program `A023861.P14188661982875319503` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023861 has offset 1).

The definition of A023861 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023861.P6011519409654266088

`ogf((1+2x+4x^2-2x^3-x^4+3x^5)/(1-x-3x^2+2x^3+x^4+x^5+3x^6-2x^7-x^8-x^9-x^10))`
-/

namespace A023861.P6011519409654266088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 4, -2, -1, 3] [1, -1, -3, 2, 1, 1, 3, -2, -1, -1, -1] n

end

end A023861.P6011519409654266088

namespace A023861

/-- `ogf((1+2x+4x^2-2x^3-x^4+3x^5)/(1-x-3x^2+2x^3+x^4+x^5+3x^6-2x^7-x^8-x^9-x^10))` -/
def P6011519409654266088.Spec : Prop :=
  ∀ n, P6011519409654266088.a n = A023861 (n + 1)

end A023861

/-! ## A023861.P15935226742847086697

`round((3-ϕ)*A023864(n+1))`
-/

namespace A023861.P15935226742847086697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 - Real.goldenRatio) * (A023864 (n + 1) : ℝ))

end

end A023861.P15935226742847086697

namespace A023861

/-- `round((3-ϕ)*A023864(n+1))` -/
def P15935226742847086697.Spec : Prop :=
  ∀ n, P15935226742847086697.a n = A023861 (n + 1)

end A023861

/-! ## A023861.P14188661982875319503

`A023864(n+1)+A023864(n+1)-A023860(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023861

/-- `A023864(n+1)+A023864(n+1)-A023860(n+1)` -/
def P14188661982875319503.Spec : Prop :=
  ∀ n, P14188661982875319503.a n = A023861 (n + 1)

theorem P14188661982875319503.correct : P14188661982875319503.Spec := by
  intro n
  simp only [A023861, Nat.add_sub_cancel]

end A023861

/-! ## A023861.P17142027256141033487

`2*A023864(n+1)-A023860(n+1)`
-/

namespace A023861.P17142027256141033487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023864 (n + 1) - A023860 (n + 1)

end

end A023861.P17142027256141033487

namespace A023861

/-- `2*A023864(n+1)-A023860(n+1)` -/
def P17142027256141033487.Spec : Prop :=
  ∀ n, P17142027256141033487.a n = A023861 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17142027256141033487.correct : P17142027256141033487.Spec := by
  intro n
  simp only [A023861, Nat.add_sub_cancel, A023861.P17142027256141033487.a, A023861.P14188661982875319503.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A023861

/-! ## A023861.P1495003746689806012

`A024310(n+1)+A024310(n+1)-A024314(n+1)`
-/

namespace A023861.P1495003746689806012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024310 (n + 1) + (A024310 (n + 1) - A024314 (n + 1))

end

end A023861.P1495003746689806012

namespace A023861

/-- `A024310(n+1)+A024310(n+1)-A024314(n+1)` -/
def P1495003746689806012.Spec : Prop :=
  ∀ n, P1495003746689806012.a n = A023861 (n + 1)

end A023861

/-! ## A023861.P18249336104432929514

`A024310(n+1)-(A024368(n+1)+A024319(n+1))`
-/

namespace A023861.P18249336104432929514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024310 (n + 1) - (A024368 (n + 1) + A024319 (n + 1))

end

end A023861.P18249336104432929514

namespace A023861

/-- `A024310(n+1)-(A024368(n+1)+A024319(n+1))` -/
def P18249336104432929514.Spec : Prop :=
  ∀ n, P18249336104432929514.a n = A023861 (n + 1)

end A023861

/-! ## A023861.P4215157964842186963

`2*A024310(n+1)-A024314(n+1)`
-/

namespace A023861.P4215157964842186963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A024310 (n + 1) - A024314 (n + 1)

end

end A023861.P4215157964842186963

namespace A023861

/-- `2*A024310(n+1)-A024314(n+1)` -/
def P4215157964842186963.Spec : Prop :=
  ∀ n, P4215157964842186963.a n = A023861 (n + 1)

end A023861

/-! ## A023861.P6548498000502398095

`3*A023864(n+1)-A024861(n+2)`
-/

namespace A023861.P6548498000502398095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A023864 (n + 1) - A024861 (n + 2)

end

end A023861.P6548498000502398095

namespace A023861

/-- `3*A023864(n+1)-A024861(n+2)` -/
def P6548498000502398095.Spec : Prop :=
  ∀ n, P6548498000502398095.a n = A023861 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6548498000502398095.correct : P6548498000502398095.Spec := by
  intro n
  simp only [A023861, Nat.add_sub_cancel, A023861.P6548498000502398095.a, A023861.P14188661982875319503.a, A023860, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A023864, A023864.P1322139053120086111.a, A024861, A024861.P6522082039831877776.a, A014286, A014286.P3857901398610574397.a, A110654, A110654.P360289776162656549.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023861

/-!
# A023863: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2) and t = A002808 (composite numbers).

The programs for A023863, there is no canonical definition to state claims against.
-/

/-! ## A023863.P6347791738534462057

`record[gcd(A024480(n+1), A024506(n))]`
-/

namespace A023863.P6347791738534462057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A024480 (n + 1)) (A024506 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023863.P6347791738534462057

/-! ## A023863.P772945787826789224

`A024480(n+1)-A184993(A023869(n+1))`
-/

namespace A023863.P772945787826789224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024480 (n + 1) - A184993 (A023869 (n + 1)).toNat

end

end A023863.P772945787826789224

/-!
# A023864: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2) and t = (F(2), F(3), F(4), ...), F(n) = Fibonacci(n).

The programs for A023864, the canonical program `A023864.P1322139053120086111` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023864 has offset 1).

The definition of A023864 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023864.P13780957793187097472

`ogf((1+x+2x^2+x^5)/(1-x-3x^2+2x^3+x^4+x^5+3x^6-2x^7-x^8-x^9-x^10))`
-/

namespace A023864.P13780957793187097472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 0, 0, 1] [1, -1, -3, 2, 1, 1, 3, -2, -1, -1, -1] n

end

end A023864.P13780957793187097472

namespace A023864

/-- `ogf((1+x+2x^2+x^5)/(1-x-3x^2+2x^3+x^4+x^5+3x^6-2x^7-x^8-x^9-x^10))` -/
def P13780957793187097472.Spec : Prop :=
  ∀ n, P13780957793187097472.a n = A023864 (n + 1)

end A023864

/-! ## A023864.P5737080811152640307

`round(A024861(n+2)/ϕ)`
-/

namespace A023864.P5737080811152640307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A024861 (n + 2) : ℝ) / Real.goldenRatio)

end

end A023864.P5737080811152640307

namespace A023864

/-- `round(A024861(n+2)/ϕ)` -/
def P5737080811152640307.Spec : Prop :=
  ∀ n, P5737080811152640307.a n = A023864 (n + 1)

end A023864

/-! ## A023864.P1995379448982062481

`A024861(n+2)-A023860(n+1)`
-/

namespace A023864.P1995379448982062481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024861 (n + 2) - A023860 (n + 1)

end

end A023864.P1995379448982062481

namespace A023864

/-- `A024861(n+2)-A023860(n+1)` -/
def P1995379448982062481.Spec : Prop :=
  ∀ n, P1995379448982062481.a n = A023864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1995379448982062481.correct : P1995379448982062481.Spec := by
  intro n
  simp only [A023864, Nat.add_sub_cancel, A023864.P1995379448982062481.a, A023864.P1322139053120086111.a, A023860, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A024861, A024861.P6522082039831877776.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, A014286, A014286.P3857901398610574397.a, A110654, A110654.P360289776162656549.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023864

/-! ## A023864.P1322139053120086111

`A023860(n+3)-A129361(n+2)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023864

/-- `A023860(n+3)-A129361(n+2)` -/
def P1322139053120086111.Spec : Prop :=
  ∀ n, P1322139053120086111.a n = A023864 (n + 1)

theorem P1322139053120086111.correct : P1322139053120086111.Spec := by
  intro n
  simp only [A023864, Nat.add_sub_cancel]

end A023864

/-! ## A023864.P3808739775557418625

`A024861(n+2)+A129361(n)-A024309(n+1)`
-/

namespace A023864.P3808739775557418625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024861 (n + 2) + (A129361 n - A024309 (n + 1))

end

end A023864.P3808739775557418625

namespace A023864

/-- `A024861(n+2)+A129361(n)-A024309(n+1)` -/
def P3808739775557418625.Spec : Prop :=
  ∀ n, P3808739775557418625.a n = A023864 (n + 1)

end A023864

/-! ## A023864.P574784842966305408

`(A023861(n+1)+A023860(n+1))/2`
-/

namespace A023864.P574784842966305408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023861 (n + 1) + A023860 (n + 1) : ℚ) / 2

end

end A023864.P574784842966305408

namespace A023864

/-- `(A023861(n+1)+A023860(n+1))/2` -/
def P574784842966305408.Spec : Prop :=
  ∀ n, P574784842966305408.a n = (A023864 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P574784842966305408.correct : P574784842966305408.Spec := by
  intro n
  simp only [A023864, Nat.add_sub_cancel, A023864.P574784842966305408.a, A023864.P1322139053120086111.a, A023860, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A023861, A023861.P14188661982875319503.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, A014286, A014286.P3857901398610574397.a, A110654, A110654.P360289776162656549.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023864

/-! ## A023864.P5459503700018438416

`A024858(n+2)-2*A023860(n+1)`
-/

namespace A023864.P5459503700018438416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024858 (n + 2) - 2 * A023860 (n + 1)

end

end A023864.P5459503700018438416

namespace A023864

/-- `A024858(n+2)-2*A023860(n+1)` -/
def P5459503700018438416.Spec : Prop :=
  ∀ n, P5459503700018438416.a n = A023864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5459503700018438416.correct : P5459503700018438416.Spec := by
  intro n
  simp only [A023864, Nat.add_sub_cancel, A023864.P5459503700018438416.a, A023864.P1322139053120086111.a, A023860, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A024858, A024858.P7566223629686683624.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, A014286, A014286.P3857901398610574397.a, A110654, A110654.P360289776162656549.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023864

/-! ## A023864.P13372843397413013611

`A024861(n+2)+A024861(n+2)-A024858(n+2)`
-/

namespace A023864.P13372843397413013611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024861 (n + 2) + (A024861 (n + 2) - A024858 (n + 2))

end

end A023864.P13372843397413013611

namespace A023864

/-- `A024861(n+2)+A024861(n+2)-A024858(n+2)` -/
def P13372843397413013611.Spec : Prop :=
  ∀ n, P13372843397413013611.a n = A023864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13372843397413013611.correct : P13372843397413013611.Spec := by
  intro n
  simp only [A023864, Nat.add_sub_cancel, A023864.P13372843397413013611.a, A023864.P1322139053120086111.a, A023860, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A024858, A024858.P7566223629686683624.a, A024861, A024861.P6522082039831877776.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, A014286, A014286.P3857901398610574397.a, A110654, A110654.P360289776162656549.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023864

/-! ## A023864.P18434755291267796515

`2*A024861(n+2)-A024858(n+2)`
-/

namespace A023864.P18434755291267796515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A024861 (n + 2) - A024858 (n + 2)

end

end A023864.P18434755291267796515

namespace A023864

/-- `2*A024861(n+2)-A024858(n+2)` -/
def P18434755291267796515.Spec : Prop :=
  ∀ n, P18434755291267796515.a n = A023864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18434755291267796515.correct : P18434755291267796515.Spec := by
  intro n
  simp only [A023864, Nat.add_sub_cancel, A023864.P18434755291267796515.a, A023864.P1322139053120086111.a, A023860, A023860.P8444578760860381817.f1, A023860.P8444578760860381817.a, A024858, A024858.P7566223629686683624.a, A024861, A024861.P6522082039831877776.a, A129361, A129361.P1703272285940192631.f1, A129361.P1703272285940192631.a, A000045, A000045.P11838749114346432762.a, A014286, A014286.P3857901398610574397.a, A110654, A110654.P360289776162656549.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023864

/-! ## A023864.P15458832130516838224

`2*A023860(n+3)-A024309(n+3)`
-/

namespace A023864.P15458832130516838224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023860 (n + 3) - A024309 (n + 3)

end

end A023864.P15458832130516838224

namespace A023864

/-- `2*A023860(n+3)-A024309(n+3)` -/
def P15458832130516838224.Spec : Prop :=
  ∀ n, P15458832130516838224.a n = A023864 (n + 1)

end A023864

/-! ## A023864.P8635647771009235617

`A213576(2+A074148(n+1))`
-/

namespace A023864.P8635647771009235617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213576 (2 + A074148 (n + 1)).toNat

end

end A023864.P8635647771009235617

namespace A023864

/-- `A213576(2+A074148(n+1))` -/
def P8635647771009235617.Spec : Prop :=
  ∀ n, P8635647771009235617.a n = A023864 (n + 1)

end A023864

/-!
# A023865: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2) and t(n)=2*n-1 (odd numbers).

The programs for A023865, the canonical program `A023865.P6358625389655197595` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023865 has offset 1).

The definition of A023865 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023865.P6358625389655197595

`ogf((1+2x+5x^2)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A023865

/-- `ogf((1+2x+5x^2)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P6358625389655197595.Spec : Prop :=
  ∀ n, P6358625389655197595.a n = A023865 (n + 1)

theorem P6358625389655197595.correct : P6358625389655197595.Spec := by
  intro n
  simp only [A023865, Nat.add_sub_cancel]

end A023865

/-! ## A023865.P9718285158426388627

`Δ[n*∑[∑[∑[n]%(n+1)]]]`
-/

namespace A023865.P9718285158426388627
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f4 j) % (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A023865.P9718285158426388627

namespace A023865

/-- `Δ[n*∑[∑[∑[n]%(n+1)]]]` -/
def P9718285158426388627.Spec : Prop :=
  ∀ n, P9718285158426388627.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P7799337452391957046

`∑[∑[∑[1+n²*(-1)^n]]]`
-/

namespace A023865.P7799337452391957046
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (n ^ 2 : ℤ) * (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023865.P7799337452391957046

namespace A023865

/-- `∑[∑[∑[1+n²*(-1)^n]]]` -/
def P7799337452391957046.Spec : Prop :=
  ∀ n, P7799337452391957046.a n = A023865 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7799337452391957046.correct : P7799337452391957046.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023865, Nat.add_sub_cancel, A023865.P7799337452391957046.f3, A023865.P7799337452391957046.f2, A023865.P7799337452391957046.f1, A023865.P7799337452391957046.a, A023865.P6358625389655197595.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A023865

/-! ## A023865.P4901733030382430607

`Δ[n*∑[C(ceil(n/2)+1, 2)]]`
-/

namespace A023865.P4901733030382430607
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (⌈(n : ℚ) / 2⌉ + 1).toNat 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A023865.P4901733030382430607

namespace A023865

/-- `Δ[n*∑[C(ceil(n/2)+1, 2)]]` -/
def P4901733030382430607.Spec : Prop :=
  ∀ n, P4901733030382430607.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P10234253020167847701

`Δ[n*∑[∑[n%2*∑[n%2]]]]`
-/

namespace A023865.P10234253020167847701
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 * (∑ j ∈ Finset.range (n + 1), f4 j)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A023865.P10234253020167847701

namespace A023865

/-- `Δ[n*∑[∑[n%2*∑[n%2]]]]` -/
def P10234253020167847701.Spec : Prop :=
  ∀ n, P10234253020167847701.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P7323653610143591802

`Δ[n*∑[∑[(n+1)*and(1, n)/2]]]`
-/

namespace A023865.P7323653610143591802
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((Nat.land 1 n : ℚ) / 2)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023865.P7323653610143591802

namespace A023865

/-- `Δ[n*∑[∑[(n+1)*and(1, n)/2]]]` -/
def P7323653610143591802.Spec : Prop :=
  ∀ n, P7323653610143591802.a n = (A023865 (n + 1) : ℚ)

end A023865

/-! ## A023865.P15533073429074926903

`Δ[n*∑[∑[n+1-lcm(2, n+1)/2]]]`
-/

namespace A023865.P15533073429074926903
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (Nat.lcm 2 (n + 1) : ℚ) / 2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023865.P15533073429074926903

namespace A023865

/-- `Δ[n*∑[∑[n+1-lcm(2, n+1)/2]]]` -/
def P15533073429074926903.Spec : Prop :=
  ∀ n, P15533073429074926903.a n = (A023865 (n + 1) : ℚ)

end A023865

/-! ## A023865.P2367854291142112862

`∑[∑[1-a(n-1)]*Δ[n²]]-a(n-1)` with `a(0)=1`
-/

namespace A023865.P2367854291142112862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  1 - f2 (n - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A023865.P2367854291142112862

namespace A023865

/-- `∑[∑[1-a(n-1)]*Δ[n²]]-a(n-1)` -/
def P2367854291142112862.Spec : Prop :=
  ∀ n, P2367854291142112862.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P1974113040280589512

`∑[∑[a(n-2)+8]-a(n-1)]-a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A023865.P1974113040280589512
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  f2 (n - 2) + 8

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A023865.P1974113040280589512

namespace A023865

/-- `∑[∑[a(n-2)+8]-a(n-1)]-a(n-1)` -/
def P1974113040280589512.Spec : Prop :=
  ∀ n, P1974113040280589512.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P145659949754613088

`A212760(n)-A173196(n)`
-/

namespace A023865.P145659949754613088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212760 n - A173196 n

end

end A023865.P145659949754613088

namespace A023865

/-- `A212760(n)-A173196(n)` -/
def P145659949754613088.Spec : Prop :=
  ∀ n, P145659949754613088.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P16690827199059093649

`∑[A008805(n)]+n*A008805(n)`
-/

namespace A023865.P16690827199059093649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) * A008805 n

end

end A023865.P16690827199059093649

namespace A023865

/-- `∑[A008805(n)]+n*A008805(n)` -/
def P16690827199059093649.Spec : Prop :=
  ∀ n, P16690827199059093649.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P13446713625693575982

`2*A023855(n+1)-A008805(n)`
-/

namespace A023865.P13446713625693575982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023855 (n + 1) - A008805 n

end

end A023865.P13446713625693575982

namespace A023865

/-- `2*A023855(n+1)-A008805(n)` -/
def P13446713625693575982.Spec : Prop :=
  ∀ n, P13446713625693575982.a n = A023865 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13446713625693575982.correct : P13446713625693575982.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A023865, Nat.add_sub_cancel, A023865.P13446713625693575982.a, A023865.P6358625389655197595.a, A008805, A008805.P1560584299711762519.a, A023855, A023855.P4144373727227420915.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 2, 5] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -1, -3, 3, 3, -3, -1, 1] [1] [1, -1, -3, 3, 3, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A023865

/-! ## A023865.P17635853906859775434

`Δ[n*A006918(n)]`
-/

namespace A023865.P17635853906859775434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023865.P17635853906859775434

namespace A023865

/-- `Δ[n*A006918(n)]` -/
def P17635853906859775434.Spec : Prop :=
  ∀ n, P17635853906859775434.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P18025641406041758448

`A289179(n+2)-a(n-1)` with `a(0)=1`
-/

namespace A023865.P18025641406041758448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A289179 (n + 2) - a (n - 1)

end

end A023865.P18025641406041758448

namespace A023865

/-- `A289179(n+2)-a(n-1)` -/
def P18025641406041758448.Spec : Prop :=
  ∀ n, P18025641406041758448.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P14190182167864380230

`A178312(n+1)+A006918(n)`
-/

namespace A023865.P14190182167864380230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178312 (n + 1) + A006918 n

end

end A023865.P14190182167864380230

namespace A023865

/-- `A178312(n+1)+A006918(n)` -/
def P14190182167864380230.Spec : Prop :=
  ∀ n, P14190182167864380230.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P7166791117483650052

`∑[A128223(n+1)]-A142150(n+1)²`
-/

namespace A023865.P7166791117483650052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A142150 (n + 1) ^ 2

end

end A023865.P7166791117483650052

namespace A023865

/-- `∑[A128223(n+1)]-A142150(n+1)²` -/
def P7166791117483650052.Spec : Prop :=
  ∀ n, P7166791117483650052.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P7448118764391848015

`A001651(n+2)*A008805(n)-A058187(n)`
-/

namespace A023865.P7448118764391848015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 2) * A008805 n - A058187 n

end

end A023865.P7448118764391848015

namespace A023865

/-- `A001651(n+2)*A008805(n)-A058187(n)` -/
def P7448118764391848015.Spec : Prop :=
  ∀ n, P7448118764391848015.a n = A023865 (n + 1)

end A023865

/-! ## A023865.P17408760341822776957

`(A296161(2*(n+1))+A295286(2*(n+1)))/2`
-/

namespace A023865.P17408760341822776957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A296161 (2 * (n + 1)) + A295286 (2 * (n + 1)) : ℚ) / 2

end

end A023865.P17408760341822776957

namespace A023865

/-- `(A296161(2*(n+1))+A295286(2*(n+1)))/2` -/
def P17408760341822776957.Spec : Prop :=
  ∀ n, P17408760341822776957.a n = (A023865 (n + 1) : ℚ)

end A023865

/-! ## A023865.P14992849683285276047

`A296161(2*(n+1))+A295287(2*n+1)/2`
-/

namespace A023865.P14992849683285276047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A296161 (2 * (n + 1)) : ℚ) + (A295287 (2 * n + 1) : ℚ) / 2

end

end A023865.P14992849683285276047

namespace A023865

/-- `A296161(2*(n+1))+A295287(2*n+1)/2` -/
def P14992849683285276047.Spec : Prop :=
  ∀ n, P14992849683285276047.a n = (A023865 (n + 1) : ℚ)

end A023865

/-! ## A023865.P12182501499212596092

`A295286(2*(n+1))-A295287(2*n+1)/2`
-/

namespace A023865.P12182501499212596092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295286 (2 * (n + 1)) : ℚ) - (A295287 (2 * n + 1) : ℚ) / 2

end

end A023865.P12182501499212596092

namespace A023865

/-- `A295286(2*(n+1))-A295287(2*n+1)/2` -/
def P12182501499212596092.Spec : Prop :=
  ∀ n, P12182501499212596092.a n = (A023865 (n + 1) : ℚ)

end A023865

/-!
# A023866: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2) and t is A000201 (lower Wythoff sequence).

The programs for A023866, there is no canonical definition to state claims against.
-/

/-! ## A023866.P831482287869789595

`A023867(n+1)-A023855(n+1)`
-/

namespace A023866.P831482287869789595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023867 (n + 1) - A023855 (n + 1)

end

end A023866.P831482287869789595

/-! ## A023866.P1170983627355981357

`A023867(n+1)-(A023856(n+1)-A008805(n))`
-/

namespace A023866.P1170983627355981357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023867 (n + 1) - (A023856 (n + 1) - A008805 n)

end

end A023866.P1170983627355981357

/-! ## A023866.P9636338264751087480

`A024689(n+1)-(A024686(n+1)+A023855(n+1))`
-/

namespace A023866.P9636338264751087480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024689 (n + 1) - (A024686 (n + 1) + A023855 (n + 1))

end

end A023866.P9636338264751087480

/-! ## A023866.P16973094246769983179

`A023867(1+n)-∑[A245288(n+2)]`
-/

namespace A023866.P16973094246769983179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245288 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023867 (1 + n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023866.P16973094246769983179

/-! ## A023866.P449299091081415735

`A023867(n+1)-A144678(A042948(n))`
-/

namespace A023866.P449299091081415735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023867 (n + 1) - A144678 (A042948 n).toNat

end

end A023866.P449299091081415735

/-! ## A023866.P15114266068411788890

`A023867(n+1)-A144678(A080412(2*n))`
-/

namespace A023866.P15114266068411788890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023867 (n + 1) - A144678 (A080412 (2 * n)).toNat

end

end A023866.P15114266068411788890

/-!
# A023867: a(n) = 1*t(n) + 2*t(n-1) + ...+ k*t(n+1-k), where k=floor((n+1)/2) and t is A001950 (upper Wythoff sequence).

The programs for A023867, there is no canonical definition to state claims against.
-/

/-! ## A023867.P9750781103375060849

`A023866(n+1)+(4*(n+1)^3+15*(n+1)²+14*(n+1)+3-3*(n+2)²*(-1)^(n+1))/48`
-/

namespace A023867.P9750781103375060849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023866 (n + 1) : ℚ) + ((4 * (n + 1) ^ 3 + 15 * (n + 1) ^ 2 + 14 * (n + 1) + 3 : ℤ) - (3 * (n + 2) ^ 2 : ℤ) * (-1) ^ (n + 1) : ℚ) / 48

end

end A023867.P9750781103375060849

/-! ## A023867.P1892447062559228725

`A024689(n+1)-A024686(n+1)`
-/

namespace A023867.P1892447062559228725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024689 (n + 1) - A024686 (n + 1)

end

end A023867.P1892447062559228725

/-! ## A023867.P14552602942175765321

`A144678(or(1, n)+n-1)+A023866(n+1)`
-/

namespace A023867.P14552602942175765321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144678 ((Nat.lor 1 n : ℤ) + ((n : ℤ) - 1)).toNat + A023866 (n + 1)

end

end A023867.P14552602942175765321

/-! ## A023867.P7960693432419699062

`A144678(A042948(n))+A023866(n+1)`
-/

namespace A023867.P7960693432419699062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144678 (A042948 n).toNat + A023866 (n + 1)

end

end A023867.P7960693432419699062

/-! ## A023867.P154676818769393350

`A144678(A080412(2*n))+A023866(n+1)`
-/

namespace A023867.P154676818769393350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144678 (A080412 (2 * n)).toNat + A023866 (n + 1)

end

end A023867.P154676818769393350

/-! ## A023867.P111218375910671068

`A023866(n+1)+∑{#}[ceil((n+1)/2)-1, (#+1)*(n+1-#)]`
-/

namespace A023867.P111218375910671068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / 2⌉ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023866 (n + 1) + ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1 : ℤ) * ((n + 1 : ℤ) - (k : ℤ))

end

end A023867.P111218375910671068

/-! ## A023867.P15460018802050640018

`A293452(A000124(n+1))+A023866(n+1)`
-/

namespace A023867.P15460018802050640018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293452 (A000124 (n + 1)).toNat + A023866 (n + 1)

end

end A023867.P15460018802050640018

/-!
# A023868: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2) and t is A023533.

The programs for A023868, the canonical program `A023868.P15173891525963247729` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023868 has offset 1).

The definition of A023868 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023533, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023868.P15173891525963247729

`∑{#}[floor((n+2)/2)-1, (#+1)*A023533(n+1-#)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023868

/-- `∑{#}[floor((n+2)/2)-1, (#+1)*A023533(n+1-#)]` -/
def P15173891525963247729.Spec : Prop :=
  ∀ n, P15173891525963247729.a n = A023868 (n + 1)

theorem P15173891525963247729.correct : P15173891525963247729.Spec := by
  intro n
  simp only [A023868, Nat.add_sub_cancel]

end A023868

/-! ## A023868.P12409526165470070185

`A008805(n)-A023869(n+1)`
-/

namespace A023868.P12409526165470070185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 n - A023869 (n + 1)

end

end A023868.P12409526165470070185

namespace A023868

/-- `A008805(n)-A023869(n+1)` -/
def P12409526165470070185.Spec : Prop :=
  ∀ n, P12409526165470070185.a n = A023868 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12409526165470070185.correct : P12409526165470070185.Spec := by
  intro n
  simp only [A023868, Nat.add_sub_cancel, A023868.P12409526165470070185.a, A023868.P15173891525963247729.f1, A023868.P15173891525963247729.a, A008805, A008805.P1560584299711762519.a, A023533, A023533.P16553737014273247425.a, A023869, A023869.P11339199241396171521.a, A014306, A014306.P10618753585715922645.f2, A014306.P10618753585715922645.f1, A014306.P10618753585715922645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A023868

/-! ## A023868.P9946404646377478634

`A024690(n+1)-A024687(n+1)`
-/

namespace A023868.P9946404646377478634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024690 (n + 1) - A024687 (n + 1)

end

end A023868.P9946404646377478634

namespace A023868

/-- `A024690(n+1)-A024687(n+1)` -/
def P9946404646377478634.Spec : Prop :=
  ∀ n, P9946404646377478634.a n = A023868 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9946404646377478634.correct : P9946404646377478634.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A023868] [A023868.P9946404646377478634.a, A023868.P15173891525963247729.f1, A023868.P15173891525963247729.a] [A023533, A023533.P16553737014273247425.a, A024687, A024687.P11388823209778334331.f1, A024687.P11388823209778334331.a, A024690, A024690.P14853804426437774710.a, A000201, A000201.P2935798382643029248.a, A014306, A014306.P10618753585715922645.f2, A014306.P10618753585715922645.f1, A014306.P10618753585715922645.a]

end A023868

/-! ## A023868.P77731224392755925

`A000217(A008619(n))-A023869(n+1)`
-/

namespace A023868.P77731224392755925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A008619 n).toNat - A023869 (n + 1)

end

end A023868.P77731224392755925

namespace A023868

/-- `A000217(A008619(n))-A023869(n+1)` -/
def P77731224392755925.Spec : Prop :=
  ∀ n, P77731224392755925.a n = A023868 (n + 1)

end A023868

/-! ## A023868.P13070417647192631247

`A023856(n+1)-(A023869(n+1)+A023855(n+1))`
-/

namespace A023868.P13070417647192631247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023856 (n + 1) - (A023869 (n + 1) + A023855 (n + 1))

end

end A023868.P13070417647192631247

namespace A023868

/-- `A023856(n+1)-(A023869(n+1)+A023855(n+1))` -/
def P13070417647192631247.Spec : Prop :=
  ∀ n, P13070417647192631247.a n = A023868 (n + 1)

end A023868

/-! ## A023868.P13532375532545009214

`A023858(n+1)+A023859(n+1)-A023869(n+1)`
-/

namespace A023868.P13532375532545009214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023858 (n + 1) + (A023859 (n + 1) - A023869 (n + 1))

end

end A023868.P13532375532545009214

namespace A023868

/-- `A023858(n+1)+A023859(n+1)-A023869(n+1)` -/
def P13532375532545009214.Spec : Prop :=
  ∀ n, P13532375532545009214.a n = A023868 (n + 1)

end A023868

/-!
# A023869: a(n) = 1*t(n) + 2*t(n-1) + ... + k*t(n+1-k), where k=floor((n+1)/2) and t is A014306.

The programs for A023869, the canonical program `A023869.P11339199241396171521` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023869 has offset 1).

The definition of A023869 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023869.P11339199241396171521

`A008805(n)-A023868(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023869

/-- `A008805(n)-A023868(n+1)` -/
def P11339199241396171521.Spec : Prop :=
  ∀ n, P11339199241396171521.a n = A023869 (n + 1)

theorem P11339199241396171521.correct : P11339199241396171521.Spec := by
  intro n
  simp only [A023869, Nat.add_sub_cancel]

end A023869

/-! ## A023869.P12767508802500911356

`∑[A027656(n)]-A023868(n+1)`
-/

namespace A023869.P12767508802500911356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A023868 (n + 1)

end

end A023869.P12767508802500911356

namespace A023869

/-- `∑[A027656(n)]-A023868(n+1)` -/
def P12767508802500911356.Spec : Prop :=
  ∀ n, P12767508802500911356.a n = A023869 (n + 1)

end A023869

/-! ## A023869.P10464813839005888504

`A024691(1+n)-A024688(n+1)`
-/

namespace A023869.P10464813839005888504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024691 (1 + n) - A024688 (n + 1)

end

end A023869.P10464813839005888504

namespace A023869

/-- `A024691(1+n)-A024688(n+1)` -/
def P10464813839005888504.Spec : Prop :=
  ∀ n, P10464813839005888504.a n = A023869 (n + 1)

end A023869

/-! ## A023869.P1516081924184055059

`A000217(A008619(n))-A023868(n+1)`
-/

namespace A023869.P1516081924184055059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A008619 n).toNat - A023868 (n + 1)

end

end A023869.P1516081924184055059

namespace A023869

/-- `A000217(A008619(n))-A023868(n+1)` -/
def P1516081924184055059.Spec : Prop :=
  ∀ n, P1516081924184055059.a n = A023869 (n + 1)

end A023869

/-! ## A023869.P11215634659678579684

`Δ[A006918(n)]-A023868(n+1)`
-/

namespace A023869.P11215634659678579684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A023868 (n + 1)

end

end A023869.P11215634659678579684

namespace A023869

/-- `Δ[A006918(n)]-A023868(n+1)` -/
def P11215634659678579684.Spec : Prop :=
  ∀ n, P11215634659678579684.a n = A023869 (n + 1)

end A023869

/-! ## A023869.P16144957646097938325

`A000217(A008621(2*n))-A023868(n+1)`
-/

namespace A023869.P16144957646097938325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A008621 (2 * n)).toNat - A023868 (n + 1)

end

end A023869.P16144957646097938325

namespace A023869

/-- `A000217(A008621(2*n))-A023868(n+1)` -/
def P16144957646097938325.Spec : Prop :=
  ∀ n, P16144957646097938325.a n = A023869 (n + 1)

end A023869

/-!
# A023870: a(n) = 1*prime(n) + 2*prime(n-1) + ... + k*prime(n+1-k), where k=floor((n+1)/2) and prime(n) is the n-th prime.

The programs for A023870, there is no canonical definition to state claims against.
-/

/-! ## A023870.P4234827031557279057

`A324935(A018819(3*n+4)-(n+2))`
-/

namespace A023870.P4234827031557279057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324935 (A018819 (3 * n + 4) - (n + 2 : ℤ)).toNat

end

end A023870.P4234827031557279057

/-! ## A023870.P1257401993103293601

`A178522(A030179(n))+A131474(n+1)`
-/

namespace A023870.P1257401993103293601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178522 (A030179 n).toNat + A131474 (n + 1)

end

end A023870.P1257401993103293601

/-! ## A023870.P15143110909725962184

`A316793(A177372(n+4)-A001223(n+1))`
-/

namespace A023870.P15143110909725962184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316793 (A177372 (n + 4) - A001223 (n + 1)).toNat

end

end A023870.P15143110909725962184

/-!
# A023871: Expansion of Product_{k>=1} (1 - x^k)^(-k^2).

The programs for A023871, there is no canonical definition to state claims against.
-/

/-! ## A023871.P13197019587625842851

`∑{#}[n, (-1)^(n-#)*C(n, #)*A294530(#)]`
-/

namespace A023871.P13197019587625842851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A294530 k : ℚ)

end

end A023871.P13197019587625842851

/-! ## A023871.P11929330100338615199

`A144048(∑[n+3])`
-/

namespace A023871.P11929330100338615199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144048 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A023871.P11929330100338615199

/-!
# A023872: Expansion of Product_{k>=1} (1 - x^k)^(-k^3).

The programs for A023872, there is no canonical definition to state claims against.
-/

/-! ## A023872.P3166405042980953960

`A144048(∑[n+3]+n+3)`
-/

namespace A023872.P3166405042980953960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144048 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A023872.P3166405042980953960

/-! ## A023872.P2171051156197195826

`A288415(n)-A070678(A040082(n+1))`
-/

namespace A023872.P2171051156197195826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288415 n - A070678 (A040082 (n + 1)).toNat

end

end A023872.P2171051156197195826

/-!
# A023873: Expansion of Product_{k>=1} (1 - x^k)^(-k^4).

The programs for A023873, there is no canonical definition to state claims against.
-/

/-! ## A023873.P13927435117816544573

`A144048(∑[n+5]+5)`
-/

namespace A023873.P13927435117816544573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144048 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A023873.P13927435117816544573

/-!
# A023874: Expansion of Product_{k>=1} (1 - x^k)^(-k^5).

The programs for A023874, there is no canonical definition to state claims against.
-/

/-! ## A023874.P6208082133815188048

`A144048(eq[5, A025581(n)])`
-/

namespace A023874.P6208082133815188048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144048 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A023874.P6208082133815188048

/-!
# A023875: Expansion of Product_{k>=1} (1 - x^k)^(-k^6).

The programs for A023875, there is no canonical definition to state claims against.
-/

/-! ## A023875.P922682997322301150

`A144048(eq[6, A025581(n)])`
-/

namespace A023875.P922682997322301150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144048 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A023875.P922682997322301150

/-!
# A023876: G.f.: Product_{k>=1} (1 - x^k)^(-k^7).

The programs for A023876, there is no canonical definition to state claims against.
-/

/-! ## A023876.P15462180965828029656

`A144048(eq[7, A025581(n)])`
-/

namespace A023876.P15462180965828029656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144048 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A023876.P15462180965828029656

/-!
# A023877: Expansion of Product_{k>=1} (1 - x^k)^(-k^8).

The programs for A023877, there is no canonical definition to state claims against.
-/

/-! ## A023877.P5233389601816216361

`A144048(eq[3, A104975(n)])`
-/

namespace A023877.P5233389601816216361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104975 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144048 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A023877.P5233389601816216361

/-!
# A023878: Expansion of Product_{k>=1} (1 - x^k)^(-k^9).

The programs for A023878, there is no canonical definition to state claims against.
-/

/-! ## A023878.P9172346037318857021

`A144048(A056000(n+6))`
-/

namespace A023878.P9172346037318857021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144048 (A056000 (n + 6)).toNat

end

end A023878.P9172346037318857021

/-!
# A023879: Number of partitions in expanding space.

The programs for A023879, there is no canonical definition to state claims against.
-/

/-! ## A023879.P981143745040782714

`A366631(A002799(∑[n]))`
-/

namespace A023879.P981143745040782714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366631 (A002799 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A023879.P981143745040782714

/-! ## A023879.P7114996014471445809

`A081831(record[A182122(n)])`
-/

namespace A023879.P7114996014471445809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182122 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081831 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A023879.P7114996014471445809

/-!
# A023880: Number of partitions in expanding space.

The programs for A023880, there is no canonical definition to state claims against.
-/

/-! ## A023880.P2373876023470639308

`A283674(∑[n+2]-1)`
-/

namespace A023880.P2373876023470639308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283674 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A023880.P2373876023470639308

/-!
# A023881: Number of partitions in expanding space: sigma(n,q) is the sum of the q-th powers of the divisors of n.

The programs for A023881, there is no canonical definition to state claims against.
-/

/-! ## A023881.P13666153222154969151

`A294946(∑[n]+n)`
-/

namespace A023881.P13666153222154969151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294946 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A023881.P13666153222154969151

/-!
# A023882: Expansion of g.f.: 1/Product_{n>0} (1 - n^n * x^n).

The programs for A023882, there is no canonical definition to state claims against.
-/

/-! ## A023882.P18064468836318996226

`A294758(∑[n+2]-1)`
-/

namespace A023882.P18064468836318996226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294758 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A023882.P18064468836318996226

/-! ## A023882.P3019842012176397344

`A294946(∑[n+1]+n)`
-/

namespace A023882.P3019842012176397344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294946 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A023882.P3019842012176397344

/-!
# A023883: Nonprimes whose average of divisors is an integer.

The programs for A023883, the canonical program `A023883.P886848519556204530` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023883 has offset 1).

The definition of A023883 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023883.P9048611666411943214

`filter[A018252(n+1), A176801(#)]`
-/

namespace A023883.P9048611666411943214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A176801 (f1 j).toNat = 1) n)

end

end A023883.P9048611666411943214

namespace A023883

/-- `filter[A018252(n+1), A176801(#)]` -/
def P9048611666411943214.Spec : Prop :=
  ∀ n, P9048611666411943214.a n = A023883 (n + 1)

end A023883

/-! ## A023883.P886848519556204530

`filter[A018252(n+1), A245656(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A023883

/-- `filter[A018252(n+1), A245656(#)]` -/
def P886848519556204530.Spec : Prop :=
  ∀ n, P886848519556204530.a n = A023883 (n + 1)

theorem P886848519556204530.correct : P886848519556204530.Spec := by
  intro n
  simp only [A023883, Nat.add_sub_cancel]

end A023883

/-! ## A023883.P4101305936178830337

`filter[A141468(n+2), A245656(#)]`
-/

namespace A023883.P4101305936178830337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A023883.P4101305936178830337

namespace A023883

/-- `filter[A141468(n+2), A245656(#)]` -/
def P4101305936178830337.Spec : Prop :=
  ∀ n, P4101305936178830337.a n = A023883 (n + 1)

end A023883

/-! ## A023883.P14678681124267356758

`filter[A222307(2*n+1), A245656(#)]`
-/

namespace A023883.P14678681124267356758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A023883.P14678681124267356758

namespace A023883

/-- `filter[A222307(2*n+1), A245656(#)]` -/
def P14678681124267356758.Spec : Prop :=
  ∀ n, P14678681124267356758.a n = A023883 (n + 1)

end A023883

/-! ## A023883.P2011351357325058192

`filter[A003601(n+1), A005171(#)]`
-/

namespace A023883.P2011351357325058192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A023883.P2011351357325058192

namespace A023883

/-- `filter[A003601(n+1), A005171(#)]` -/
def P2011351357325058192.Spec : Prop :=
  ∀ n, P2011351357325058192.a n = A023883 (n + 1)

end A023883

/-! ## A023883.P11510375459213695072

`∩[A003601(n+1), A018252(n+1)]`
-/

namespace A023883.P11510375459213695072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023883.P11510375459213695072

namespace A023883

/-- `∩[A003601(n+1), A018252(n+1)]` -/
def P11510375459213695072.Spec : Prop :=
  ∀ n, (P11510375459213695072.a n : ℤ) = A023883 (n + 1)

end A023883

/-! ## A023883.P14087437500966631847

`∩[A003601(n+1), A141468(n+1)]`
-/

namespace A023883.P14087437500966631847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023883.P14087437500966631847

namespace A023883

/-- `∩[A003601(n+1), A141468(n+1)]` -/
def P14087437500966631847.Spec : Prop :=
  ∀ n, (P14087437500966631847.a n : ℤ) = A023883 (n + 1)

end A023883

/-! ## A023883.P5610812961446409084

`filter[A056653(n+1), A176801(#)]`
-/

namespace A023883.P5610812961446409084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A176801 (f1 j).toNat = 1) n)

end

end A023883.P5610812961446409084

namespace A023883

/-- `filter[A056653(n+1), A176801(#)]` -/
def P5610812961446409084.Spec : Prop :=
  ∀ n, P5610812961446409084.a n = A023883 (n + 1)

end A023883

/-! ## A023883.P17218917209852645081

`filter[A056653(n+1), A245656(#)]`
-/

namespace A023883.P17218917209852645081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A023883.P17218917209852645081

namespace A023883

/-- `filter[A056653(n+1), A245656(#)]` -/
def P17218917209852645081.Spec : Prop :=
  ∀ n, P17218917209852645081.a n = A023883 (n + 1)

end A023883

/-! ## A023883.P11937302552391392192

`∩[A003601(n+1), A056653(n+1)]`
-/

namespace A023883.P11937302552391392192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023883.P11937302552391392192

namespace A023883

/-- `∩[A003601(n+1), A056653(n+1)]` -/
def P11937302552391392192.Spec : Prop :=
  ∀ n, (P11937302552391392192.a n : ℤ) = A023883 (n + 1)

end A023883

/-! ## A023883.P2999661670701926632

`filter[A065090(n+1), A245656(#)]`
-/

namespace A023883.P2999661670701926632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A023883.P2999661670701926632

namespace A023883

/-- `filter[A065090(n+1), A245656(#)]` -/
def P2999661670701926632.Spec : Prop :=
  ∀ n, P2999661670701926632.a n = A023883 (n + 1)

end A023883

/-! ## A023883.P13202464270194633516

`∩[A003601(n+1), A065090(n+1)]`
-/

namespace A023883.P13202464270194633516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023883.P13202464270194633516

namespace A023883

/-- `∩[A003601(n+1), A065090(n+1)]` -/
def P13202464270194633516.Spec : Prop :=
  ∀ n, (P13202464270194633516.a n : ℤ) = A023883 (n + 1)

end A023883

/-! ## A023883.P9097131075062592375

`filter[A003601(n+1), A049076(#)]`
-/

namespace A023883.P9097131075062592375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049076 (f1 j).toNat = 1) n)

end

end A023883.P9097131075062592375

namespace A023883

/-- `filter[A003601(n+1), A049076(#)]` -/
def P9097131075062592375.Spec : Prop :=
  ∀ n, P9097131075062592375.a n = A023883 (n + 1)

end A023883

/-! ## A023883.P16199158701873752156

`record[A191558(n+1)/A176801(n+1)]`
-/

namespace A023883.P16199158701873752156
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191558 (n + 1) : ℚ) / (A176801 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023883.P16199158701873752156

namespace A023883

/-- `record[A191558(n+1)/A176801(n+1)]` -/
def P16199158701873752156.Spec : Prop :=
  ∀ n, P16199158701873752156.a n = (A023883 (n + 1) : ℚ)

end A023883

/-! ## A023883.P2769096000942429860

`filter[A073846(2*n+1), A245656(#)]`
-/

namespace A023883.P2769096000942429860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A023883.P2769096000942429860

namespace A023883

/-- `filter[A073846(2*n+1), A245656(#)]` -/
def P2769096000942429860.Spec : Prop :=
  ∀ n, P2769096000942429860.a n = A023883 (n + 1)

end A023883

/-!
# A023884: Average of divisors except itself is an integer.

The programs for A023884, there is no canonical definition to state claims against.
-/

/-! ## A023884.P15048892667933916087

`∪[A023885(1+n), Δ[A007504(n)]]`
-/

namespace A023884.P15048892667933916087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P15048892667933916087

/-! ## A023884.P5077580239515261489

`∪[A023885(n+1), p?[A259153(n)]]`
-/

namespace A023884.P5077580239515261489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P5077580239515261489

/-! ## A023884.P13516227879491683113

`∪[A000040(n+1), A023885(n+1)]`
-/

namespace A023884.P13516227879491683113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P13516227879491683113

/-! ## A023884.P16762794173434698238

`∪[A023885(n+1), A116974(n+1)]`
-/

namespace A023884.P16762794173434698238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P16762794173434698238

/-! ## A023884.P8795085507087977984

`∪[A023885(n+1), ∑[A054541(n+1)]]`
-/

namespace A023884.P8795085507087977984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P8795085507087977984

/-! ## A023884.P12435860295392054082

`∪[A006093(n+1)+1, A023885(n+1)]`
-/

namespace A023884.P12435860295392054082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P12435860295392054082

/-! ## A023884.P15592144900773668989

`∪[A008864(n+1)-1, A023885(n+1)]`
-/

namespace A023884.P15592144900773668989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P15592144900773668989

/-! ## A023884.P3158414873902526520

`∪[A014688(n+1)-(n+1), A023885(n+1)]`
-/

namespace A023884.P3158414873902526520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1) - (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P3158414873902526520

/-! ## A023884.P5950865227130430612

`∪[A014237(n+1)+A018252(n+1), A023885(n+1)]`
-/

namespace A023884.P5950865227130430612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014237 (n + 1) + A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P5950865227130430612

/-! ## A023884.P12280902770195708320

`∪[A023885(n+1), A095737(n+1)]`
-/

namespace A023884.P12280902770195708320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095737 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A023884.P12280902770195708320

/-!
# A023885: Nonprimes whose average of proper divisors is an integer.

The programs for A023885, there is no canonical definition to state claims against.
-/

/-! ## A023885.P3447486801508099843

`filter[A023884(n+1), A005171(#)]`
-/

namespace A023885.P3447486801508099843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A023885.P3447486801508099843

/-! ## A023885.P11878184557614732804

`filter[A023884(1+n), A066247(#)]`
-/

namespace A023885.P11878184557614732804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A023885.P11878184557614732804

/-! ## A023885.P8436832902651629710

`filter[A023884(1+n), A202238(#)]`
-/

namespace A023885.P8436832902651629710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A023885.P8436832902651629710

/-! ## A023885.P15050681182420216696

`∩[A002808(n+1), A023884(n+1)]`
-/

namespace A023885.P15050681182420216696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023885.P15050681182420216696

/-! ## A023885.P12342213290012233078

`∩[A018252(n+1), A023884(n+1)]`
-/

namespace A023885.P12342213290012233078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023885.P12342213290012233078

/-! ## A023885.P17658146102663103946

`∩[A023884(n+1), A141468(n+1)]`
-/

namespace A023885.P17658146102663103946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023885.P17658146102663103946

/-! ## A023885.P18438785503949794260

`∩[A023884(n+1), A054020(n+1)]`
-/

namespace A023885.P18438785503949794260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023885.P18438785503949794260

/-! ## A023885.P15965764288000234679

`∩[A023884(n+1), A056653(n+1)]`
-/

namespace A023885.P15965764288000234679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023885.P15965764288000234679

/-! ## A023885.P9444792307378375298

`∩[A023884(n+1), A111774(n+1)]`
-/

namespace A023885.P9444792307378375298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023885.P9444792307378375298

/-!
# A023886: Average of proper divisors excluding 1 is an integer.

The programs for A023886, there is no canonical definition to state claims against.
-/

/-! ## A023886.P7767230427265230042

`eq[A014963(A111669(n)), A107393(n)]`
-/

namespace A023886.P7767230427265230042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A111669 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023886.P7767230427265230042

/-! ## A023886.P10954951479051653603

`A321894(A002473(3*n+4))+A276278(3*n+1)`
-/

namespace A023886.P10954951479051653603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321894 (A002473 (3 * n + 4)).toNat + A276278 (3 * n + 1)

end

end A023886.P10954951479051653603

/-! ## A023886.P1175542270664216478

`eq[A014963(A306136(n+1)), A107393(n)]`
-/

namespace A023886.P1175542270664216478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A306136 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023886.P1175542270664216478

/-! ## A023886.P15788537321920945547

`A334299(A007434(n+1))+A099835(n+1)`
-/

namespace A023886.P15788537321920945547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334299 (A007434 (n + 1)).toNat + A099835 (n + 1)

end

end A023886.P15788537321920945547

/-! ## A023886.P18022894192051465912

`A165256(2*(n+2))+A049347(A264299(3*n+1))`
-/

namespace A023886.P18022894192051465912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165256 (2 * (n + 2)) + A049347 (A264299 (3 * n + 1)).toNat

end

end A023886.P18022894192051465912

/-!
# A023887: a(n) = sigma_n(n): sum of n-th powers of divisors of n.

The programs for A023887, there is no canonical definition to state claims against.
-/

/-! ## A023887.P14976022913362311545

`∑[abs(Δ[∑{d}[n, #^n]])]`
-/

namespace A023887.P14976022913362311545
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023887.P14976022913362311545

/-! ## A023887.P11099080361501759183

`∑{d}[1+n, #^(n+1)]`
-/

namespace A023887.P11099080361501759183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d ^ (n + 1)

end

end A023887.P11099080361501759183

/-! ## A023887.P4777356127211159751

`record[∑{d}[1-n, #^(n-1)]]`
-/

namespace A023887.P4777356127211159751
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, (d : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023887.P4777356127211159751

/-! ## A023887.P16369069625709182023

`A308504(∑[1+n])`
-/

namespace A023887.P16369069625709182023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308504 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A023887.P16369069625709182023

/-! ## A023887.P12941838763888588389

`A321295(n+1)/(n+1)`
-/

namespace A023887.P12941838763888588389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321295 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A023887.P12941838763888588389

/-! ## A023887.P3619412208408230784

`record[A308504(A038722(n+1))]`
-/

namespace A023887.P3619412208408230784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308504 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023887.P3619412208408230784

/-! ## A023887.P2187970502976393795

`record[A158821(n)*A308504(n+1)]`
-/

namespace A023887.P2187970502976393795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158821 n * A308504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023887.P2187970502976393795

/-! ## A023887.P2321982644015116519

`record[A308504(n+1)/A174097(n)]`
-/

namespace A023887.P2321982644015116519
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A308504 (n + 1) : ℚ) / (A174097 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023887.P2321982644015116519

/-! ## A023887.P14697104549077582184

`record[gcd(A008290(n), A308504(n+2))]`
-/

namespace A023887.P14697104549077582184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008290 n) (A308504 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A023887.P14697104549077582184

/-! ## A023887.P4081499549549742724

`A321259(n+1)+A000312(n+1)`
-/

namespace A023887.P4081499549549742724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321259 (n + 1) + A000312 (n + 1)

end

end A023887.P4081499549549742724

/-!
# A023888: Sum of prime power divisors of n (1 included).

The programs for A023888, the canonical program `A023888.P17873500436284849145` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023888 has offset 1).

The definition of A023888 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A035321, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023888.P11091334105418211430

`A023889(n+1)+1`
-/

namespace A023888.P11091334105418211430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023889 (n + 1) + 1

end

end A023888.P11091334105418211430

namespace A023888

/-- `A023889(n+1)+1` -/
def P11091334105418211430.Spec : Prop :=
  ∀ n, P11091334105418211430.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11091334105418211430.correct : P11091334105418211430.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P11091334105418211430.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A023889, A023889.P17073280978498141665.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P17873500436284849145

`A000203(n+1)-A035321(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A023888

/-- `A000203(n+1)-A035321(n+1)` -/
def P17873500436284849145.Spec : Prop :=
  ∀ n, P17873500436284849145.a n = A023888 (n + 1)

theorem P17873500436284849145.correct : P17873500436284849145.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel]

end A023888

/-! ## A023888.P606000895553186993

`∑{d}[n+1, #*A010055(#)]`
-/

namespace A023888.P606000895553186993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A010055 d

end

end A023888.P606000895553186993

namespace A023888

/-- `∑{d}[n+1, #*A010055(#)]` -/
def P606000895553186993.Spec : Prop :=
  ∀ n, P606000895553186993.a n = A023888 (n + 1)

end A023888

/-! ## A023888.P376774337559931896

`∑{d}[n+1, #*A069513(#)]+1`
-/

namespace A023888.P376774337559931896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A069513 d + 1

end

end A023888.P376774337559931896

namespace A023888

/-- `∑{d}[n+1, #*A069513(#)]+1` -/
def P376774337559931896.Spec : Prop :=
  ∀ n, P376774337559931896.a n = A023888 (n + 1)

end A023888

/-! ## A023888.P7789056997171904228

`∑{d}[1+n, #]-A178637(n+1)+1`
-/

namespace A023888.P7789056997171904228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A178637 (n + 1) + 1

end

end A023888.P7789056997171904228

namespace A023888

/-- `∑{d}[1+n, #]-A178637(n+1)+1` -/
def P7789056997171904228.Spec : Prop :=
  ∀ n, P7789056997171904228.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7789056997171904228.correct : P7789056997171904228.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P7789056997171904228.f1, A023888.P7789056997171904228.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A178637, A178637.P1570303736559003244.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P15876900090240706331

`A284233(n+1)+A038712(n+1)`
-/

namespace A023888.P15876900090240706331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284233 (n + 1) + A038712 (n + 1)

end

end A023888.P15876900090240706331

namespace A023888

/-- `A284233(n+1)+A038712(n+1)` -/
def P15876900090240706331.Spec : Prop :=
  ∀ n, P15876900090240706331.a n = A023888 (n + 1)

end A023888

/-! ## A023888.P11127469940952789097

`A284117(n+1)+A074372(n+1)`
-/

namespace A023888.P11127469940952789097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284117 (n + 1) + A074372 (n + 1)

end

end A023888.P11127469940952789097

namespace A023888

/-- `A284117(n+1)+A074372(n+1)` -/
def P11127469940952789097.Spec : Prop :=
  ∀ n, P11127469940952789097.a n = A023888 (n + 1)

end A023888

/-! ## A023888.P4192037913444908291

`A088580(n+1)-A178637(n+1)`
-/

namespace A023888.P4192037913444908291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - A178637 (n + 1)

end

end A023888.P4192037913444908291

namespace A023888

/-- `A088580(n+1)-A178637(n+1)` -/
def P4192037913444908291.Spec : Prop :=
  ∀ n, P4192037913444908291.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4192037913444908291.correct : P4192037913444908291.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P4192037913444908291.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A088580, A088580.P3089093194242277422.a, A178637, A178637.P1570303736559003244.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P16217344805292886107

`A008472(n+1)+A284117(n+1)+1`
-/

namespace A023888.P16217344805292886107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1) + (A284117 (n + 1) + 1)

end

end A023888.P16217344805292886107

namespace A023888

/-- `A008472(n+1)+A284117(n+1)+1` -/
def P16217344805292886107.Spec : Prop :=
  ∀ n, P16217344805292886107.a n = A023888 (n + 1)

end A023888

/-! ## A023888.P16010251121100719042

`A000203(n+1)+1-A178637(n+1)`
-/

namespace A023888.P16010251121100719042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (1 - A178637 (n + 1))

end

end A023888.P16010251121100719042

namespace A023888

/-- `A000203(n+1)+1-A178637(n+1)` -/
def P16010251121100719042.Spec : Prop :=
  ∀ n, P16010251121100719042.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16010251121100719042.correct : P16010251121100719042.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P16010251121100719042.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A178637, A178637.P1570303736559003244.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P15686784206851365001

`A351395(n+1)+1-A284118(n+1)`
-/

namespace A023888.P15686784206851365001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351395 (n + 1) + (1 - A284118 (n + 1))

end

end A023888.P15686784206851365001

namespace A023888

/-- `A351395(n+1)+1-A284118(n+1)` -/
def P15686784206851365001.Spec : Prop :=
  ∀ n, P15686784206851365001.a n = A023888 (n + 1)

end A023888

/-! ## A023888.P10824525445299870260

`A008472(n+1)+A023890(n+1)-A035321(n+1)`
-/

namespace A023888.P10824525445299870260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1) + (A023890 (n + 1) - A035321 (n + 1))

end

end A023888.P10824525445299870260

namespace A023888

/-- `A008472(n+1)+A023890(n+1)-A035321(n+1)` -/
def P10824525445299870260.Spec : Prop :=
  ∀ n, P10824525445299870260.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10824525445299870260.correct : P10824525445299870260.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P10824525445299870260.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P7533035378059220379

`A023891(n+1)+A074372(n+1)-A035321(n+1)`
-/

namespace A023888.P7533035378059220379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023891 (n + 1) + (A074372 (n + 1) - A035321 (n + 1))

end

end A023888.P7533035378059220379

namespace A023888

/-- `A023891(n+1)+A074372(n+1)-A035321(n+1)` -/
def P7533035378059220379.Spec : Prop :=
  ∀ n, P7533035378059220379.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7533035378059220379.correct : P7533035378059220379.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P7533035378059220379.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A023891, A023891.P8679455862173637145.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074372, A074372.P4137528993984796168.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P11323268738861333080

`A159077(n+1)+A178636(n+1)-A035321(n+1)`
-/

namespace A023888.P11323268738861333080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159077 (n + 1) + (A178636 (n + 1) - A035321 (n + 1))

end

end A023888.P11323268738861333080

namespace A023888

/-- `A159077(n+1)+A178636(n+1)-A035321(n+1)` -/
def P11323268738861333080.Spec : Prop :=
  ∀ n, P11323268738861333080.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11323268738861333080.correct : P11323268738861333080.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P11323268738861333080.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A159077, A159077.P14146349899783805996.a, A178636, A178636.P5283396583048980149.a, A008475, A008475.P2912436043946083167.f1, A008475.P2912436043946083167.a, A074591, A074591.P7866340962004254295.a, A167515, A167515.P2764876312369213402.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P9403464326754502755

`A284233(n+1)+A000203(n+1)-A326988(n+1)`
-/

namespace A023888.P9403464326754502755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284233 (n + 1) + A000203 (n + 1) - A326988 (n + 1)

end

end A023888.P9403464326754502755

namespace A023888

/-- `A284233(n+1)+A000203(n+1)-A326988(n+1)` -/
def P9403464326754502755.Spec : Prop :=
  ∀ n, P9403464326754502755.a n = A023888 (n + 1)

end A023888

/-! ## A023888.P4650487672907021667

`A284233(n+1)+A000203(n+1)/A000593(n+1)`
-/

namespace A023888.P4650487672907021667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284233 (n + 1) : ℚ) + (A000203 (n + 1) : ℚ) / (A000593 (n + 1) : ℚ)

end

end A023888.P4650487672907021667

namespace A023888

/-- `A284233(n+1)+A000203(n+1)/A000593(n+1)` -/
def P4650487672907021667.Spec : Prop :=
  ∀ n, P4650487672907021667.a n = (A023888 (n + 1) : ℚ)

end A023888

/-! ## A023888.P3506523550381245015

`A048146(n+1)+A034448(n+1)+1-A178637(n+1)`
-/

namespace A023888.P3506523550381245015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (n + 1) + A034448 (n + 1) + 1 - A178637 (n + 1)

end

end A023888.P3506523550381245015

namespace A023888

/-- `A048146(n+1)+A034448(n+1)+1-A178637(n+1)` -/
def P3506523550381245015.Spec : Prop :=
  ∀ n, P3506523550381245015.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3506523550381245015.correct : P3506523550381245015.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P3506523550381245015.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A048146, A048146.P9985884013456677192.a, A178637, A178637.P1570303736559003244.a, A074591, A074591.P7866340962004254295.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P583185728172529336

`A088001(n+1)+A088000(n+1)+1-A178637(n+1)`
-/

namespace A023888.P583185728172529336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088001 (n + 1) + A088000 (n + 1) + 1 - A178637 (n + 1)

end

end A023888.P583185728172529336

namespace A023888

/-- `A088001(n+1)+A088000(n+1)+1-A178637(n+1)` -/
def P583185728172529336.Spec : Prop :=
  ∀ n, P583185728172529336.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P583185728172529336.correct : P583185728172529336.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P583185728172529336.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A088000, A088000.P2907230137068931701.f1, A088000.P2907230137068931701.a, A088001, A088001.P17878774393928041780.f1, A088001.P17878774393928041780.a, A178637, A178637.P1570303736559003244.a, A074591, A074591.P7866340962004254295.a, A136522, A136522.P293824584817535998.f1, A136522.P293824584817535998.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A262037, A262037.P5725581086224179713.a, A000030, A000030.P4990867543733972260.a, A010879, A010879.P10561743211919002802.a, A051022, A051022.P12829567687202286752.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-! ## A023888.P10921286778787534100

`A326126(n+1)+A007913(n+1)+1-A178637(n+1)`
-/

namespace A023888.P10921286778787534100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326126 (n + 1) + A007913 (n + 1) + 1 - A178637 (n + 1)

end

end A023888.P10921286778787534100

namespace A023888

/-- `A326126(n+1)+A007913(n+1)+1-A178637(n+1)` -/
def P10921286778787534100.Spec : Prop :=
  ∀ n, P10921286778787534100.a n = A023888 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10921286778787534100.correct : P10921286778787534100.Spec := by
  intro n
  simp only [A023888, Nat.add_sub_cancel, A023888.P10921286778787534100.a, A023888.P17873500436284849145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007913, A007913.P8131970495124731496.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A178637, A178637.P1570303736559003244.a, A326126, A326126.P126110095243043684.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023888

/-!
# A023889: Sum of the prime power divisors of n (not including 1).

The programs for A023889, the canonical program `A023889.P17073280978498141665` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023889 has offset 1).

The definition of A023889 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023888, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A023889.P17073280978498141665

`A023888(n+1)-1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A023889

/-- `A023888(n+1)-1` -/
def P17073280978498141665.Spec : Prop :=
  ∀ n, P17073280978498141665.a n = A023889 (n + 1)

theorem P17073280978498141665.correct : P17073280978498141665.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel]

end A023889

/-! ## A023889.P4686877717812226072

`∑{d}[n+1, #*A069513(#)]`
-/

namespace A023889.P4686877717812226072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A069513 d

end

end A023889.P4686877717812226072

namespace A023889

/-- `∑{d}[n+1, #*A069513(#)]` -/
def P4686877717812226072.Spec : Prop :=
  ∀ n, P4686877717812226072.a n = A023889 (n + 1)

end A023889

/-! ## A023889.P5737548876842271391

`∑{d}[1+n, #]-A178637(n+1)`
-/

namespace A023889.P5737548876842271391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A178637 (n + 1)

end

end A023889.P5737548876842271391

namespace A023889

/-- `∑{d}[1+n, #]-A178637(n+1)` -/
def P5737548876842271391.Spec : Prop :=
  ∀ n, P5737548876842271391.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5737548876842271391.correct : P5737548876842271391.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P5737548876842271391.f1, A023889.P5737548876842271391.a, A023889.P17073280978498141665.a, A023888, A023888.P17873500436284849145.a, A178637, A178637.P1570303736559003244.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P6607886668765436843

`∑{d}[n+1, #*A010055(#)]-1`
-/

namespace A023889.P6607886668765436843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A010055 d - 1

end

end A023889.P6607886668765436843

namespace A023889

/-- `∑{d}[n+1, #*A010055(#)]-1` -/
def P6607886668765436843.Spec : Prop :=
  ∀ n, P6607886668765436843.a n = A023889 (n + 1)

end A023889

/-! ## A023889.P6525064684286448123

`A284117(n+1)+A008472(n+1)`
-/

namespace A023889.P6525064684286448123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284117 (n + 1) + A008472 (n + 1)

end

end A023889.P6525064684286448123

namespace A023889

/-- `A284117(n+1)+A008472(n+1)` -/
def P6525064684286448123.Spec : Prop :=
  ∀ n, P6525064684286448123.a n = A023889 (n + 1)

end A023889

/-! ## A023889.P10953666654251190059

`A000203(n+1)-A178637(n+1)`
-/

namespace A023889.P10953666654251190059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A178637 (n + 1)

end

end A023889.P10953666654251190059

namespace A023889

/-- `A000203(n+1)-A178637(n+1)` -/
def P10953666654251190059.Spec : Prop :=
  ∀ n, P10953666654251190059.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10953666654251190059.correct : P10953666654251190059.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P10953666654251190059.a, A023889.P17073280978498141665.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A023888, A023888.P17873500436284849145.a, A178637, A178637.P1570303736559003244.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P17659008831913176340

`A351395(n+1)-A284118(n+1)`
-/

namespace A023889.P17659008831913176340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351395 (n + 1) - A284118 (n + 1)

end

end A023889.P17659008831913176340

namespace A023889

/-- `A351395(n+1)-A284118(n+1)` -/
def P17659008831913176340.Spec : Prop :=
  ∀ n, P17659008831913176340.a n = A023889 (n + 1)

end A023889

/-! ## A023889.P7586499207365537721

`∑{d}[n+1, #*A001222(A014963(#))]`
-/

namespace A023889.P7586499207365537721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A001222 (A014963 d).toNat

end

end A023889.P7586499207365537721

namespace A023889

/-- `∑{d}[n+1, #*A001222(A014963(#))]` -/
def P7586499207365537721.Spec : Prop :=
  ∀ n, P7586499207365537721.a n = A023889 (n + 1)

end A023889

/-! ## A023889.P3127791564773314922

`A000203(n+1)-(A035321(n+1)+1)`
-/

namespace A023889.P3127791564773314922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - (A035321 (n + 1) + 1)

end

end A023889.P3127791564773314922

namespace A023889

/-- `A000203(n+1)-(A035321(n+1)+1)` -/
def P3127791564773314922.Spec : Prop :=
  ∀ n, P3127791564773314922.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3127791564773314922.correct : P3127791564773314922.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P3127791564773314922.a, A023889.P17073280978498141665.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A023888, A023888.P17873500436284849145.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P9378641568999764893

`A088580(n+1)-(A178637(n+1)+1)`
-/

namespace A023889.P9378641568999764893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - (A178637 (n + 1) + 1)

end

end A023889.P9378641568999764893

namespace A023889

/-- `A088580(n+1)-(A178637(n+1)+1)` -/
def P9378641568999764893.Spec : Prop :=
  ∀ n, P9378641568999764893.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9378641568999764893.correct : P9378641568999764893.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P9378641568999764893.a, A023889.P17073280978498141665.a, A023888, A023888.P17873500436284849145.a, A088580, A088580.P3089093194242277422.a, A178637, A178637.P1570303736559003244.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P2966168709021762245

`A074372(n+1)+A284117(n+1)-1`
-/

namespace A023889.P2966168709021762245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074372 (n + 1) + (A284117 (n + 1) - 1)

end

end A023889.P2966168709021762245

namespace A023889

/-- `A074372(n+1)+A284117(n+1)-1` -/
def P2966168709021762245.Spec : Prop :=
  ∀ n, P2966168709021762245.a n = A023889 (n + 1)

end A023889

/-! ## A023889.P9058894129883273343

`A001065(n+1)+1+n-A178637(n+1)`
-/

namespace A023889.P9058894129883273343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + 1 + (n : ℤ) - A178637 (n + 1)

end

end A023889.P9058894129883273343

namespace A023889

/-- `A001065(n+1)+1+n-A178637(n+1)` -/
def P9058894129883273343.Spec : Prop :=
  ∀ n, P9058894129883273343.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9058894129883273343.correct : P9058894129883273343.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P9058894129883273343.a, A023889.P17073280978498141665.a, A001065, A001065.P4097147489331274860.a, A023888, A023888.P17873500436284849145.a, A178637, A178637.P1570303736559003244.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P15725422924977830242

`∑{d}[n+1, A023900(#)*A066959((n+1)/#)]`
-/

namespace A023889.P15725422924977830242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A066959 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A023889.P15725422924977830242

namespace A023889

/-- `∑{d}[n+1, A023900(#)*A066959((n+1)/#)]` -/
def P15725422924977830242.Spec : Prop :=
  ∀ n, P15725422924977830242.a n = A023889 (n + 1)

end A023889

/-! ## A023889.P17215101240672665449

`∑{d}[n+1, A055615(#)*A344457((n+1)/#)]`
-/

namespace A023889.P17215101240672665449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A344457 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A023889.P17215101240672665449

namespace A023889

/-- `∑{d}[n+1, A055615(#)*A344457((n+1)/#)]` -/
def P17215101240672665449.Spec : Prop :=
  ∀ n, P17215101240672665449.a n = A023889 (n + 1)

end A023889

/-! ## A023889.P3559066990918696414

`2*(n+1)-A033879(n+1)-A178637(n+1)`
-/

namespace A023889.P3559066990918696414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A033879 (n + 1) - A178637 (n + 1)

end

end A023889.P3559066990918696414

namespace A023889

/-- `2*(n+1)-A033879(n+1)-A178637(n+1)` -/
def P3559066990918696414.Spec : Prop :=
  ∀ n, P3559066990918696414.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3559066990918696414.correct : P3559066990918696414.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P3559066990918696414.a, A023889.P17073280978498141665.a, A023888, A023888.P17873500436284849145.a, A033879, A033879.P5965131822542929609.a, A178637, A178637.P1570303736559003244.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P15071974756433855869

`A008472(n+1)+A023891(n+1)-A035321(n+1)`
-/

namespace A023889.P15071974756433855869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1) + (A023891 (n + 1) - A035321 (n + 1))

end

end A023889.P15071974756433855869

namespace A023889

/-- `A008472(n+1)+A023891(n+1)-A035321(n+1)` -/
def P15071974756433855869.Spec : Prop :=
  ∀ n, P15071974756433855869.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15071974756433855869.correct : P15071974756433855869.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P15071974756433855869.a, A023889.P17073280978498141665.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023888, A023888.P17873500436284849145.a, A023891, A023891.P8679455862173637145.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A023890, A023890.P4514850295399263827.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P5098982422024999963

`A008475(n+1)+A178636(n+1)-A035321(n+1)`
-/

namespace A023889.P5098982422024999963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (n + 1) + (A178636 (n + 1) - A035321 (n + 1))

end

end A023889.P5098982422024999963

namespace A023889

/-- `A008475(n+1)+A178636(n+1)-A035321(n+1)` -/
def P5098982422024999963.Spec : Prop :=
  ∀ n, P5098982422024999963.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5098982422024999963.correct : P5098982422024999963.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P5098982422024999963.a, A023889.P17073280978498141665.a, A008475, A008475.P2912436043946083167.f1, A008475.P2912436043946083167.a, A023888, A023888.P17873500436284849145.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A178636, A178636.P5283396583048980149.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A074591, A074591.P7866340962004254295.a, A167515, A167515.P2764876312369213402.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P12215365695870012380

`A034448(n+1)+A048146(n+1)-A178637(n+1)`
-/

namespace A023889.P12215365695870012380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) + (A048146 (n + 1) - A178637 (n + 1))

end

end A023889.P12215365695870012380

namespace A023889

/-- `A034448(n+1)+A048146(n+1)-A178637(n+1)` -/
def P12215365695870012380.Spec : Prop :=
  ∀ n, P12215365695870012380.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12215365695870012380.correct : P12215365695870012380.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P12215365695870012380.a, A023889.P17073280978498141665.a, A023888, A023888.P17873500436284849145.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A178637, A178637.P1570303736559003244.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A074591, A074591.P7866340962004254295.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P4423919601118726282

`A050449(n+1)+A082052(n+1)-A178637(n+1)`
-/

namespace A023889.P4423919601118726282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050449 (n + 1) + (A082052 (n + 1) - A178637 (n + 1))

end

end A023889.P4423919601118726282

namespace A023889

/-- `A050449(n+1)+A082052(n+1)-A178637(n+1)` -/
def P4423919601118726282.Spec : Prop :=
  ∀ n, P4423919601118726282.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4423919601118726282.correct : P4423919601118726282.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P4423919601118726282.a, A023889.P17073280978498141665.a, A023888, A023888.P17873500436284849145.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A082052, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A178637, A178637.P1570303736559003244.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A166486, A166486.P13501783531280266850.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-! ## A023889.P2308951578767961452

`A000593(n+1)+A146076(n+1)-A178637(n+1)`
-/

namespace A023889.P2308951578767961452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (n + 1) + (A146076 (n + 1) - A178637 (n + 1))

end

end A023889.P2308951578767961452

namespace A023889

/-- `A000593(n+1)+A146076(n+1)-A178637(n+1)` -/
def P2308951578767961452.Spec : Prop :=
  ∀ n, P2308951578767961452.a n = A023889 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2308951578767961452.correct : P2308951578767961452.Spec := by
  intro n
  simp only [A023889, Nat.add_sub_cancel, A023889.P2308951578767961452.a, A023889.P17073280978498141665.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A023888, A023888.P17873500436284849145.a, A146076, A146076.P5513778411624192836.a, A178637, A178637.P1570303736559003244.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A035321, A035321.P4575920609227555381.f1, A035321.P4575920609227555381.a, A074591, A074591.P7866340962004254295.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023889

/-!
# A023890: Sum of the nonprime divisors of n.

The programs for A023890, the canonical program `A023890.P4514850295399263827` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023890 has offset 1).

The definition of A023890 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023890.P4457169420092633244

`A023891(n+1)+1`
-/

namespace A023890.P4457169420092633244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023891 (n + 1) + 1

end

end A023890.P4457169420092633244

namespace A023890

/-- `A023891(n+1)+1` -/
def P4457169420092633244.Spec : Prop :=
  ∀ n, P4457169420092633244.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4457169420092633244.correct : P4457169420092633244.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P4457169420092633244.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023891, A023891.P8679455862173637145.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P4514850295399263827

`A000203(n+1)-A008472(n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A023890

/-- `A000203(n+1)-A008472(n+1)` -/
def P4514850295399263827.Spec : Prop :=
  ∀ n, P4514850295399263827.a n = A023890 (n + 1)

theorem P4514850295399263827.correct : P4514850295399263827.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel]

end A023890

/-! ## A023890.P14493873284373917899

`∑{d}[n+1, #]-∑{p}[1+n, #]`
-/

namespace A023890.P14493873284373917899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ)

end

end A023890.P14493873284373917899

namespace A023890

/-- `∑{d}[n+1, #]-∑{p}[1+n, #]` -/
def P14493873284373917899.Spec : Prop :=
  ∀ n, P14493873284373917899.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14493873284373917899.correct : P14493873284373917899.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P14493873284373917899.f1, A023890.P14493873284373917899.f2, A023890.P14493873284373917899.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P7799409242325376358

`∑{d}[1+n, A191558(#)]`
-/

namespace A023890.P7799409242325376358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A191558 d

end

end A023890.P7799409242325376358

namespace A023890

/-- `∑{d}[1+n, A191558(#)]` -/
def P7799409242325376358.Spec : Prop :=
  ∀ n, P7799409242325376358.a n = A023890 (n + 1)

end A023890

/-! ## A023890.P7685048714838042465

`∑{d}[n+1, #*A005171(#)]`
-/

namespace A023890.P7685048714838042465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A005171 d

end

end A023890.P7685048714838042465

namespace A023890

/-- `∑{d}[n+1, #*A005171(#)]` -/
def P7685048714838042465.Spec : Prop :=
  ∀ n, P7685048714838042465.a n = A023890 (n + 1)

end A023890

/-! ## A023890.P18042360702079518525

`∑{d}[n+1, #]-A008475(∏{p}[n+1, #])`
-/

namespace A023890.P18042360702079518525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A008475 (∏ p ∈ Nat.primeFactors (f2 n), p)

end

end A023890.P18042360702079518525

namespace A023890

/-- `∑{d}[n+1, #]-A008475(∏{p}[n+1, #])` -/
def P18042360702079518525.Spec : Prop :=
  ∀ n, P18042360702079518525.a n = A023890 (n + 1)

end A023890

/-! ## A023890.P6607839134954144369

`A000203(n+1)-Δ[A024924(n)]`
-/

namespace A023890.P6607839134954144369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - (f1 (n + 1) - f1 n)

end

end A023890.P6607839134954144369

namespace A023890

/-- `A000203(n+1)-Δ[A024924(n)]` -/
def P6607839134954144369.Spec : Prop :=
  ∀ n, P6607839134954144369.a n = A023890 (n + 1)

end A023890

/-! ## A023890.P1097891233007206641

`Δ[A160664(n)]-A008472(n+1)`
-/

namespace A023890.P1097891233007206641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A008472 (n + 1)

end

end A023890.P1097891233007206641

namespace A023890

/-- `Δ[A160664(n)]-A008472(n+1)` -/
def P1097891233007206641.Spec : Prop :=
  ∀ n, P1097891233007206641.a n = A023890 (n + 1)

end A023890

/-! ## A023890.P14235372132388192111

`A076694(n+1)+A001065(n+1)`
-/

namespace A023890.P14235372132388192111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076694 (n + 1) + A001065 (n + 1)

end

end A023890.P14235372132388192111

namespace A023890

/-- `A076694(n+1)+A001065(n+1)` -/
def P14235372132388192111.Spec : Prop :=
  ∀ n, P14235372132388192111.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14235372132388192111.correct : P14235372132388192111.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P14235372132388192111.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A076694, A076694.P8693598391704263352.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P9925925772876467329

`A280292(n+1)+A086665(n+1)`
-/

namespace A023890.P9925925772876467329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280292 (n + 1) + A086665 (n + 1)

end

end A023890.P9925925772876467329

namespace A023890

/-- `A280292(n+1)+A086665(n+1)` -/
def P9925925772876467329.Spec : Prop :=
  ∀ n, P9925925772876467329.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9925925772876467329.correct : P9925925772876467329.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P9925925772876467329.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A086665, A086665.P3185455482541912894.a, A280292, A280292.P17147228295463227534.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P11159733733836031868

`A367175(n+1)+A008472(n+1)`
-/

namespace A023890.P11159733733836031868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367175 (n + 1) + A008472 (n + 1)

end

end A023890.P11159733733836031868

namespace A023890

/-- `A367175(n+1)+A008472(n+1)` -/
def P11159733733836031868.Spec : Prop :=
  ∀ n, P11159733733836031868.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11159733733836031868.correct : P11159733733836031868.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P11159733733836031868.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A367175, A367175.P9934287224977358039.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P6294365354371400118

`A206773(n+1)+A191558(n+1)`
-/

namespace A023890.P6294365354371400118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206773 (n + 1) + A191558 (n + 1)

end

end A023890.P6294365354371400118

namespace A023890

/-- `A206773(n+1)+A191558(n+1)` -/
def P6294365354371400118.Spec : Prop :=
  ∀ n, P6294365354371400118.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6294365354371400118.correct : P6294365354371400118.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P6294365354371400118.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A191558, A191558.P14009675995309042097.a, A206773, A206773.P1039150232301474807.a, A001065, A001065.P4097147489331274860.a, A061397, A061397.P17730824645895443051.a, A105221, A105221.P17719623874901943766.a, A000027, A000027.P10331202704469894836.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P6550147071513546685

`A284118(n+1)+A162296(n+1)`
-/

namespace A023890.P6550147071513546685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284118 (n + 1) + A162296 (n + 1)

end

end A023890.P6550147071513546685

namespace A023890

/-- `A284118(n+1)+A162296(n+1)` -/
def P6550147071513546685.Spec : Prop :=
  ∀ n, P6550147071513546685.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6550147071513546685.correct : P6550147071513546685.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P6550147071513546685.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A162296, A162296.P12828981685556826858.f1, A162296.P12828981685556826858.f2, A162296.P12828981685556826858.a, A284118, A284118.P3814757859129945566.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P9751776522017738601

`A284117(n+1)+A178637(n+1)`
-/

namespace A023890.P9751776522017738601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284117 (n + 1) + A178637 (n + 1)

end

end A023890.P9751776522017738601

namespace A023890

/-- `A284117(n+1)+A178637(n+1)` -/
def P9751776522017738601.Spec : Prop :=
  ∀ n, P9751776522017738601.a n = A023890 (n + 1)

end A023890

/-! ## A023890.P11132933543961902921

`A088580(n+1)-A074372(n+1)`
-/

namespace A023890.P11132933543961902921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - A074372 (n + 1)

end

end A023890.P11132933543961902921

namespace A023890

/-- `A088580(n+1)-A074372(n+1)` -/
def P11132933543961902921.Spec : Prop :=
  ∀ n, P11132933543961902921.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11132933543961902921.correct : P11132933543961902921.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P11132933543961902921.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A074372, A074372.P4137528993984796168.a, A088580, A088580.P3089093194242277422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P12827115612218022802

`A155085(n+1)-A075653(n+1)`
-/

namespace A023890.P12827115612218022802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - A075653 (n + 1)

end

end A023890.P12827115612218022802

namespace A023890

/-- `A155085(n+1)-A075653(n+1)` -/
def P12827115612218022802.Spec : Prop :=
  ∀ n, P12827115612218022802.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12827115612218022802.correct : P12827115612218022802.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P12827115612218022802.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A075653, A075653.P2659253384492111030.a, A155085, A155085.P2440965829929837208.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P60290436793410493

`A380441(n+1)-A001221(n+1)`
-/

namespace A023890.P60290436793410493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380441 (n + 1) - A001221 (n + 1)

end

end A023890.P60290436793410493

namespace A023890

/-- `A380441(n+1)-A001221(n+1)` -/
def P60290436793410493.Spec : Prop :=
  ∀ n, P60290436793410493.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P60290436793410493.correct : P60290436793410493.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P60290436793410493.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A380441, A380441.P1716721751457761727.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P2351638987699219661

`A380444(n+1)-A005063(n+1)`
-/

namespace A023890.P2351638987699219661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380444 (n + 1) - A005063 (n + 1)

end

end A023890.P2351638987699219661

namespace A023890

/-- `A380444(n+1)-A005063(n+1)` -/
def P2351638987699219661.Spec : Prop :=
  ∀ n, P2351638987699219661.a n = A023890 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2351638987699219661.correct : P2351638987699219661.Spec := by
  intro n
  simp only [A023890, Nat.add_sub_cancel, A023890.P2351638987699219661.a, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A005063, A005063.P14493524835340415593.f1, A005063.P14493524835340415593.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A380444, A380444.P14151293279187532113.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023890

/-! ## A023890.P12065246342323877833

`A351827(n+1)-A034387(n+1)`
-/

namespace A023890.P12065246342323877833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351827 (n + 1) - A034387 (n + 1)

end

end A023890.P12065246342323877833

namespace A023890

/-- `A351827(n+1)-A034387(n+1)` -/
def P12065246342323877833.Spec : Prop :=
  ∀ n, P12065246342323877833.a n = A023890 (n + 1)

end A023890

/-! ## A023890.P14814103674846357931

`sqrt(A072861(n+1))-A008472(n+1)`
-/

namespace A023890.P14814103674846357931
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072861 (n + 1) : ℝ) - (A008472 (n + 1) : ℝ)

end

end A023890.P14814103674846357931

namespace A023890

/-- `sqrt(A072861(n+1))-A008472(n+1)` -/
def P14814103674846357931.Spec : Prop :=
  ∀ n, P14814103674846357931.a n = (A023890 (n + 1) : ℝ)

end A023890

/-!
# A023891: Sum of composite divisors of n.

The programs for A023891, the canonical program `A023891.P8679455862173637145` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023891 has offset 1).

The definition of A023891 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A023891.P8679455862173637145

`A023890(n+1)-1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A023891

/-- `A023890(n+1)-1` -/
def P8679455862173637145.Spec : Prop :=
  ∀ n, P8679455862173637145.a n = A023891 (n + 1)

theorem P8679455862173637145.correct : P8679455862173637145.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel]

end A023891

/-! ## A023891.P5861245906063659094

`A000203(n+1)-A074372(n+1)`
-/

namespace A023891.P5861245906063659094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A074372 (n + 1)

end

end A023891.P5861245906063659094

namespace A023891

/-- `A000203(n+1)-A074372(n+1)` -/
def P5861245906063659094.Spec : Prop :=
  ∀ n, P5861245906063659094.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5861245906063659094.correct : P5861245906063659094.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P5861245906063659094.a, A023891.P8679455862173637145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A023890, A023890.P4514850295399263827.a, A074372, A074372.P4137528993984796168.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P639115553494480790

`∑{d}[n+1, #]-(1+∑{p}[1+n, #])`
-/

namespace A023891.P639115553494480790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - ((1 + ∑ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ)

end

end A023891.P639115553494480790

namespace A023891

/-- `∑{d}[n+1, #]-(1+∑{p}[1+n, #])` -/
def P639115553494480790.Spec : Prop :=
  ∀ n, P639115553494480790.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P639115553494480790.correct : P639115553494480790.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P639115553494480790.f1, A023891.P639115553494480790.f2, A023891.P639115553494480790.a, A023891.P8679455862173637145.a, A023890, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P12529459928955604237

`∑{d}[n+1, A191558(#)]-1`
-/

namespace A023891.P12529459928955604237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A191558 d - 1

end

end A023891.P12529459928955604237

namespace A023891

/-- `∑{d}[n+1, A191558(#)]-1` -/
def P12529459928955604237.Spec : Prop :=
  ∀ n, P12529459928955604237.a n = A023891 (n + 1)

end A023891

/-! ## A023891.P17845364297019880371

`∑{d}[n+1, #*A066247(#)]`
-/

namespace A023891.P17845364297019880371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A066247 d

end

end A023891.P17845364297019880371

namespace A023891

/-- `∑{d}[n+1, #*A066247(#)]` -/
def P17845364297019880371.Spec : Prop :=
  ∀ n, P17845364297019880371.a n = A023891 (n + 1)

end A023891

/-! ## A023891.P8681549097022416602

`A039653(n+1)-∑{p}[n+1, #]`
-/

namespace A023891.P8681549097022416602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ)

end

end A023891.P8681549097022416602

namespace A023891

/-- `A039653(n+1)-∑{p}[n+1, #]` -/
def P8681549097022416602.Spec : Prop :=
  ∀ n, P8681549097022416602.a n = A023891 (n + 1)

end A023891

/-! ## A023891.P12491275509326097460

`∑{d}[n+1, #*A005171(#)]-1`
-/

namespace A023891.P12491275509326097460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A005171 d - 1

end

end A023891.P12491275509326097460

namespace A023891

/-- `∑{d}[n+1, #*A005171(#)]-1` -/
def P12491275509326097460.Spec : Prop :=
  ∀ n, P12491275509326097460.a n = A023891 (n + 1)

end A023891

/-! ## A023891.P14327456620068401861

`A001065(n+1)+n-∑{p}[n+1, #]`
-/

namespace A023891.P14327456620068401861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + ((n : ℤ) - ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ))

end

end A023891.P14327456620068401861

namespace A023891

/-- `A001065(n+1)+n-∑{p}[n+1, #]` -/
def P14327456620068401861.Spec : Prop :=
  ∀ n, P14327456620068401861.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14327456620068401861.correct : P14327456620068401861.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P14327456620068401861.f1, A023891.P14327456620068401861.a, A023891.P8679455862173637145.a, A001065, A001065.P4097147489331274860.a, A023890, A023890.P4514850295399263827.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P18048487701055011303

`A284117(n+1)+A035321(n+1)`
-/

namespace A023891.P18048487701055011303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284117 (n + 1) + A035321 (n + 1)

end

end A023891.P18048487701055011303

namespace A023891

/-- `A284117(n+1)+A035321(n+1)` -/
def P18048487701055011303.Spec : Prop :=
  ∀ n, P18048487701055011303.a n = A023891 (n + 1)

end A023891

/-! ## A023891.P15877341848747999049

`A155085(n+1)-A254340(n+1)`
-/

namespace A023891.P15877341848747999049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - A254340 (n + 1)

end

end A023891.P15877341848747999049

namespace A023891

/-- `A155085(n+1)-A254340(n+1)` -/
def P15877341848747999049.Spec : Prop :=
  ∀ n, P15877341848747999049.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15877341848747999049.correct : P15877341848747999049.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P15877341848747999049.a, A023891.P8679455862173637145.a, A023890, A023890.P4514850295399263827.a, A155085, A155085.P2440965829929837208.a, A254340, A254340.P17394909543363864002.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P17030609732469329724

`A380441(n+1)-A083399(n+1)`
-/

namespace A023891.P17030609732469329724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380441 (n + 1) - A083399 (n + 1)

end

end A023891.P17030609732469329724

namespace A023891

/-- `A380441(n+1)-A083399(n+1)` -/
def P17030609732469329724.Spec : Prop :=
  ∀ n, P17030609732469329724.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17030609732469329724.correct : P17030609732469329724.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P17030609732469329724.a, A023891.P8679455862173637145.a, A023890, A023890.P4514850295399263827.a, A083399, A083399.P16148020281325742632.a, A380441, A380441.P1716721751457761727.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A055212, A055212.P14412881054625885538.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033273, A033273.P18420659424697249895.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P10716286396362276425

`A351827(n+1)-A158662(n+1)`
-/

namespace A023891.P10716286396362276425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351827 (n + 1) - A158662 (n + 1)

end

end A023891.P10716286396362276425

namespace A023891

/-- `A351827(n+1)-A158662(n+1)` -/
def P10716286396362276425.Spec : Prop :=
  ∀ n, P10716286396362276425.a n = A023891 (n + 1)

end A023891

/-! ## A023891.P1460352419957235374

`A239668(n+1)-A320059(n+1)`
-/

namespace A023891.P1460352419957235374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239668 (n + 1) - A320059 (n + 1)

end

end A023891.P1460352419957235374

namespace A023891

/-- `A239668(n+1)-A320059(n+1)` -/
def P1460352419957235374.Spec : Prop :=
  ∀ n, P1460352419957235374.a n = A023891 (n + 1)

end A023891

/-! ## A023891.P10649952045111957256

`A000203(n+1)-(Δ[A024924(n)]+1)`
-/

namespace A023891.P10649952045111957256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - (f1 (n + 1) - f1 n + 1)

end

end A023891.P10649952045111957256

namespace A023891

/-- `A000203(n+1)-(Δ[A024924(n)]+1)` -/
def P10649952045111957256.Spec : Prop :=
  ∀ n, P10649952045111957256.a n = A023891 (n + 1)

end A023891

/-! ## A023891.P1169987257066044289

`A000203(n+1)-(A008472(n+1)+1)`
-/

namespace A023891.P1169987257066044289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - (A008472 (n + 1) + 1)

end

end A023891.P1169987257066044289

namespace A023891

/-- `A000203(n+1)-(A008472(n+1)+1)` -/
def P1169987257066044289.Spec : Prop :=
  ∀ n, P1169987257066044289.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1169987257066044289.correct : P1169987257066044289.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P1169987257066044289.a, A023891.P8679455862173637145.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P13009280224160990910

`A001065(n+1)+A076694(n+1)-1`
-/

namespace A023891.P13009280224160990910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + (A076694 (n + 1) - 1)

end

end A023891.P13009280224160990910

namespace A023891

/-- `A001065(n+1)+A076694(n+1)-1` -/
def P13009280224160990910.Spec : Prop :=
  ∀ n, P13009280224160990910.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13009280224160990910.correct : P13009280224160990910.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P13009280224160990910.a, A023891.P8679455862173637145.a, A001065, A001065.P4097147489331274860.a, A023890, A023890.P4514850295399263827.a, A076694, A076694.P8693598391704263352.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P15499913361282605973

`A088580(n+1)-(A074372(n+1)+1)`
-/

namespace A023891.P15499913361282605973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - (A074372 (n + 1) + 1)

end

end A023891.P15499913361282605973

namespace A023891

/-- `A088580(n+1)-(A074372(n+1)+1)` -/
def P15499913361282605973.Spec : Prop :=
  ∀ n, P15499913361282605973.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15499913361282605973.correct : P15499913361282605973.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P15499913361282605973.a, A023891.P8679455862173637145.a, A023890, A023890.P4514850295399263827.a, A074372, A074372.P4137528993984796168.a, A088580, A088580.P3089093194242277422.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P5242793718702082234

`A155085(n+1)-(A075653(n+1)+1)`
-/

namespace A023891.P5242793718702082234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - (A075653 (n + 1) + 1)

end

end A023891.P5242793718702082234

namespace A023891

/-- `A155085(n+1)-(A075653(n+1)+1)` -/
def P5242793718702082234.Spec : Prop :=
  ∀ n, P5242793718702082234.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5242793718702082234.correct : P5242793718702082234.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P5242793718702082234.a, A023891.P8679455862173637145.a, A023890, A023890.P4514850295399263827.a, A075653, A075653.P2659253384492111030.a, A155085, A155085.P2440965829929837208.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P16342441795141431219

`A086665(n+1)+A280292(n+1)-1`
-/

namespace A023891.P16342441795141431219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086665 (n + 1) + (A280292 (n + 1) - 1)

end

end A023891.P16342441795141431219

namespace A023891

/-- `A086665(n+1)+A280292(n+1)-1` -/
def P16342441795141431219.Spec : Prop :=
  ∀ n, P16342441795141431219.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16342441795141431219.correct : P16342441795141431219.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P16342441795141431219.a, A023891.P8679455862173637145.a, A023890, A023890.P4514850295399263827.a, A086665, A086665.P3185455482541912894.a, A280292, A280292.P17147228295463227534.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-! ## A023891.P12202389208097979094

`A008472(n+1)+A367175(n+1)-1`
-/

namespace A023891.P12202389208097979094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1) + (A367175 (n + 1) - 1)

end

end A023891.P12202389208097979094

namespace A023891

/-- `A008472(n+1)+A367175(n+1)-1` -/
def P12202389208097979094.Spec : Prop :=
  ∀ n, P12202389208097979094.a n = A023891 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12202389208097979094.correct : P12202389208097979094.Spec := by
  intro n
  simp only [A023891, Nat.add_sub_cancel, A023891.P12202389208097979094.a, A023891.P8679455862173637145.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a, A367175, A367175.P9934287224977358039.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A023891

/-!
# A023893: Number of partitions of n into prime power parts (1 included); number of nonisomorphic Abelian subgroups of symmetric group S_n.

The programs for A023893, there is no canonical definition to state claims against.
-/

/-! ## A023893.P15190259384549991412

`∑[A023894(n)]`
-/

namespace A023893.P15190259384549991412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023894 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A023893.P15190259384549991412

/-! ## A023893.P3095496375354809717

`A023894(char[2]+n)+a(n-1)` with `a(0)=1`
-/

namespace A023893.P3095496375354809717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A023894 ((if ∃ j, f1 j = n then 1 else 0) + n) + a (n - 1)

end

end A023893.P3095496375354809717

/-! ## A023893.P8573128517130772606

`a(n-1)+A023894(n)+A000007(n)` with `a(0)=1`
-/

namespace A023893.P8573128517130772606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A023894 n + A000007 n)

end

end A023893.P8573128517130772606

/-! ## A023893.P11035891676024596973

`a(n-1)+A023894(n)+A000038(n)²` with `a(0)=1`
-/

namespace A023893.P11035891676024596973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A023894 n + A000038 n ^ 2)

end

end A023893.P11035891676024596973

/-! ## A023893.P13387692729448170248

`A023894(n)+a(n-1)-A057427(n)+1` with `a(0)=1`
-/

namespace A023893.P13387692729448170248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A023894 n + (a (n - 1) - A057427 n) + 1

end

end A023893.P13387692729448170248

/-! ## A023893.P15155387592174523420

`a(n-1)+A023894(n)%A068525(n+2)` with `a(0)=1`
-/

namespace A023893.P15155387592174523420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A023894 n) (A068525 (n + 2))

end

end A023893.P15155387592174523420

/-! ## A023893.P6365418026502873623

`a(n-1)+A023894(n)%A160999(n)` with `a(0)=1`
-/

namespace A023893.P6365418026502873623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A023894 n) (A160999 n)

end

end A023893.P6365418026502873623

/-!
# A023894: Number of partitions of n into prime power parts (1 excluded).

The programs for A023894, there is no canonical definition to state claims against.
-/

/-! ## A023894.P7306493309619288694

`A285799(n)-A025456(A185255(n))`
-/

namespace A023894.P7306493309619288694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285799 n - A025456 (A185255 n).toNat

end

end A023894.P7306493309619288694

/-! ## A023894.P1248757008003049286

`A285799(n)-A297155(A034461(n+1)!)`
-/

namespace A023894.P1248757008003049286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285799 n - A297155 (Nat.factorial (A034461 (n + 1)).toNat)

end

end A023894.P1248757008003049286

/-! ## A023894.P13282047703938459983

`A285799(n)-A185284(A094994(n))`
-/

namespace A023894.P13282047703938459983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285799 n - A185284 (A094994 n).toNat

end

end A023894.P13282047703938459983

/-! ## A023894.P15814840246892245937

`A285799(n)-A340998(A099597(n))`
-/

namespace A023894.P15814840246892245937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285799 n - A340998 ((A099597 n).toNat + 140)

end

end A023894.P15814840246892245937

/-!
# A023895: Number of partitions of n into composite parts.

The programs for A023895, there is no canonical definition to state claims against.
-/

/-! ## A023895.P3367714410193671074

`Δ[A222656(A002620(n))]+C(2, n+2)`
-/

namespace A023895.P3367714410193671074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.choose 2 (n + 2) : ℤ)

end

end A023895.P3367714410193671074

/-! ## A023895.P13795180283032478519

`A000007(n)+Δ[A222656(A002620(n))]`
-/

namespace A023895.P13795180283032478519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A023895.P13795180283032478519

/-! ## A023895.P11521636092461857173

`Δ[A222656(A002620(n))+A040000(n)]`
-/

namespace A023895.P11521636092461857173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023895.P11521636092461857173

/-! ## A023895.P12132110957310977167

`Δ[A222656(A002620(n))+A057427(n)]`
-/

namespace A023895.P12132110957310977167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023895.P12132110957310977167

/-! ## A023895.P12796059061776113856

`Δ[A222656(A002620(n))-A057428(n)]`
-/

namespace A023895.P12796059061776113856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023895.P12796059061776113856

/-! ## A023895.P4848179052146035542

`Δ[A222656(A002620(n))%A002604(n)]`
-/

namespace A023895.P4848179052146035542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222656 (A002620 n).toNat) (A002604 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023895.P4848179052146035542

/-! ## A023895.P5482800618417524562

`A036987(2*n)+Δ[A222656(A002620(n))]`
-/

namespace A023895.P5482800618417524562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n) + (f1 (n + 1) - f1 n)

end

end A023895.P5482800618417524562

/-! ## A023895.P13779122147366620177

`Δ[A222656(A002620(n))]^A019428(2*n)`
-/

namespace A023895.P13779122147366620177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A019428 (2 * n) : ℤ)

end

end A023895.P13779122147366620177

/-! ## A023895.P7836123863955046691

`A010051(2*(n+1))+Δ[A222656(A002620(n))]`
-/

namespace A023895.P7836123863955046691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * (n + 1)) + (f1 (n + 1) - f1 n)

end

end A023895.P7836123863955046691

/-! ## A023895.P11862576632870676113

`Δ[A222656(A002620(n))]-A008683(2*(n+1)²)`
-/

namespace A023895.P11862576632870676113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222656 (A002620 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A008683 (2 * (n + 1) ^ 2)

end

end A023895.P11862576632870676113

/-!
# A023896: Sum of positive integers in smallest positive reduced residue system modulo n. a(1) = 1 by convention.

The programs for A023896, the canonical program `A023896.P10594219463258781009` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A023896 has offset 1).

The definition of A023896 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A023896.P8314020091824171294

`A053818(n+1)*A175506(n+1)/A175505(n+1)`
-/

namespace A023896.P8314020091824171294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053818 (n + 1) * A175506 (n + 1) : ℚ) / (A175505 (n + 1) : ℚ)

end

end A023896.P8314020091824171294

namespace A023896

/-- `A053818(n+1)*A175506(n+1)/A175505(n+1)` -/
def P8314020091824171294.Spec : Prop :=
  ∀ n, P8314020091824171294.a n = (A023896 (n + 1) : ℚ)

end A023896

/-! ## A023896.P10594219463258781009

`ceil((n+1)*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]/2)`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A023896

/-- `ceil((n+1)*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]/2)` -/
def P10594219463258781009.Spec : Prop :=
  ∀ n, P10594219463258781009.a n = A023896 (n + 1)

theorem P10594219463258781009.correct : P10594219463258781009.Spec := by
  intro n
  simp only [A023896, Nat.add_sub_cancel]

end A023896

/-! ## A023896.P13289511339820178645

`round((n+1)*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]/2)`
-/

namespace A023896.P13289511339820178645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) / 2)

end

end A023896.P13289511339820178645

namespace A023896

/-- `round((n+1)*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]/2)` -/
def P13289511339820178645.Spec : Prop :=
  ∀ n, P13289511339820178645.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P11791602307690645581

`floor((1+(n+1)*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])/2)`
-/

namespace A023896.P11791602307690645581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + (n + 1 : ℚ) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))) / 2⌋

end

end A023896.P11791602307690645581

namespace A023896

/-- `floor((1+(n+1)*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])/2)` -/
def P11791602307690645581.Spec : Prop :=
  ∀ n, P11791602307690645581.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P18219418747229298801

`A109607(1+n)+1`
-/

namespace A023896.P18219418747229298801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109607 (1 + n) + 1

end

end A023896.P18219418747229298801

namespace A023896

/-- `A109607(1+n)+1` -/
def P18219418747229298801.Spec : Prop :=
  ∀ n, P18219418747229298801.a n = A023896 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18219418747229298801.correct : P18219418747229298801.Spec := by
  sequence_tactic Tactics.window7_closers_references [A023896] [A023896.P18219418747229298801.a, A023896.P10594219463258781009.f1, A023896.P10594219463258781009.f2, A023896.P10594219463258781009.a] [A109607, A109607.P12964960874719585389.a]

end A023896

/-! ## A023896.P17117087088890690867

`Δ[floor(A240877(n)/2)]`
-/

namespace A023896.P17117087088890690867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A240877 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A023896.P17117087088890690867

namespace A023896

/-- `Δ[floor(A240877(n)/2)]` -/
def P17117087088890690867.Spec : Prop :=
  ∀ n, P17117087088890690867.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P13563178547627232531

`floor(A046152(n+1)/2)`
-/

namespace A023896.P13563178547627232531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A046152 (n + 1) : ℚ) / 2⌋

end

end A023896.P13563178547627232531

namespace A023896

/-- `floor(A046152(n+1)/2)` -/
def P13563178547627232531.Spec : Prop :=
  ∀ n, P13563178547627232531.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P2429011964950715620

`ceil(A002618(n+1)/2)`
-/

namespace A023896.P2429011964950715620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A002618 (n + 1) : ℚ) / 2⌉

end

end A023896.P2429011964950715620

namespace A023896

/-- `ceil(A002618(n+1)/2)` -/
def P2429011964950715620.Spec : Prop :=
  ∀ n, P2429011964950715620.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P10235990653163168164

`ceil(A071118(n+1)/4)`
-/

namespace A023896.P10235990653163168164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A071118 (n + 1) : ℚ) / 4⌉

end

end A023896.P10235990653163168164

namespace A023896

/-- `ceil(A071118(n+1)/4)` -/
def P10235990653163168164.Spec : Prop :=
  ∀ n, P10235990653163168164.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P14202437580029341555

`A308474(n+1)/(n+1)²`
-/

namespace A023896.P14202437580029341555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A308474 (n + 1) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A023896.P14202437580029341555

namespace A023896

/-- `A308474(n+1)/(n+1)²` -/
def P14202437580029341555.Spec : Prop :=
  ∀ n, P14202437580029341555.a n = (A023896 (n + 1) : ℚ)

end A023896

/-! ## A023896.P7517267328286579222

`∑[n+1]-A067392(n+1)`
-/

namespace A023896.P7517267328286579222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A067392 (n + 1)

end

end A023896.P7517267328286579222

namespace A023896

/-- `∑[n+1]-A067392(n+1)` -/
def P7517267328286579222.Spec : Prop :=
  ∀ n, P7517267328286579222.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P13444949005629841027

`round((n+1)*Δ[A002088(n)]/2)`
-/

namespace A023896.P13444949005629841027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n + 1 : ℤ) * (f1 (n + 1) - f1 n) : ℚ) / 2)

end

end A023896.P13444949005629841027

namespace A023896

/-- `round((n+1)*Δ[A002088(n)]/2)` -/
def P13444949005629841027.Spec : Prop :=
  ∀ n, P13444949005629841027.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P14768089952202773290

`ceil((n+1)/2*A000010(n+1))`
-/

namespace A023896.P14768089952202773290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / 2 * (A000010 (n + 1) : ℚ)⌉

end

end A023896.P14768089952202773290

namespace A023896

/-- `ceil((n+1)/2*A000010(n+1))` -/
def P14768089952202773290.Spec : Prop :=
  ∀ n, P14768089952202773290.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P16670362417666584733

`ceil((n+1)*(A109606(n+1)+1)/2)`
-/

namespace A023896.P16670362417666584733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1 : ℤ) * (A109606 (n + 1) + 1) : ℚ) / 2⌉

end

end A023896.P16670362417666584733

namespace A023896

/-- `ceil((n+1)*(A109606(n+1)+1)/2)` -/
def P16670362417666584733.Spec : Prop :=
  ∀ n, P16670362417666584733.a n = A023896 (n + 1)

end A023896

/-! ## A023896.P13543879122341360296

`(n+1)/2*∑{d}[n+1, A008683(#)*((n+1)/#+1)]`
-/

namespace A023896.P13543879122341360296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (∑ d ∈ Nat.divisors (f1 n), (A008683 d : ℚ) * ((n + 1 : ℚ) / (d : ℚ) + 1))

end

end A023896.P13543879122341360296

namespace A023896

/-- `(n+1)/2*∑{d}[n+1, A008683(#)*((n+1)/#+1)]` -/
def P13543879122341360296.Spec : Prop :=
  ∀ n, P13543879122341360296.a n = (A023896 (n + 1) : ℚ)

end A023896

/-! ## A023896.P11520294050410170879

`A002618(n+1)/A040000(n)`
-/

namespace A023896.P11520294050410170879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002618 (n + 1) : ℚ) / (A040000 n : ℚ)

end

end A023896.P11520294050410170879

namespace A023896

/-- `A002618(n+1)/A040000(n)` -/
def P11520294050410170879.Spec : Prop :=
  ∀ n, P11520294050410170879.a n = (A023896 (n + 1) : ℚ)

end A023896

/-! ## A023896.P17489410509282546235

`A064400(n+1)/A040006(n)`
-/

namespace A023896.P17489410509282546235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064400 (n + 1) : ℚ) / (A040006 n : ℚ)

end

end A023896.P17489410509282546235

namespace A023896

/-- `A064400(n+1)/A040006(n)` -/
def P17489410509282546235.Spec : Prop :=
  ∀ n, P17489410509282546235.a n = (A023896 (n + 1) : ℚ)

end A023896

/-! ## A023896.P13656652859615862283

`A071118(n+1)/A040002(n)`
-/

namespace A023896.P13656652859615862283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071118 (n + 1) : ℚ) / (A040002 n : ℚ)

end

end A023896.P13656652859615862283

namespace A023896

/-- `A071118(n+1)/A040002(n)` -/
def P13656652859615862283.Spec : Prop :=
  ∀ n, P13656652859615862283.a n = (A023896 (n + 1) : ℚ)

end A023896

/-! ## A023896.P3774798869050631829

`A053191(n+1)/A103517(n)`
-/

namespace A023896.P3774798869050631829
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053191 (n + 1) : ℚ) / (A103517 n : ℚ)

end

end A023896.P3774798869050631829

namespace A023896

/-- `A053191(n+1)/A103517(n)` -/
def P3774798869050631829.Spec : Prop :=
  ∀ n, P3774798869050631829.a n = (A023896 (n + 1) : ℚ)

end A023896

/-! ## A023896.P18234064054450697739

`A000096(n)+1-A067392(n+1)`
-/

namespace A023896.P18234064054450697739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n + (1 - A067392 (n + 1))

end

end A023896.P18234064054450697739

namespace A023896

/-- `A000096(n)+1-A067392(n+1)` -/
def P18234064054450697739.Spec : Prop :=
  ∀ n, P18234064054450697739.a n = A023896 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18234064054450697739.correct : P18234064054450697739.Spec := by
  intro n
  simp only [A023896, Nat.add_sub_cancel, A023896.P18234064054450697739.a, A023896.P10594219463258781009.f1, A023896.P10594219463258781009.f2, A023896.P10594219463258781009.a, A000096, A000096.P6925830517264718723.a, A067392, A067392.P7533820900183805373.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A023896

/-!
# A023897: a(n) = sigma_1(k) / phi(k) where k = A020492(n) is the n-th balanced number.

The programs for A023897, there is no canonical definition to state claims against.
-/

/-! ## A023897.P3788307452845464308

`A147569(n+1)/A147570(n+1)`
-/

namespace A023897.P3788307452845464308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147569 (n + 1) : ℚ) / (A147570 (n + 1) : ℚ)

end

end A023897.P3788307452845464308

/-! ## A023897.P4981432497308199794

`∑{d}[A020492(n+1), #/A147570(n+1)]`
-/

namespace A023897.P4981432497308199794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℚ) / (A147570 (n + 1) : ℚ)

end

end A023897.P4981432497308199794

/-! ## A023897.P11176803516539023835

`A147569(n+1)/A000010(A020492(n+1))`
-/

namespace A023897.P11176803516539023835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147569 (n + 1) : ℚ) / (A000010 (A020492 (n + 1)).toNat : ℚ)

end

end A023897.P11176803516539023835

/-! ## A023897.P10541108611207573913

`A000203(A020492(n+1))/A147570(n+1)`
-/

namespace A023897.P10541108611207573913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (A020492 (n + 1)).toNat : ℚ) / (A147570 (n + 1) : ℚ)

end

end A023897.P10541108611207573913

/-! ## A023897.P2019643746480905145

`A147569(n+1)/A132952(lcm(2, A020492(n+1)))`
-/

namespace A023897.P2019643746480905145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147569 (n + 1) : ℚ) / (A132952 (Int.lcm 2 (A020492 (n + 1))) : ℚ)

end

end A023897.P2019643746480905145

/-! ## A023897.P2397169275023017966

`A070032(A020492(n+1))`
-/

namespace A023897.P2397169275023017966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070032 (A020492 (n + 1)).toNat

end

end A023897.P2397169275023017966

/-! ## A023897.P15784213031841177438

`A289336(A020492(2*n+1-n))`
-/

namespace A023897.P15784213031841177438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289336 (A020492 (2 * n + 1 - n)).toNat

end

end A023897.P15784213031841177438

/-!
# A023898: Numbers whose divisor balance is an integer.

The programs for A023898, there is no canonical definition to state claims against.
-/

/-! ## A023898.P4512848704835138772

`eq[A126760(n), A374438(A246661(n))]`
-/

namespace A023898.P4512848704835138772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126760 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374438 (A246661 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023898.P4512848704835138772

/-! ## A023898.P4115387886555160061

`eq[A036555(n), A218800(n)]`
-/

namespace A023898.P4115387886555160061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036555 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023898.P4115387886555160061

/-! ## A023898.P14292143033307366365

`eq[A126760(n), A384883(n)]`
-/

namespace A023898.P14292143033307366365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126760 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384883 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023898.P14292143033307366365

/-! ## A023898.P1282871222198655822

`eq[A000120(3*n), A218800(n)]`
-/

namespace A023898.P1282871222198655822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A023898.P1282871222198655822

/-! ## A023898.P9413652219684316301

`∩[A010443(n+1), A097273(n+1)]`
-/

namespace A023898.P9413652219684316301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010443 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A023898.P9413652219684316301

