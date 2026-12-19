import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A153903: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 1 one in any 4 X 4 X 4 subtriangle.

The programs for A153903, there is no canonical definition to state claims against.
-/

/-! ## A153903.P13953735795086308216

`A363708(A153955(n))`
-/

namespace A153903.P13953735795086308216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363708 (A153955 n).toNat

end

end A153903.P13953735795086308216

/-! ## A153903.P14633510901437791231

`A091696(n+1)-A001222(n!)`
-/

namespace A153903.P14633510901437791231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091696 (n + 1) - A001222 (Nat.factorial n)

end

end A153903.P14633510901437791231

/-! ## A153903.P6274155824012258592

`A333766(n)+A003263(A122446(n))`
-/

namespace A153903.P6274155824012258592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333766 n + A003263 (A122446 n).toNat

end

end A153903.P6274155824012258592

/-! ## A153903.P15899357498797029291

`A030227(n)+A010060(A283108(n+1))`
-/

namespace A153903.P15899357498797029291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030227 n + A010060 (A283108 (n + 1)).toNat

end

end A153903.P15899357498797029291

/-!
# A153906: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 1 one in any 5 X 5 X 5 subtriangle.

The programs for A153906, there is no canonical definition to state claims against.
-/

/-! ## A153906.P3572485381819381995

`Δ[A179182(a(n-1)+2)]` with `a(0)=1, a(1)=2`
-/

namespace A153906.P3572485381819381995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A179182 (f1 (n - 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153906.P3572485381819381995

/-! ## A153906.P9697990158256036327

`A001221(A126371(n))+A000048(n)`
-/

namespace A153906.P9697990158256036327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A126371 n).toNat + A000048 n

end

end A153906.P9697990158256036327

/-! ## A153906.P3945757904244321040

`A303378(A164219(n)+A130938(n))`
-/

namespace A153906.P3945757904244321040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303378 (A164219 n + A130938 n).toNat

end

end A153906.P3945757904244321040

/-! ## A153906.P8606511325894978006

`A001611(n)-A063962(A000108(n))`
-/

namespace A153906.P8606511325894978006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - A063962 (A000108 n).toNat

end

end A153906.P8606511325894978006

/-!
# A153907: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 1 one in any 5 X 5 X 5 subtriangle.

The programs for A153907, there is no canonical definition to state claims against.
-/

/-! ## A153907.P9139005572520557896

`∑{e}[A332647(A153905(n)), #]`
-/

namespace A153907.P9139005572520557896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332647 (A153905 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A153907.P9139005572520557896

/-! ## A153907.P10842577648604416226

`A306922(record[A197782(n+1)])`
-/

namespace A153907.P10842577648604416226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306922 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A153907.P10842577648604416226

/-! ## A153907.P17752636450140964150

`A096492(A128166(n+1)+1)`
-/

namespace A153907.P17752636450140964150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096492 (A128166 (n + 1) + 1).toNat

end

end A153907.P17752636450140964150

/-! ## A153907.P4016301358038084321

`A239114(∑[∑[A239142(3*n+5)]])`
-/

namespace A153907.P4016301358038084321
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239142 (3 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239114 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A153907.P4016301358038084321

/-! ## A153907.P8747714454284417883

`A066099(A382574(n)+A084749(n+1))`
-/

namespace A153907.P8747714454284417883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A382574 n + A084749 (n + 1)).toNat

end

end A153907.P8747714454284417883

/-!
# A153909: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 2 ones in any 2 X 2 X 2 subtriangle.

The programs for A153909, there is no canonical definition to state claims against.
-/

/-! ## A153909.P14031331526151954709

`A092689(a(n-1)+n)+a(n-1)` with `a(0)=1`
-/

namespace A153909.P14031331526151954709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A092689 (a (n - 1) + (n : ℤ)).toNat + a (n - 1)

end

end A153909.P14031331526151954709

/-! ## A153909.P6563166996855644950

`A333778(A245388(2+n))`
-/

namespace A153909.P6563166996855644950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333778 (A245388 (2 + n)).toNat

end

end A153909.P6563166996855644950

/-!
# A153913: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 2 ones in any 3 X 3 X 3 subtriangle.

The programs for A153913, there is no canonical definition to state claims against.
-/

/-! ## A153913.P15851113350018422920

`∏{p}[A292595(A002721(n)), #]`
-/

namespace A153913.P15851113350018422920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292595 (A002721 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A153913.P15851113350018422920

/-!
# A153915: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 2 ones in any 4 X 4 X 4 subtriangle.

The programs for A153915, there is no canonical definition to state claims against.
-/

/-! ## A153915.P11443338231175853364

`A066888(A206949(n))+A048673(n+1)`
-/

namespace A153915.P11443338231175853364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066888 (A206949 n).toNat + A048673 (n + 1)

end

end A153915.P11443338231175853364

/-!
# A153921: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 3 ones in any 3 X 3 X 3 subtriangle.

The programs for A153921, there is no canonical definition to state claims against.
-/

/-! ## A153921.P3396836074699018786

`A117193(A022554(2*n+1)+A005316(n))`
-/

namespace A153921.P3396836074699018786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117193 (A022554 (2 * n + 1) + A005316 n).toNat

end

end A153921.P3396836074699018786

/-! ## A153921.P9326825129919105795

`A071073(a(n-1))+1` with `a(0)=1, a(1)=2`
-/

namespace A153921.P9326825129919105795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A071073 (a (n - 1)).toNat + 1

end

end A153921.P9326825129919105795

/-!
# A153922: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 3 ones in any 3 X 3 X 3 subtriangle.

The programs for A153922, there is no canonical definition to state claims against.
-/

/-! ## A153922.P11567747834268583427

`A193592(A000110(n))+A064173(n+1)`
-/

namespace A153922.P11567747834268583427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (A000110 n).toNat + A064173 (n + 1)

end

end A153922.P11567747834268583427

/-! ## A153922.P8540382129431337242

`A193592(A287279(n))+A064173(n+1)`
-/

namespace A153922.P8540382129431337242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (A287279 n).toNat + A064173 (n + 1)

end

end A153922.P8540382129431337242

/-! ## A153922.P15998691481441683695

`A071626(A132050(n+1)+A056239(n+4))`
-/

namespace A153922.P15998691481441683695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071626 (A132050 (n + 1) + A056239 (n + 4)).toNat

end

end A153922.P15998691481441683695

/-!
# A153925: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 3 ones in any 4 X 4 X 4 subtriangle.

The programs for A153925, there is no canonical definition to state claims against.
-/

/-! ## A153925.P7663147505034235596

`A380298(A364605(2*n+3)+A000108(n))-A297816(n+1)`
-/

namespace A153925.P7663147505034235596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380298 (A364605 (2 * n + 3) + A000108 n).toNat - A297816 (n + 1)

end

end A153925.P7663147505034235596

/-!
# A153926: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with no more than 3 ones in any 5 X 5 X 5 subtriangle.

The programs for A153926, there is no canonical definition to state claims against.
-/

/-! ## A153926.P10508090137941529677

`A051889(∑{d}[∑[A030277(n+1)], #])`
-/

namespace A153926.P10508090137941529677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030277 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A153926.P10508090137941529677

/-! ## A153926.P9724742006908789883

`A135646(A287170(3*n+5)+A056654(n+1))`
-/

namespace A153926.P9724742006908789883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135646 (A287170 (3 * n + 5) + A056654 (n + 1)).toNat

end

end A153926.P9724742006908789883

/-!
# A153930: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 4 ones in any 3 X 3 X 3 subtriangle.

The programs for A153930, there is no canonical definition to state claims against.
-/

/-! ## A153930.P4838041762339616194

`A114393(A114509(n))+n`
-/

namespace A153930.P4838041762339616194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114393 (A114509 n).toNat + (n : ℤ)

end

end A153930.P4838041762339616194

/-! ## A153930.P151094184244754491

`record[∑[A333773(A340600(n))]]`
-/

namespace A153930.P151094184244754491
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333773 (A340600 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153930.P151094184244754491

/-!
# A153933: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 4 ones in any 4 X 4 X 4 subtriangle.

The programs for A153933, there is no canonical definition to state claims against.
-/

/-! ## A153933.P4870618323947144050

`A277488(A150939(n+1))`
-/

namespace A153933.P4870618323947144050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277488 (A150939 (n + 1)).toNat

end

end A153933.P4870618323947144050

/-! ## A153933.P18152330876325767141

`A065365(A002110(n))+n`
-/

namespace A153933.P18152330876325767141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065365 (A002110 n).toNat + (n : ℤ)

end

end A153933.P18152330876325767141

/-!
# A153934: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 4 ones in any 4 X 4 X 4 subtriangle.

The programs for A153934, there is no canonical definition to state claims against.
-/

/-! ## A153934.P16509478567460648398

`A229028(A279060(n)+A000837(n))`
-/

namespace A153934.P16509478567460648398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229028 (A279060 n + A000837 n).toNat

end

end A153934.P16509478567460648398

/-!
# A153937: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 4 ones in any 5 X 5 X 5 subtriangle.

The programs for A153937, there is no canonical definition to state claims against.
-/

/-! ## A153937.P14014347184384168911

`A252649(A153946(n))`
-/

namespace A153937.P14014347184384168911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252649 (A153946 n).toNat

end

end A153937.P14014347184384168911

/-!
# A153939: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 5 ones in any 3 X 3 X 3 subtriangle.

The programs for A153939, there is no canonical definition to state claims against.
-/

/-! ## A153939.P9851138726752422957

`record[A008618(2*a(n-1)+(2^(n-1)-1)*a(n-2))]` with `a(0)=1, a(1)=0`
-/

namespace A153939.P9851138726752422957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  A008618 (SequenceMachineLib.roundAway ((2 * f1 (n - 1) : ℚ) + ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1) * (f1 (n - 2) : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153939.P9851138726752422957

/-! ## A153939.P3128087332709356072

`A136129(A385089(n+1))`
-/

namespace A153939.P3128087332709356072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136129 (A385089 (n + 1)).toNat

end

end A153939.P3128087332709356072

/-!
# A153942: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 5 ones in any 4 X 4 X 4 subtriangle.

The programs for A153942, there is no canonical definition to state claims against.
-/

/-! ## A153942.P4139301127228874226

`A130264(A072790(n)+1)`
-/

namespace A153942.P4139301127228874226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130264 (A072790 n + 1).toNat

end

end A153942.P4139301127228874226

/-!
# A153944: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with no more than 5 ones in any 5 X 5 X 5 subtriangle.

The programs for A153944, there is no canonical definition to state claims against.
-/

/-! ## A153944.P17891142022616484773

`A003051(A000040(n+1)+Δ[A324234(n+1)])`
-/

namespace A153944.P17891142022616484773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324234 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003051 (A000040 (n + 1) + (f1 (n + 1) - f1 n)).toNat

end

end A153944.P17891142022616484773

/-!
# A153945: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 5 ones in any 5 X 5 X 5 subtriangle.

The programs for A153945, there is no canonical definition to state claims against.
-/

/-! ## A153945.P12568680924088497887

`A111338(a(n-1)+5)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A153945.P12568680924088497887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  A111338 (a (n - 1) + 5).toNat

end

end A153945.P12568680924088497887

/-! ## A153945.P7035178081101471950

`A198193(A101338(n))`
-/

namespace A153945.P7035178081101471950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198193 (A101338 n).toNat

end

end A153945.P7035178081101471950

/-!
# A153948: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 6 ones in any 4 X 4 X 4 subtriangle.

The programs for A153948, there is no canonical definition to state claims against.
-/

/-! ## A153948.P432491845238932348

`A098968(A165433(n+1))`
-/

namespace A153948.P432491845238932348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098968 (A165433 (n + 1)).toNat

end

end A153948.P432491845238932348

/-! ## A153948.P17172965729696367429

`∑[A114536(A000108(n+2))]`
-/

namespace A153948.P17172965729696367429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114536 (A000108 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153948.P17172965729696367429

/-!
# A153951: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 6 ones in any 5 X 5 X 5 subtriangle.

The programs for A153951, there is no canonical definition to state claims against.
-/

/-! ## A153951.P7955229264140781927

`A024417(A356270(n))`
-/

namespace A153951.P7955229264140781927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A356270 n).toNat

end

end A153951.P7955229264140781927

/-! ## A153951.P6963204971670201117

`∑[A303845(A292932(n))]`
-/

namespace A153951.P6963204971670201117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303845 (A292932 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153951.P6963204971670201117

/-!
# A153953: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with no more than 7 ones in any 4 X 4 X 4 subtriangle.

The programs for A153953, there is no canonical definition to state claims against.
-/

/-! ## A153953.P17694211898052215420

`A342765(A000961((char[1]+n)!))`
-/

namespace A153953.P17694211898052215420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342765 (A000961 (Nat.factorial ((if ∃ j, f1 j = n then 1 else 0) + n))).toNat

end

end A153953.P17694211898052215420

/-! ## A153953.P719814237757650208

`A347625(A011782(n)-A164116(n))`
-/

namespace A153953.P719814237757650208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347625 (A011782 n - A164116 n).toNat

end

end A153953.P719814237757650208

/-! ## A153953.P7244954894437137757

`A002635(A001576(n)-A170950(n+1))`
-/

namespace A153953.P7244954894437137757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 (A001576 n - A170950 (n + 1)).toNat

end

end A153953.P7244954894437137757

/-!
# A153954: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 7 ones in any 4 X 4 X 4 subtriangle.

The programs for A153954, there is no canonical definition to state claims against.
-/

/-! ## A153954.P5239669182708400185

`abs(∑[A349382(A182966(n))])`
-/

namespace A153954.P5239669182708400185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349382 (A182966 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A153954.P5239669182708400185

/-! ## A153954.P16588179785510207897

`record[A280057(∑[A056921(n)])]`
-/

namespace A153954.P16588179785510207897
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056921 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280057 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153954.P16588179785510207897

/-!
# A153957: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 7 ones in any 5 X 5 X 5 subtriangle.

The programs for A153957, there is no canonical definition to state claims against.
-/

/-! ## A153957.P8312509068352333209

`A181831(2^n)+2^n`
-/

namespace A153957.P8312509068352333209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181831 (2 ^ n) + (2 ^ n : ℤ)

end

end A153957.P8312509068352333209

/-!
# A153959: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with no more than 8 ones in any 4 X 4 X 4 subtriangle.

The programs for A153959, there is no canonical definition to state claims against.
-/

/-! ## A153959.P14878706717971915560

`A182210(or(A079120(n), A247740(n)))`
-/

namespace A153959.P14878706717971915560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182210 (Int.lor (A079120 n) (A247740 n)).toNat

end

end A153959.P14878706717971915560

/-! ## A153959.P7045766104276324799

`A000720(A099952(n+1)+A051717(n))`
-/

namespace A153959.P7045766104276324799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A099952 (n + 1) + A051717 n).toNat

end

end A153959.P7045766104276324799

/-! ## A153959.P12155152743390086914

`A274641(A373668(n)+A195993(n+1))`
-/

namespace A153959.P12155152743390086914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274641 (A373668 n + A195993 (n + 1)).toNat

end

end A153959.P12155152743390086914

/-!
# A153960: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 8 ones in any 4 X 4 X 4 subtriangle.

The programs for A153960, there is no canonical definition to state claims against.
-/

/-! ## A153960.P15355581352578257444

`A008619(∏[A244154(n)])`
-/

namespace A153960.P15355581352578257444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244154 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A153960.P15355581352578257444

/-! ## A153960.P17879229807250289063

`A133622(∏[A244154(n)])`
-/

namespace A153960.P17879229807250289063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244154 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A153960.P17879229807250289063

/-!
# A153963: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 8 ones in any 5 X 5 X 5 subtriangle.

The programs for A153963, there is no canonical definition to state claims against.
-/

/-! ## A153963.P14353832739776207833

`∑[A126207(A086348(n))]`
-/

namespace A153963.P14353832739776207833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126207 (A086348 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153963.P14353832739776207833

/-! ## A153963.P4168362222014637707

`A227759(A015892(n+1))`
-/

namespace A153963.P4168362222014637707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227759 (A015892 (n + 1)).toNat

end

end A153963.P4168362222014637707

/-!
# A153965: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with no more than 9 ones in any 4 X 4 X 4 subtriangle.

The programs for A153965, there is no canonical definition to state claims against.
-/

/-! ## A153965.P3064434386733506147

`A002487(n)+A002487(A036733(n))`
-/

namespace A153965.P3064434386733506147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 n + A002487 (A036733 n).toNat

end

end A153965.P3064434386733506147

/-! ## A153965.P5014807075068309678

`A240769(A000262(n))+A006257(n)`
-/

namespace A153965.P5014807075068309678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240769 (A000262 n).toNat + A006257 n

end

end A153965.P5014807075068309678

/-! ## A153965.P14767067209726525842

`A087061(A258498(n)+A191791(2*n))`
-/

namespace A153965.P14767067209726525842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087061 (A258498 n + A191791 (2 * n)).toNat

end

end A153965.P14767067209726525842

/-!
# A153966: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 9 ones in any 4 X 4 X 4 subtriangle.

The programs for A153966, there is no canonical definition to state claims against.
-/

/-! ## A153966.P1151083612325394905

`A214701(A069782(∏[2^ceil(n/2)]))`
-/

namespace A153966.P1151083612325394905
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214701 (A069782 (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j)).toNat).toNat

end

end A153966.P1151083612325394905

/-! ## A153966.P8917259626122895721

`A110526(n)+A110495(A110497(n+1))`
-/

namespace A153966.P8917259626122895721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110526 n + A110495 (A110497 (n + 1)).toNat

end

end A153966.P8917259626122895721

/-!
# A153967: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 9 ones in any 4 X 4 X 4 subtriangle.

The programs for A153967, there is no canonical definition to state claims against.
-/

/-! ## A153967.P7994147800127060808

`A080054(n)+A033109(A000142(n))`
-/

namespace A153967.P7994147800127060808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080054 n + A033109 (A000142 n).toNat

end

end A153967.P7994147800127060808

/-! ## A153967.P18056032623209097195

`A035486(A103941(n)+A004525(n))`
-/

namespace A153967.P18056032623209097195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035486 (A103941 n + A004525 n).toNat

end

end A153967.P18056032623209097195

/-! ## A153967.P1022440582408041264

`A168201(A295370(n))+A116637(n)`
-/

namespace A153967.P1022440582408041264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168201 (A295370 n).toNat + A116637 n

end

end A153967.P1022440582408041264

/-! ## A153967.P3156583191298525108

`A271775(A121157(n)+A062132(n+1))`
-/

namespace A153967.P3156583191298525108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271775 (A121157 (n + 10) + A062132 (n + 1)).toNat

end

end A153967.P3156583191298525108

/-!
# A153969: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 9 ones in any 5 X 5 X 5 subtriangle.

The programs for A153969, there is no canonical definition to state claims against.
-/

/-! ## A153969.P5866195825142993094

`A141494(n+1)-A049830(n+1)`
-/

namespace A153969.P5866195825142993094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141494 (n + 1) - A049830 (n + 1)

end

end A153969.P5866195825142993094

/-! ## A153969.P2600471479084750314

`A347657(2^n)+A122461(n+1)`
-/

namespace A153969.P2600471479084750314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347657 (2 ^ n) + A122461 (n + 1)

end

end A153969.P2600471479084750314

/-!
# A153972: a(n) = 2^n + 6.

The programs for A153972, the canonical program `A153972.P197572763491864962` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153972 has offset 0).

The definition of A153972 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n+6` (program `A153972.P197572763491864962`, by `A153972.P197572763491864962.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153972.P197572763491864962

`2^n+6`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153972

/-- `2^n+6` -/
def P197572763491864962.Spec : Prop :=
  ∀ n, (P197572763491864962.a n : ℤ) = A153972 n

theorem P197572763491864962.correct : P197572763491864962.Spec := by
  intro n
  simp only [A153972]

end A153972

/-!
# A153973: a(n) = 3*a(n-1) - 2*a(n-2), with a(1) = 9, a(2) = 12.

The programs for A153973, the canonical program `A153973.P5587284679870194719` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153973 has offset 1).

The definition of A153973 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-2*a(n-2)` (program `A153973.P5587284679870194719`, by `A153973.P5587284679870194719.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153973.P8336517107602105147

`ogf((9-15x)/(1-3x+2x^2))`
-/

namespace A153973.P8336517107602105147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -15] [1, -3, 2] n

end

end A153973.P8336517107602105147

namespace A153973

/-- `ogf((9-15x)/(1-3x+2x^2))` -/
def P8336517107602105147.Spec : Prop :=
  ∀ n, P8336517107602105147.a n = A153973 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8336517107602105147.correct : P8336517107602105147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A153973, Nat.add_sub_cancel, A153973.P8336517107602105147.a, A153973.P5587284679870194719.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A153973

/-! ## A153973.P16107676969195801131

`3/2*(4+2^(n+1))`
-/

namespace A153973.P16107676969195801131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (4 + 2 ^ (n + 1) : ℚ)

end

end A153973.P16107676969195801131

namespace A153973

/-- `3/2*(4+2^(n+1))` -/
def P16107676969195801131.Spec : Prop :=
  ∀ n, P16107676969195801131.a n = (A153973 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16107676969195801131.correct : P16107676969195801131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A153973, Nat.add_sub_cancel, A153973.P16107676969195801131.a, A153973.P5587284679870194719.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A153973, Nat.add_sub_cancel, A153973.P16107676969195801131.a, A153973.P5587284679870194719.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A153973

/-! ## A153973.P5587284679870194719

`3*a(n-1)-2*a(n-2)` with `a(0)=9, a(1)=12`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153973

/-- `3*a(n-1)-2*a(n-2)` -/
def P5587284679870194719.Spec : Prop :=
  ∀ n, P5587284679870194719.a n = A153973 (n + 1)

theorem P5587284679870194719.correct : P5587284679870194719.Spec := by
  intro n
  simp only [A153973, Nat.add_sub_cancel]

end A153973

/-! ## A153973.P1957286405758217798

`lcm(3, 2^n)+6`
-/

namespace A153973.P1957286405758217798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (2 ^ n) + 6

end

end A153973.P1957286405758217798

namespace A153973

/-- `lcm(3, 2^n)+6` -/
def P1957286405758217798.Spec : Prop :=
  ∀ n, (P1957286405758217798.a n : ℤ) = A153973 (n + 1)

end A153973

/-! ## A153973.P8410229253593194439

`2*(a(n-1)-3)` with `a(0)=9`
-/

namespace A153973.P8410229253593194439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  2 * (a (n - 1) - 3)

end

end A153973.P8410229253593194439

namespace A153973

/-- `2*(a(n-1)-3)` -/
def P8410229253593194439.Spec : Prop :=
  ∀ n, P8410229253593194439.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8410229253593194439.correct : P8410229253593194439.Spec := by
  sequence_tactic Tactics.keepers_merged [A153973] [A153973.P8410229253593194439.a, A153973.P5587284679870194719.a] []

end A153973

/-! ## A153973.P467325654725502248

`a(n-1)+a(n-1)-6` with `a(0)=9`
-/

namespace A153973.P467325654725502248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  a (n - 1) + (a (n - 1) - 6)

end

end A153973.P467325654725502248

namespace A153973

/-- `a(n-1)+a(n-1)-6` -/
def P467325654725502248.Spec : Prop :=
  ∀ n, P467325654725502248.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P467325654725502248.correct : P467325654725502248.Spec := by
  sequence_tactic Tactics.keepers_merged [A153973] [A153973.P467325654725502248.a, A153973.P5587284679870194719.a] []

end A153973

/-! ## A153973.P1550398875248870825

`a(n-1)-(6-a(n-1))` with `a(0)=9`
-/

namespace A153973.P1550398875248870825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  a (n - 1) - (6 - a (n - 1))

end

end A153973.P1550398875248870825

namespace A153973

/-- `a(n-1)-(6-a(n-1))` -/
def P1550398875248870825.Spec : Prop :=
  ∀ n, P1550398875248870825.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1550398875248870825.correct : P1550398875248870825.Spec := by
  sequence_tactic Tactics.keepers_merged [A153973] [A153973.P1550398875248870825.a, A153973.P5587284679870194719.a] []

end A153973

/-! ## A153973.P16470943070164683142

`A164094(n)+4`
-/

namespace A153973.P16470943070164683142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164094 n + 4

end

end A153973.P16470943070164683142

namespace A153973

/-- `A164094(n)+4` -/
def P16470943070164683142.Spec : Prop :=
  ∀ n, P16470943070164683142.a n = A153973 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P16470943070164683142.correct : P16470943070164683142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A153973, Nat.add_sub_cancel, A153973.P16470943070164683142.a, A153973.P5587284679870194719.a, A164094, A164094.P5637307154488565271.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A153973, Nat.add_sub_cancel, A153973.P16470943070164683142.a, A153973.P5587284679870194719.a, A164094, A164094.P5637307154488565271.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A153973

/-! ## A153973.P17170709904464198402

`A181565(n)+5`
-/

namespace A153973.P17170709904464198402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181565 n + 5

end

end A153973.P17170709904464198402

namespace A153973

/-- `A181565(n)+5` -/
def P17170709904464198402.Spec : Prop :=
  ∀ n, P17170709904464198402.a n = A153973 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17170709904464198402.correct : P17170709904464198402.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A153973, Nat.add_sub_cancel, A153973.P17170709904464198402.a, A153973.P5587284679870194719.a, A181565, A181565.P8755880695475505405.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A153973, Nat.add_sub_cancel, A153973.P17170709904464198402.a, A153973.P5587284679870194719.a, A181565, A181565.P8755880695475505405.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A153973

/-! ## A153973.P3397316539450565981

`6+A007283(n)`
-/

namespace A153973.P3397316539450565981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 + A007283 n

end

end A153973.P3397316539450565981

namespace A153973

/-- `6+A007283(n)` -/
def P3397316539450565981.Spec : Prop :=
  ∀ n, P3397316539450565981.a n = A153973 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3397316539450565981.correct : P3397316539450565981.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A153973, Nat.add_sub_cancel, A153973.P3397316539450565981.a, A153973.P5587284679870194719.a, A007283, A007283.P7218590649391847614.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A153973, Nat.add_sub_cancel, A153973.P3397316539450565981.a, A153973.P5587284679870194719.a, A007283, A007283.P7218590649391847614.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A153973

/-! ## A153973.P12279348201332902372

`A153893(n)+7`
-/

namespace A153973.P12279348201332902372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 n + 7

end

end A153973.P12279348201332902372

namespace A153973

/-- `A153893(n)+7` -/
def P12279348201332902372.Spec : Prop :=
  ∀ n, P12279348201332902372.a n = A153973 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12279348201332902372.correct : P12279348201332902372.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A153973, Nat.add_sub_cancel, A153973.P12279348201332902372.a, A153973.P5587284679870194719.a, A153893, A153893.P14487975062432883580.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A153973, Nat.add_sub_cancel, A153973.P12279348201332902372.a, A153973.P5587284679870194719.a, A153893, A153893.P14487975062432883580.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A153973

/-! ## A153973.P4027526476196217385

`A033484(n)+8`
-/

namespace A153973.P4027526476196217385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 n + 8

end

end A153973.P4027526476196217385

namespace A153973

/-- `A033484(n)+8` -/
def P4027526476196217385.Spec : Prop :=
  ∀ n, P4027526476196217385.a n = A153973 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P4027526476196217385.correct : P4027526476196217385.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A153973, Nat.add_sub_cancel, A153973.P4027526476196217385.a, A153973.P5587284679870194719.a, A033484, A033484.P10856640375789116383.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A153973, Nat.add_sub_cancel, A153973.P4027526476196217385.a, A153973.P5587284679870194719.a, A033484, A033484.P10856640375789116383.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A153973

/-! ## A153973.P12790928650074784769

`∑[A042950(n)]+7`
-/

namespace A153973.P12790928650074784769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7

end

end A153973.P12790928650074784769

namespace A153973

/-- `∑[A042950(n)]+7` -/
def P12790928650074784769.Spec : Prop :=
  ∀ n, P12790928650074784769.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12790928650074784769.correct : P12790928650074784769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153973] [A153973.P12790928650074784769.f1, A153973.P12790928650074784769.a, A153973.P5587284679870194719.a] [A042950, A042950.P4347672096873643109.a]

end A153973

/-! ## A153973.P7855103739975074357

`A003461(n+1)+2`
-/

namespace A153973.P7855103739975074357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003461 (n + 1) + 2

end

end A153973.P7855103739975074357

namespace A153973

/-- `A003461(n+1)+2` -/
def P7855103739975074357.Spec : Prop :=
  ∀ n, P7855103739975074357.a n = A153973 (n + 1)

end A153973

/-! ## A153973.P11690264157598513972

`A209724(2*(n+1))`
-/

namespace A153973.P11690264157598513972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209724 (2 * (n + 1))

end

end A153973.P11690264157598513972

namespace A153973

/-- `A209724(2*(n+1))` -/
def P11690264157598513972.Spec : Prop :=
  ∀ n, P11690264157598513972.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11690264157598513972.correct : P11690264157598513972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153973] [A153973.P11690264157598513972.a, A153973.P5587284679870194719.a] [A209724, A209724.P8347883322755834197.a]

end A153973

/-! ## A153973.P2619842055046021250

`A004119(n+1)+5`
-/

namespace A153973.P2619842055046021250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004119 (n + 1) + 5

end

end A153973.P2619842055046021250

namespace A153973

/-- `A004119(n+1)+5` -/
def P2619842055046021250.Spec : Prop :=
  ∀ n, P2619842055046021250.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2619842055046021250.correct : P2619842055046021250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153973] [A153973.P2619842055046021250.a, A153973.P5587284679870194719.a] [A004119, A004119.P13776656003286862494.a]

end A153973

/-! ## A153973.P5264585404897480038

`A003945(n+1)+6`
-/

namespace A153973.P5264585404897480038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 (n + 1) + 6

end

end A153973.P5264585404897480038

namespace A153973

/-- `A003945(n+1)+6` -/
def P5264585404897480038.Spec : Prop :=
  ∀ n, P5264585404897480038.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5264585404897480038.correct : P5264585404897480038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153973] [A153973.P5264585404897480038.a, A153973.P5587284679870194719.a] [A003945, A003945.P12788170286662564492.a]

end A153973

/-! ## A153973.P7050113817184674341

`A042950(n+1)+6`
-/

namespace A153973.P7050113817184674341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 (n + 1) + 6

end

end A153973.P7050113817184674341

namespace A153973

/-- `A042950(n+1)+6` -/
def P7050113817184674341.Spec : Prop :=
  ∀ n, P7050113817184674341.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7050113817184674341.correct : P7050113817184674341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153973] [A153973.P7050113817184674341.a, A153973.P5587284679870194719.a] [A042950, A042950.P4347672096873643109.a]

end A153973

/-! ## A153973.P10240705300479568881

`A103204(n+2)+5`
-/

namespace A153973.P10240705300479568881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103204 (n + 2) + 5

end

end A153973.P10240705300479568881

namespace A153973

/-- `A103204(n+2)+5` -/
def P10240705300479568881.Spec : Prop :=
  ∀ n, P10240705300479568881.a n = A153973 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10240705300479568881.correct : P10240705300479568881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153973] [A153973.P10240705300479568881.a, A153973.P5587284679870194719.a] [A103204, A103204.P2797031779180736580.a]

end A153973

/-! ## A153973.P14835055000662975664

`3*A000051(n)+3`
-/

namespace A153973.P14835055000662975664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000051 n + 3

end

end A153973.P14835055000662975664

namespace A153973

/-- `3*A000051(n)+3` -/
def P14835055000662975664.Spec : Prop :=
  ∀ n, P14835055000662975664.a n = A153973 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P14835055000662975664.correct : P14835055000662975664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A153973, Nat.add_sub_cancel, A153973.P14835055000662975664.a, A153973.P5587284679870194719.a, A000051, A000051.P14067217022188782580.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A153973, Nat.add_sub_cancel, A153973.P14835055000662975664.a, A153973.P5587284679870194719.a, A000051, A000051.P14067217022188782580.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A153973

/-!
# A153974: Numbers n such that n^3 - 3 is prime.

The programs for A153974, there is no canonical definition to state claims against.
-/

/-! ## A153974.P8952659402730568220

`2*A241808(1+n)`
-/

namespace A153974.P8952659402730568220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A241808 (1 + n)

end

end A153974.P8952659402730568220

/-! ## A153974.P366861167685493960

`A241808(n+1)+A241808(n+1)`
-/

namespace A153974.P366861167685493960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1) + A241808 (n + 1)

end

end A153974.P366861167685493960

/-! ## A153974.P15187083773154695333

`record[2*A241808(A133310(n))]`
-/

namespace A153974.P15187083773154695333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A241808 (A133310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153974.P15187083773154695333

/-! ## A153974.P11558497365149994086

`record[2*A241808(A152271(n))]`
-/

namespace A153974.P11558497365149994086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A241808 (A152271 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153974.P11558497365149994086

/-! ## A153974.P17283355440829851196

`A004277(A241808(n+1))`
-/

namespace A153974.P17283355440829851196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A241808 (n + 1)).toNat

end

end A153974.P17283355440829851196

/-! ## A153974.P10097141098009752500

`A005843(A241808(1-(n-A005843(n))))`
-/

namespace A153974.P10097141098009752500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A241808 (1 - ((n : ℤ) - A005843 n)).toNat).toNat

end

end A153974.P10097141098009752500

/-!
# A153975: Values of n such that n^2-3 and n^2+3 are both prime.

The programs for A153975, there is no canonical definition to state claims against.
-/

/-! ## A153975.P16286876215653529634

`sqrt(A153262(1+n))`
-/

namespace A153975.P16286876215653529634
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A153262 (1 + n) : ℝ)

end

end A153975.P16286876215653529634

/-! ## A153975.P12982284943968723380

`2*A097698(1+n)`
-/

namespace A153975.P12982284943968723380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097698 (1 + n)

end

end A153975.P12982284943968723380

/-! ## A153975.P3173178983409837889

`root(A153262(root(1+n, 2)²), 2)`
-/

namespace A153975.P3173178983409837889
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A153262 (SequenceMachineLib.roundAway (((1 + n : ℝ) ^ (1 / (2 : ℝ))) ^ 2)).toNat : ℝ) ^ (1 / (2 : ℝ))

end

end A153975.P3173178983409837889

/-! ## A153975.P11548652802008508869

`A097698(n+1)+A097698(n+1)`
-/

namespace A153975.P11548652802008508869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097698 (n + 1) + A097698 (n + 1)

end

end A153975.P11548652802008508869

/-! ## A153975.P12206260282649485024

`∩[A028873(n+1), A049422(n+1)]`
-/

namespace A153975.P12206260282649485024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153975.P12206260282649485024

/-! ## A153975.P9556446800896393376

`2*∩[A083022(n+1), A097697(n+1)]`
-/

namespace A153975.P9556446800896393376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097697 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153975.P9556446800896393376

/-! ## A153975.P7947620148849781901

`A004277(A097698(n+1))`
-/

namespace A153975.P7947620148849781901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A097698 (n + 1)).toNat

end

end A153975.P7947620148849781901

/-! ## A153975.P12213221768921590676

`A103517(A097698(n+1)-1)`
-/

namespace A153975.P12213221768921590676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (A097698 (n + 1) - 1).toNat

end

end A153975.P12213221768921590676

/-!
# A153976: a(n) = n^3 + (n+2)^3.

The programs for A153976, the canonical program `A153976.P9754858102248380497` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153976 has offset 0).

The definition of A153976 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3+(n+2)^3` (program `A153976.P9754858102248380497`, by `A153976.P9754858102248380497.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153976.P9754858102248380497

`n^3+(n+2)^3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153976

/-- `n^3+(n+2)^3` -/
def P9754858102248380497.Spec : Prop :=
  ∀ n, (P9754858102248380497.a n : ℤ) = A153976 n

theorem P9754858102248380497.correct : P9754858102248380497.Spec := by
  intro n
  simp only [A153976]

end A153976

/-! ## A153976.P14315444832490919896

`ogf((8-4x+8x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A153976.P14315444832490919896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -4, 8] [1, -4, 6, -4, 1] n

end

end A153976.P14315444832490919896

namespace A153976

/-- `ogf((8-4x+8x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P14315444832490919896.Spec : Prop :=
  ∀ n, P14315444832490919896.a n = A153976 n

/-- Found by the tactic `generating_function`. -/
theorem P14315444832490919896.correct : P14315444832490919896.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A153976, Nat.add_sub_cancel, A153976.P14315444832490919896.a, A153976.P9754858102248380497.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A153976

/-! ## A153976.P17657326044038961820

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=8, a(1)=28, a(2)=72, a(3)=152`
-/

namespace A153976.P17657326044038961820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 28, 72, 152] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A153976.P17657326044038961820

namespace A153976

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P17657326044038961820.Spec : Prop :=
  ∀ n, P17657326044038961820.a n = A153976 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17657326044038961820.correct : P17657326044038961820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A153976, Nat.add_sub_cancel, A153976.P17657326044038961820.a, A153976.P9754858102248380497.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A153976, Nat.add_sub_cancel, A153976.P17657326044038961820.a, A153976.P9754858102248380497.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A153976

/-! ## A153976.P14565331450422358804

`2*A079908(n+1)`
-/

namespace A153976.P14565331450422358804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A079908 (n + 1)

end

end A153976.P14565331450422358804

namespace A153976

/-- `2*A079908(n+1)` -/
def P14565331450422358804.Spec : Prop :=
  ∀ n, P14565331450422358804.a n = A153976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14565331450422358804.correct : P14565331450422358804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153976] [A153976.P14565331450422358804.a, A153976.P9754858102248380497.a] [A079908, A079908.P2800468205617456520.a]

end A153976

/-! ## A153976.P9555782298718027819

`4*A229183(n+1)`
-/

namespace A153976.P9555782298718027819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A229183 (n + 1)

end

end A153976.P9555782298718027819

namespace A153976

/-- `4*A229183(n+1)` -/
def P9555782298718027819.Spec : Prop :=
  ∀ n, P9555782298718027819.a n = A153976 n

end A153976

/-! ## A153976.P12203911037669687986

`Δ[4*C(∑[n]+2, 2)]`
-/

namespace A153976.P12203911037669687986
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j + 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A153976.P12203911037669687986

namespace A153976

/-- `Δ[4*C(∑[n]+2, 2)]` -/
def P12203911037669687986.Spec : Prop :=
  ∀ n, P12203911037669687986.a n = A153976 n

end A153976

/-! ## A153976.P412815917565795425

`∑[∑[a(n-1)+12]]` with `a(0)=8, a(1)=12`
-/

namespace A153976.P412815917565795425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [8, 12] fun n f2 =>
  f2 (n - 1) + 12

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153976.P412815917565795425

namespace A153976

/-- `∑[∑[a(n-1)+12]]` -/
def P412815917565795425.Spec : Prop :=
  ∀ n, (P412815917565795425.a n : ℤ) = A153976 n

/-- Found by the tactic `keepers_merged`. -/
theorem P412815917565795425.correct : P412815917565795425.Spec := by
  sequence_tactic Tactics.keepers_merged [A153976] [A153976.P412815917565795425.f2, A153976.P412815917565795425.f1, A153976.P412815917565795425.a, A153976.P9754858102248380497.a] []

end A153976

/-! ## A153976.P12899799841679898320

`Δ[∑[n+1]²+C(n, 2)²]`
-/

namespace A153976.P12899799841679898320
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 + Nat.choose n 2 ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A153976.P12899799841679898320

namespace A153976

/-- `Δ[∑[n+1]²+C(n, 2)²]` -/
def P12899799841679898320.Spec : Prop :=
  ∀ n, P12899799841679898320.a n = A153976 n

end A153976

/-! ## A153976.P8139625795380021462

`4*∑[2-∑[a(n-1)-3]]` with `a(0)=0`
-/

namespace A153976.P8139625795380021462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A153976.P8139625795380021462

namespace A153976

/-- `4*∑[2-∑[a(n-1)-3]]` -/
def P8139625795380021462.Spec : Prop :=
  ∀ n, P8139625795380021462.a n = A153976 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8139625795380021462.correct : P8139625795380021462.Spec := by
  sequence_tactic Tactics.keepers_merged [A153976] [A153976.P8139625795380021462.f2, A153976.P8139625795380021462.f1, A153976.P8139625795380021462.a, A153976.P9754858102248380497.a] []

end A153976

/-! ## A153976.P416307363305443350

`∑[2*(C(2*n, 2)+(n+2)²)]`
-/

namespace A153976.P416307363305443350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.choose (2 * n) 2 + (n + 2) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153976.P416307363305443350

namespace A153976

/-- `∑[2*(C(2*n, 2)+(n+2)²)]` -/
def P416307363305443350.Spec : Prop :=
  ∀ n, (P416307363305443350.a n : ℤ) = A153976 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P416307363305443350.correct : P416307363305443350.Spec := by
  sequence_tactic Tactics.offset_window_closers [A153976] [A153976.P416307363305443350.f1, A153976.P416307363305443350.a, A153976.P9754858102248380497.a] []

end A153976

/-! ## A153976.P10920136664286011676

`((n+2)²-2*n)*Δ[lcm(n, n+1)]`
-/

namespace A153976.P10920136664286011676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2 : ℤ) - (2 * n : ℤ)) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A153976.P10920136664286011676

namespace A153976

/-- `((n+2)²-2*n)*Δ[lcm(n, n+1)]` -/
def P10920136664286011676.Spec : Prop :=
  ∀ n, P10920136664286011676.a n = A153976 n

end A153976

/-! ## A153976.P8474556189954217692

`4*(A132127(n+1)+1)`
-/

namespace A153976.P8474556189954217692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A132127 (n + 1) + 1)

end

end A153976.P8474556189954217692

namespace A153976

/-- `4*(A132127(n+1)+1)` -/
def P8474556189954217692.Spec : Prop :=
  ∀ n, P8474556189954217692.a n = A153976 n

end A153976

/-! ## A153976.P17047041069893605433

`2*(A094792(n)+2+n)`
-/

namespace A153976.P17047041069893605433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A094792 n + 2 + (n : ℤ))

end

end A153976.P17047041069893605433

namespace A153976

/-- `2*(A094792(n)+2+n)` -/
def P17047041069893605433.Spec : Prop :=
  ∀ n, P17047041069893605433.a n = A153976 n

/-- Found by the tactic `unfold_references`. -/
theorem P17047041069893605433.correct : P17047041069893605433.Spec := by
  intro n
  simp only [A153976, Nat.add_sub_cancel, A153976.P17047041069893605433.a, A153976.P9754858102248380497.a, A094792, A094792.P13284551861407983223.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153976

/-! ## A153976.P13623130295744530531

`2*(A054602(n+1)+n+1)`
-/

namespace A153976.P13623130295744530531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A054602 (n + 1) + (n + 1 : ℤ))

end

end A153976.P13623130295744530531

namespace A153976

/-- `2*(A054602(n+1)+n+1)` -/
def P13623130295744530531.Spec : Prop :=
  ∀ n, P13623130295744530531.a n = A153976 n

/-- Found by the tactic `unfold_references`. -/
theorem P13623130295744530531.correct : P13623130295744530531.Spec := by
  intro n
  simp only [A153976, Nat.add_sub_cancel, A153976.P13623130295744530531.a, A153976.P9754858102248380497.a, A054602, A054602.P284734914928046851.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153976

/-! ## A153976.P2708685683155379203

`2*(A155965(n+1)-(n+1))`
-/

namespace A153976.P2708685683155379203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A155965 (n + 1) - (n + 1 : ℤ))

end

end A153976.P2708685683155379203

namespace A153976

/-- `2*(A155965(n+1)-(n+1))` -/
def P2708685683155379203.Spec : Prop :=
  ∀ n, P2708685683155379203.a n = A153976 n

/-- Found by the tactic `unfold_references`. -/
theorem P2708685683155379203.correct : P2708685683155379203.Spec := by
  intro n
  simp only [A153976, Nat.add_sub_cancel, A153976.P2708685683155379203.a, A153976.P9754858102248380497.a, A155965, A155965.P4744673239626898850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153976

/-! ## A153976.P10757423208681219496

`(n+1)*(A155966(n+1)-2)`
-/

namespace A153976.P10757423208681219496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A155966 (n + 1) - 2)

end

end A153976.P10757423208681219496

namespace A153976

/-- `(n+1)*(A155966(n+1)-2)` -/
def P10757423208681219496.Spec : Prop :=
  ∀ n, P10757423208681219496.a n = A153976 n

/-- Found by the tactic `unfold_references`. -/
theorem P10757423208681219496.correct : P10757423208681219496.Spec := by
  intro n
  simp only [A153976, Nat.add_sub_cancel, A153976.P10757423208681219496.a, A153976.P9754858102248380497.a, A155966, A155966.P536139070605951251.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153976

/-! ## A153976.P10561303498808513998

`(A120571(n+1)-4)/(n+1)`
-/

namespace A153976.P10561303498808513998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120571 (n + 1) - 4 : ℚ) / (n + 1 : ℚ)

end

end A153976.P10561303498808513998

namespace A153976

/-- `(A120571(n+1)-4)/(n+1)` -/
def P10561303498808513998.Spec : Prop :=
  ∀ n, P10561303498808513998.a n = (A153976 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10561303498808513998.correct : P10561303498808513998.Spec := by
  intro n
  simp only [A153976, Nat.add_sub_cancel, A153976.P10561303498808513998.a, A153976.P9754858102248380497.a, A120571, A120571.P11642398327244731010.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153976

/-! ## A153976.P10635218721207824911

`((n+1)²+3)*A005843(n+1)`
-/

namespace A153976.P10635218721207824911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 + 3 : ℤ) * A005843 (n + 1)

end

end A153976.P10635218721207824911

namespace A153976

/-- `((n+1)²+3)*A005843(n+1)` -/
def P10635218721207824911.Spec : Prop :=
  ∀ n, P10635218721207824911.a n = A153976 n

/-- Found by the tactic `unfold_references`. -/
theorem P10635218721207824911.correct : P10635218721207824911.Spec := by
  intro n
  simp only [A153976, Nat.add_sub_cancel, A153976.P10635218721207824911.a, A153976.P9754858102248380497.a, A005843, A005843.P3167286115683555970.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153976

/-! ## A153976.P11151740021484512573

`A008513(n+1)/A005897(n+1)`
-/

namespace A153976.P11151740021484512573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008513 (n + 1) : ℚ) / (A005897 (n + 1) : ℚ)

end

end A153976.P11151740021484512573

namespace A153976

/-- `A008513(n+1)/A005897(n+1)` -/
def P11151740021484512573.Spec : Prop :=
  ∀ n, P11151740021484512573.a n = (A153976 n : ℚ)

end A153976

/-! ## A153976.P15619441151312691319

`Δ[4*A267707(n)]`
-/

namespace A153976.P15619441151312691319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A267707 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153976.P15619441151312691319

namespace A153976

/-- `Δ[4*A267707(n)]` -/
def P15619441151312691319.Spec : Prop :=
  ∀ n, P15619441151312691319.a n = A153976 n

end A153976

/-!
# A153977: One-fourth of partial sums of A153976.

The programs for A153977, the canonical program `A153977.P3006222738305188406` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153977 has offset 1).

The definition of A153977 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A153977.P2438819579527766909

`ogf((2-x+2x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A153977.P2438819579527766909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, 2] [1, -5, 10, -10, 5, -1] n

end

end A153977.P2438819579527766909

namespace A153977

/-- `ogf((2-x+2x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2438819579527766909.Spec : Prop :=
  ∀ n, P2438819579527766909.a n = A153977 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2438819579527766909.correct : P2438819579527766909.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A153977, Nat.add_sub_cancel, A153977.P2438819579527766909.a, A153977.P3006222738305188406.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A153977

/-! ## A153977.P16855472229020824074

`((n+1)^4+2*(n+1)^3+7*(n+1)²+6*(n+1))/8`
-/

namespace A153977.P16855472229020824074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 + 2 * (n + 1) ^ 3 + 7 * (n + 1) ^ 2 + 6 * (n + 1) : ℚ) / 8

end

end A153977.P16855472229020824074

namespace A153977

/-- `((n+1)^4+2*(n+1)^3+7*(n+1)²+6*(n+1))/8` -/
def P16855472229020824074.Spec : Prop :=
  ∀ n, P16855472229020824074.a n = (A153977 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16855472229020824074.correct : P16855472229020824074.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A153977, Nat.add_sub_cancel, A153977.P16855472229020824074.a, A153977.P3006222738305188406.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A153977, Nat.add_sub_cancel, A153977.P16855472229020824074.a, A153977.P3006222738305188406.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A153977

/-! ## A153977.P3006222738305188406

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=2, a(1)=9, a(2)=27, a(3)=65, a(4)=135`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153977

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P3006222738305188406.Spec : Prop :=
  ∀ n, P3006222738305188406.a n = A153977 (n + 1)

theorem P3006222738305188406.correct : P3006222738305188406.Spec := by
  intro n
  simp only [A153977, Nat.add_sub_cancel]

end A153977

/-! ## A153977.P8982473625742691208

`A000217(A000217(n+1))+A000217(n+1)`
-/

namespace A153977.P8982473625742691208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A000217 (n + 1)).toNat + A000217 (n + 1)

end

end A153977.P8982473625742691208

namespace A153977

/-- `A000217(A000217(n+1))+A000217(n+1)` -/
def P8982473625742691208.Spec : Prop :=
  ∀ n, P8982473625742691208.a n = A153977 (n + 1)

end A153977

/-! ## A153977.P8045140674536607048

`C(∑[1+n]+2, 2)-1`
-/

namespace A153977.P8045140674536607048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 2) 2 : ℤ) - 1

end

end A153977.P8045140674536607048

namespace A153977

/-- `C(∑[1+n]+2, 2)-1` -/
def P8045140674536607048.Spec : Prop :=
  ∀ n, P8045140674536607048.a n = A153977 (n + 1)

end A153977

/-! ## A153977.P7296082332474024444

`∑[∑[∑[a(n-1)+3]]]` with `a(0)=2, a(1)=3`
-/

namespace A153977.P7296082332474024444
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f3 =>
  f3 (n - 1) + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153977.P7296082332474024444

namespace A153977

/-- `∑[∑[∑[a(n-1)+3]]]` -/
def P7296082332474024444.Spec : Prop :=
  ∀ n, (P7296082332474024444.a n : ℤ) = A153977 (n + 1)

end A153977

/-! ## A153977.P14294120057602208875

`∑[∑[2-∑[a(n-1)-3]]]` with `a(0)=0`
-/

namespace A153977.P14294120057602208875
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f3 =>
  f3 (n - 1) - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153977.P14294120057602208875

namespace A153977

/-- `∑[∑[2-∑[a(n-1)-3]]]` -/
def P14294120057602208875.Spec : Prop :=
  ∀ n, P14294120057602208875.a n = A153977 (n + 1)

end A153977

/-! ## A153977.P4113541921337349083

`abs(1-C(abs(n-C(n+3, 2)), 2))`
-/

namespace A153977.P4113541921337349083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(1 - (Nat.choose |(n : ℤ) - (Nat.choose (n + 3) 2 : ℤ)|.toNat 2 : ℤ))|

end

end A153977.P4113541921337349083

namespace A153977

/-- `abs(1-C(abs(n-C(n+3, 2)), 2))` -/
def P4113541921337349083.Spec : Prop :=
  ∀ n, P4113541921337349083.a n = A153977 (n + 1)

end A153977

/-! ## A153977.P18395152211114335195

`∑[n+1]+C(∑[n+1]+1, 2)`
-/

namespace A153977.P18395152211114335195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j + 1) 2

end

end A153977.P18395152211114335195

namespace A153977

/-- `∑[n+1]+C(∑[n+1]+1, 2)` -/
def P18395152211114335195.Spec : Prop :=
  ∀ n, (P18395152211114335195.a n : ℤ) = A153977 (n + 1)

end A153977

/-! ## A153977.P4925340878442024646

`3*C(n+3, 4)+(n+1)*(n+2)`
-/

namespace A153977.P4925340878442024646
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose (n + 3) 4 + (n + 1) * (n + 2)

end

end A153977.P4925340878442024646

namespace A153977

/-- `3*C(n+3, 4)+(n+1)*(n+2)` -/
def P4925340878442024646.Spec : Prop :=
  ∀ n, (P4925340878442024646.a n : ℤ) = A153977 (n + 1)

end A153977

/-! ## A153977.P3464189121326843187

`∑[A153976(n)/4]`
-/

namespace A153977.P3464189121326843187
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153976 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153977.P3464189121326843187

namespace A153977

/-- `∑[A153976(n)/4]` -/
def P3464189121326843187.Spec : Prop :=
  ∀ n, P3464189121326843187.a n = (A153977 (n + 1) : ℚ)

end A153977

/-! ## A153977.P805024002082950731

`∑[A132127(n+1)+1]`
-/

namespace A153977.P805024002082950731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132127 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153977.P805024002082950731

namespace A153977

/-- `∑[A132127(n+1)+1]` -/
def P805024002082950731.Spec : Prop :=
  ∀ n, P805024002082950731.a n = A153977 (n + 1)

end A153977

/-! ## A153977.P4206105911002017318

`∑[A079908(n+1)/2]`
-/

namespace A153977.P4206105911002017318
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079908 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153977.P4206105911002017318

namespace A153977

/-- `∑[A079908(n+1)/2]` -/
def P4206105911002017318.Spec : Prop :=
  ∀ n, P4206105911002017318.a n = (A153977 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4206105911002017318.correct : P4206105911002017318.Spec := by
  sequence_tactic Tactics.window7_closers_references [A153977] [A153977.P4206105911002017318.f1, A153977.P4206105911002017318.a, A153977.P3006222738305188406.a] [A079908, A079908.P2800468205617456520.a]

end A153977

/-! ## A153977.P4149108617317722379

`A002817(n+1)+∑[n+1]`
-/

namespace A153977.P4149108617317722379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002817 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A153977.P4149108617317722379

namespace A153977

/-- `A002817(n+1)+∑[n+1]` -/
def P4149108617317722379.Spec : Prop :=
  ∀ n, P4149108617317722379.a n = A153977 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4149108617317722379.correct : P4149108617317722379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153977] [A153977.P4149108617317722379.f1, A153977.P4149108617317722379.a, A153977.P3006222738305188406.a] [A002817, A002817.P4960562302039203176.a]

end A153977

/-! ## A153977.P16261442294400009097

`A051744(n+1)+∑[∑[n²]]`
-/

namespace A153977.P16261442294400009097
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051744 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A153977.P16261442294400009097

namespace A153977

/-- `A051744(n+1)+∑[∑[n²]]` -/
def P16261442294400009097.Spec : Prop :=
  ∀ n, P16261442294400009097.a n = A153977 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16261442294400009097.correct : P16261442294400009097.Spec := by
  sequence_tactic Tactics.window7_closers_references [A153977] [A153977.P16261442294400009097.f2, A153977.P16261442294400009097.f1, A153977.P16261442294400009097.a, A153977.P3006222738305188406.a] [A051744, A051744.P3077733476710149678.a]

end A153977

/-! ## A153977.P3153614721990292018

`∑[A006002(n)]+∑[∑[n+2]]`
-/

namespace A153977.P3153614721990292018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A153977.P3153614721990292018

namespace A153977

/-- `∑[A006002(n)]+∑[∑[n+2]]` -/
def P3153614721990292018.Spec : Prop :=
  ∀ n, P3153614721990292018.a n = A153977 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3153614721990292018.correct : P3153614721990292018.Spec := by
  sequence_tactic Tactics.window7_closers_references [A153977] [A153977.P3153614721990292018.f1, A153977.P3153614721990292018.f3, A153977.P3153614721990292018.f2, A153977.P3153614721990292018.a, A153977.P3006222738305188406.a] [A006002, A006002.P5274110491547706922.a]

end A153977

/-! ## A153977.P5454995856801748645

`∑[A158842(n+1)]+(n+1)²`
-/

namespace A153977.P5454995856801748645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158842 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n + 1) ^ 2 : ℤ)

end

end A153977.P5454995856801748645

namespace A153977

/-- `∑[A158842(n+1)]+(n+1)²` -/
def P5454995856801748645.Spec : Prop :=
  ∀ n, P5454995856801748645.a n = A153977 (n + 1)

end A153977

/-! ## A153977.P3055766402485898243

`A267707(n)+A132127(n+1)`
-/

namespace A153977.P3055766402485898243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267707 n + A132127 (n + 1)

end

end A153977.P3055766402485898243

namespace A153977

/-- `A267707(n)+A132127(n+1)` -/
def P3055766402485898243.Spec : Prop :=
  ∀ n, P3055766402485898243.a n = A153977 (n + 1)

end A153977

/-! ## A153977.P15649427047367049357

`A001296(n)+A180118(n)+2`
-/

namespace A153977.P15649427047367049357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001296 n + (A180118 n + 2)

end

end A153977.P15649427047367049357

namespace A153977

/-- `A001296(n)+A180118(n)+2` -/
def P15649427047367049357.Spec : Prop :=
  ∀ n, P15649427047367049357.a n = A153977 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15649427047367049357.correct : P15649427047367049357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153977] [A153977.P15649427047367049357.a, A153977.P3006222738305188406.a] [A001296, A001296.P17888477620408583946.a, A180118, A180118.P4718748631224548894.a]

end A153977

/-! ## A153977.P14323419079620806210

`A215862(n)+A167541(n+6)`
-/

namespace A153977.P14323419079620806210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215862 n + A167541 (n + 6)

end

end A153977.P14323419079620806210

namespace A153977

/-- `A215862(n)+A167541(n+6)` -/
def P14323419079620806210.Spec : Prop :=
  ∀ n, P14323419079620806210.a n = A153977 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14323419079620806210.correct : P14323419079620806210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153977] [A153977.P14323419079620806210.a, A153977.P3006222738305188406.a] [A167541, A167541.P4716564935759560404.a, A215862, A215862.P16699599028653009141.a]

end A153977

/-!
# A153978: a(n) = n*(n-1)*(n+1)*(3*n-2)/12.

The programs for A153978, the canonical program `A153978.P2323084902358907282` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153978 has offset 1).

The definition of A153978 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*n*(n+2)*(3*(n+1)-2)/12` (program `A153978.P14534871149915353586`, by `A153978.P14534871149915353586.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153978.P876487033801080894

`ogf((2x+4x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A153978.P876487033801080894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 4] [1, -5, 10, -10, 5, -1] n

end

end A153978.P876487033801080894

namespace A153978

/-- `ogf((2x+4x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P876487033801080894.Spec : Prop :=
  ∀ n, P876487033801080894.a n = A153978 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P876487033801080894.correct : P876487033801080894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A153978, Nat.add_sub_cancel, A153978.P876487033801080894.a, A153978.P2323084902358907282.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A153978

/-! ## A153978.P14534871149915353586

`(n+1)*n*(n+2)*(3*(n+1)-2)/12`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A153978.P14534871149915353586
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * n * (n + 2) : ℤ) * ((3 * (n + 1) : ℤ) - 2) : ℚ) / 12

end

end A153978.P14534871149915353586

namespace A153978

/-- `(n+1)*n*(n+2)*(3*(n+1)-2)/12` -/
def P14534871149915353586.Spec : Prop :=
  ∀ n, P14534871149915353586.a n = (A153978 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14534871149915353586.correct : P14534871149915353586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A153978, Nat.add_sub_cancel, A153978.P14534871149915353586.a, A153978.P2323084902358907282.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A153978, Nat.add_sub_cancel, A153978.P14534871149915353586.a, A153978.P2323084902358907282.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A153978

/-! ## A153978.P2323084902358907282

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=14, a(3)=50, a(4)=130`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153978

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P2323084902358907282.Spec : Prop :=
  ∀ n, P2323084902358907282.a n = A153978 (n + 1)

theorem P2323084902358907282.correct : P2323084902358907282.Spec := by
  intro n
  simp only [A153978, Nat.add_sub_cancel]

end A153978

/-! ## A153978.P4008785831296609799

`2*A001296(n)`
-/

namespace A153978.P4008785831296609799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001296 n

end

end A153978.P4008785831296609799

namespace A153978

/-- `2*A001296(n)` -/
def P4008785831296609799.Spec : Prop :=
  ∀ n, P4008785831296609799.a n = A153978 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4008785831296609799.correct : P4008785831296609799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153978] [A153978.P4008785831296609799.a, A153978.P2323084902358907282.a] [A001296, A001296.P17888477620408583946.a]

end A153978

/-! ## A153978.P7521026334669226942

`∑[lcm(1+n, n²)]`
-/

namespace A153978.P7521026334669226942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + n) (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153978.P7521026334669226942

namespace A153978

/-- `∑[lcm(1+n, n²)]` -/
def P7521026334669226942.Spec : Prop :=
  ∀ n, (P7521026334669226942.a n : ℤ) = A153978 (n + 1)

end A153978

/-! ## A153978.P1425484662620408266

`2*∑[lcm(n, n*∑[n])]`
-/

namespace A153978.P1425484662620408266
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n * (∑ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A153978.P1425484662620408266

namespace A153978

/-- `2*∑[lcm(n, n*∑[n])]` -/
def P1425484662620408266.Spec : Prop :=
  ∀ n, (P1425484662620408266.a n : ℤ) = A153978 (n + 1)

end A153978

/-! ## A153978.P13314057217872962868

`2*∑[n*C(n+1, 2)]`
-/

namespace A153978.P13314057217872962868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose (n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A153978.P13314057217872962868

namespace A153978

/-- `2*∑[n*C(n+1, 2)]` -/
def P13314057217872962868.Spec : Prop :=
  ∀ n, (P13314057217872962868.a n : ℤ) = A153978 (n + 1)

end A153978

/-! ## A153978.P9957571880714822619

`∑[n²]+C(n+1, 2)²`
-/

namespace A153978.P9957571880714822619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 1) 2 ^ 2

end

end A153978.P9957571880714822619

namespace A153978

/-- `∑[n²]+C(n+1, 2)²` -/
def P9957571880714822619.Spec : Prop :=
  ∀ n, (P9957571880714822619.a n : ℤ) = A153978 (n + 1)

end A153978

/-! ## A153978.P7584703261082810997

`∑[∑[∑[a(n-1)+6]]]` with `a(0)=0, a(1)=2`
-/

namespace A153978.P7584703261082810997
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f3 =>
  f3 (n - 1) + 6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153978.P7584703261082810997

namespace A153978

/-- `∑[∑[∑[a(n-1)+6]]]` -/
def P7584703261082810997.Spec : Prop :=
  ∀ n, (P7584703261082810997.a n : ℤ) = A153978 (n + 1)

end A153978

/-! ## A153978.P3695697667500921697

`gcd(2, 2*n)*∑[n*∑[n]]`
-/

namespace A153978.P3695697667500921697
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (2 * n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A153978.P3695697667500921697

namespace A153978

/-- `gcd(2, 2*n)*∑[n*∑[n]]` -/
def P3695697667500921697.Spec : Prop :=
  ∀ n, (P3695697667500921697.a n : ℤ) = A153978 (n + 1)

end A153978

/-! ## A153978.P17118262410260207618

`a(n-1)+(n+1)*n²` with `a(0)=0`
-/

namespace A153978.P17118262410260207618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n + 1) * n ^ 2

end

end A153978.P17118262410260207618

namespace A153978

/-- `a(n-1)+(n+1)*n²` -/
def P17118262410260207618.Spec : Prop :=
  ∀ n, (P17118262410260207618.a n : ℤ) = A153978 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17118262410260207618.correct : P17118262410260207618.Spec := by
  sequence_tactic Tactics.keepers_merged [A153978] [A153978.P17118262410260207618.a, A153978.P2323084902358907282.a] []

end A153978

/-! ## A153978.P12238927540224279850

`∑[∑[4-∑[a(n-1)-6]]]` with `a(0)=4`
-/

namespace A153978.P12238927540224279850
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f3 =>
  f3 (n - 1) - 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153978.P12238927540224279850

namespace A153978

/-- `∑[∑[4-∑[a(n-1)-6]]]` -/
def P12238927540224279850.Spec : Prop :=
  ∀ n, P12238927540224279850.a n = A153978 (n + 1)

end A153978

/-! ## A153978.P6841579613478136144

`a(n-1)+n^3+n²` with `a(0)=0`
-/

namespace A153978.P6841579613478136144
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + n ^ 3 + n ^ 2

end

end A153978.P6841579613478136144

namespace A153978

/-- `a(n-1)+n^3+n²` -/
def P6841579613478136144.Spec : Prop :=
  ∀ n, (P6841579613478136144.a n : ℤ) = A153978 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6841579613478136144.correct : P6841579613478136144.Spec := by
  sequence_tactic Tactics.keepers_merged [A153978] [A153978.P6841579613478136144.a, A153978.P2323084902358907282.a] []

end A153978

/-! ## A153978.P17779307889490560026

`∑[2*n*∑[n]]+and(1, 2*n)`
-/

namespace A153978.P17779307889490560026
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.land 1 (2 * n)

end

end A153978.P17779307889490560026

namespace A153978

/-- `∑[2*n*∑[n]]+and(1, 2*n)` -/
def P17779307889490560026.Spec : Prop :=
  ∀ n, (P17779307889490560026.a n : ℤ) = A153978 (n + 1)

end A153978

/-! ## A153978.P2796724347825717863

`floor(a(n-1)+(n+1)*n*n)` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A153978.P2796724347825717863
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n + 1) * (n * n)

end

end A153978.P2796724347825717863

namespace A153978

/-- `floor(a(n-1)+(n+1)*n*n)` -/
def P2796724347825717863.Spec : Prop :=
  ∀ n, (P2796724347825717863.a n : ℤ) = A153978 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2796724347825717863.correct : P2796724347825717863.Spec := by
  sequence_tactic Tactics.keepers_merged [A153978] [A153978.P2796724347825717863.a, A153978.P2323084902358907282.a] []

end A153978

/-! ## A153978.P15907162169507530942

`floor(a(n-1))+(n+1)/n^(-2)` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A153978.P15907162169507530942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (⌊a (n - 1)⌋ : ℚ) + (n + 1 : ℚ) / (n : ℚ) ^ (-2 : ℤ)

end

end A153978.P15907162169507530942

namespace A153978

/-- `floor(a(n-1))+(n+1)/n^(-2)` -/
def P15907162169507530942.Spec : Prop :=
  ∀ n, P15907162169507530942.a n = (A153978 (n + 1) : ℚ)

end A153978

/-! ## A153978.P5973747350264584710

`2*C(n+2, 3)*(3*n+1)/4`
-/

namespace A153978.P5973747350264584710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (n + 2) 3 : ℚ) * ((3 * n + 1 : ℚ) / 4)

end

end A153978.P5973747350264584710

namespace A153978

/-- `2*C(n+2, 3)*(3*n+1)/4` -/
def P5973747350264584710.Spec : Prop :=
  ∀ n, P5973747350264584710.a n = (A153978 (n + 1) : ℚ)

end A153978

/-! ## A153978.P1931239644201007868

`2*(C(n+2, 3)+3*C(n+2, 4))`
-/

namespace A153978.P1931239644201007868
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.choose (n + 2) 3 + 3 * Nat.choose (n + 2) 4)

end

end A153978.P1931239644201007868

namespace A153978

/-- `2*(C(n+2, 3)+3*C(n+2, 4))` -/
def P1931239644201007868.Spec : Prop :=
  ∀ n, (P1931239644201007868.a n : ℤ) = A153978 (n + 1)

end A153978

/-! ## A153978.P6705914789104339164

`n*(a(n-1)/n+n*(n+1))` with `a(0)=0`
-/

namespace A153978.P6705914789104339164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℚ) * (a (n - 1) / (n : ℚ) + (n * (n + 1) : ℚ))

end

end A153978.P6705914789104339164

namespace A153978

/-- `n*(a(n-1)/n+n*(n+1))` -/
def P6705914789104339164.Spec : Prop :=
  ∀ n, P6705914789104339164.a n = (A153978 (n + 1) : ℚ)

end A153978

/-! ## A153978.P9991680772836492101

`∑[A011379(n)]`
-/

namespace A153978.P9991680772836492101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011379 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153978.P9991680772836492101

namespace A153978

/-- `∑[A011379(n)]` -/
def P9991680772836492101.Spec : Prop :=
  ∀ n, P9991680772836492101.a n = A153978 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9991680772836492101.correct : P9991680772836492101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153978] [A153978.P9991680772836492101.f1, A153978.P9991680772836492101.a, A153978.P2323084902358907282.a] [A011379, A011379.P13170028565952122956.a]

end A153978

/-!
# A153979: Prime sums of prime factors of composite(k)=A002808(k).

The programs for A153979, the canonical program `A153979.P6961115840848148548` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153979 has offset 1).

The definition of A153979 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153979.P6961115840848148548

`p?[A001414(n+1)%(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153979

/-- `p?[A001414(n+1)%(n+1)]` -/
def P6961115840848148548.Spec : Prop :=
  ∀ n, P6961115840848148548.a n = A153979 (n + 1)

theorem P6961115840848148548.correct : P6961115840848148548.Spec := by
  intro n
  simp only [A153979, Nat.add_sub_cancel]

end A153979

/-! ## A153979.P11556158420849731461

`A001414(A046363(1+n))`
-/

namespace A153979.P11556158420849731461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A046363 (1 + n)).toNat

end

end A153979.P11556158420849731461

namespace A153979

/-- `A001414(A046363(1+n))` -/
def P11556158420849731461.Spec : Prop :=
  ∀ n, P11556158420849731461.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P1925098537768873817

`p?[(A082344(n+1)-n)*A082343(n+1)]`
-/

namespace A153979.P1925098537768873817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A082344 (n + 1) - (n : ℤ)) * A082343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P1925098537768873817

namespace A153979

/-- `p?[(A082344(n+1)-n)*A082343(n+1)]` -/
def P1925098537768873817.Spec : Prop :=
  ∀ n, P1925098537768873817.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P3074661010664298975

`p?[A107463(n)]`
-/

namespace A153979.P3074661010664298975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P3074661010664298975

namespace A153979

/-- `p?[A107463(n)]` -/
def P3074661010664298975.Spec : Prop :=
  ∀ n, P3074661010664298975.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P6001568930791333739

`p?[A001414(A002808(n+1))]`
-/

namespace A153979.P6001568930791333739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A002808 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P6001568930791333739

namespace A153979

/-- `p?[A001414(A002808(n+1))]` -/
def P6001568930791333739.Spec : Prop :=
  ∀ n, P6001568930791333739.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P2926667106757412136

`p?[A001414(A018252(n+1))]`
-/

namespace A153979.P2926667106757412136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A018252 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P2926667106757412136

namespace A153979

/-- `p?[A001414(A018252(n+1))]` -/
def P2926667106757412136.Spec : Prop :=
  ∀ n, P2926667106757412136.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P1216037919496881237

`filter[A107463(n+1), A010051(#)]`
-/

namespace A153979.P1216037919496881237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A153979.P1216037919496881237

namespace A153979

/-- `filter[A107463(n+1), A010051(#)]` -/
def P1216037919496881237.Spec : Prop :=
  ∀ n, P1216037919496881237.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P13745686250681224641

`filter[A107463(n+1), A171387(#)]`
-/

namespace A153979.P13745686250681224641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A153979.P13745686250681224641

namespace A153979

/-- `filter[A107463(n+1), A171387(#)]` -/
def P13745686250681224641.Spec : Prop :=
  ∀ n, P13745686250681224641.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P2252046207532315529

`p?[A082343(record[A082344(n+1)])]`
-/

namespace A153979.P2252046207532315529
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082344 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082343 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P2252046207532315529

namespace A153979

/-- `p?[A082343(record[A082344(n+1)])]` -/
def P2252046207532315529.Spec : Prop :=
  ∀ n, P2252046207532315529.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P734747453481860

`p?[A046343(n+1)]`
-/

namespace A153979.P734747453481860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P734747453481860

namespace A153979

/-- `p?[A046343(n+1)]` -/
def P734747453481860.Spec : Prop :=
  ∀ n, P734747453481860.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P2769399139424124487

`filter[A046343(n+1), A010051(#)]`
-/

namespace A153979.P2769399139424124487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A153979.P2769399139424124487

namespace A153979

/-- `filter[A046343(n+1), A010051(#)]` -/
def P2769399139424124487.Spec : Prop :=
  ∀ n, P2769399139424124487.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P3877645298293944824

`filter[A046343(n+1), A080339(#)]`
-/

namespace A153979.P3877645298293944824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A153979.P3877645298293944824

namespace A153979

/-- `filter[A046343(n+1), A080339(#)]` -/
def P3877645298293944824.Spec : Prop :=
  ∀ n, P3877645298293944824.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P12298941287392338188

`filter[A046343(n+1), A080545(#)]`
-/

namespace A153979.P12298941287392338188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A153979.P12298941287392338188

namespace A153979

/-- `filter[A046343(n+1), A080545(#)]` -/
def P12298941287392338188.Spec : Prop :=
  ∀ n, P12298941287392338188.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P7091236463340257082

`filter[A046343(n+1), A171387(#)]`
-/

namespace A153979.P7091236463340257082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A153979.P7091236463340257082

namespace A153979

/-- `filter[A046343(n+1), A171387(#)]` -/
def P7091236463340257082.Spec : Prop :=
  ∀ n, P7091236463340257082.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P9743596506239336697

`p?[A352167(n+1)]`
-/

namespace A153979.P9743596506239336697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352167 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P9743596506239336697

namespace A153979

/-- `p?[A352167(n+1)]` -/
def P9743596506239336697.Spec : Prop :=
  ∀ n, P9743596506239336697.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P862764235131964128

`p?[A061397(n+1)+A001414(n+1)]`
-/

namespace A153979.P862764235131964128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (n + 1) + A001414 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P862764235131964128

namespace A153979

/-- `p?[A061397(n+1)+A001414(n+1)]` -/
def P862764235131964128.Spec : Prop :=
  ∀ n, P862764235131964128.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P5764337352784870729

`p?[A120007(n+1)+A001414(n+1)]`
-/

namespace A153979.P5764337352784870729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120007 (n + 1) + A001414 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P5764337352784870729

namespace A153979

/-- `p?[A120007(n+1)+A001414(n+1)]` -/
def P5764337352784870729.Spec : Prop :=
  ∀ n, P5764337352784870729.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P5088867460918786695

`p?[(A002217(n+1)-1)*A001414(n+1)]`
-/

namespace A153979.P5088867460918786695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002217 (n + 1) - 1) * A001414 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P5088867460918786695

namespace A153979

/-- `p?[(A002217(n+1)-1)*A001414(n+1)]` -/
def P5088867460918786695.Spec : Prop :=
  ∀ n, P5088867460918786695.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P14172233943938559478

`p?[A000607(A002217(n+1))*A001414(n+1)]`
-/

namespace A153979.P14172233943938559478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000607 (A002217 (n + 1)).toNat * A001414 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P14172233943938559478

namespace A153979

/-- `p?[A000607(A002217(n+1))*A001414(n+1)]` -/
def P14172233943938559478.Spec : Prop :=
  ∀ n, P14172233943938559478.a n = A153979 (n + 1)

end A153979

/-! ## A153979.P13968200347024084600

`p?[A001414(n+1)*A002217(A002217(n+1)²)]`
-/

namespace A153979.P13968200347024084600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) * A002217 (A002217 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153979.P13968200347024084600

namespace A153979

/-- `p?[A001414(n+1)*A002217(A002217(n+1)²)]` -/
def P13968200347024084600.Spec : Prop :=
  ∀ n, P13968200347024084600.a n = A153979 (n + 1)

end A153979

/-!
# A153981: a(n) = 36*Fibonacci(2*n+1) - 4.

The programs for A153981, the canonical program `A153981.P8945687476767154746` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153981 has offset 0).

The definition of A153981 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `36*A000045(2*n+1)-4` (program `A153981.P8945687476767154746`, by `A153981.P8945687476767154746.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153981.P7398278563465789457

`ogf((32-60x+32x^2)/(1-4x+4x^2-x^3))`
-/

namespace A153981.P7398278563465789457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [32, -60, 32] [1, -4, 4, -1] n

end

end A153981.P7398278563465789457

namespace A153981

/-- `ogf((32-60x+32x^2)/(1-4x+4x^2-x^3))` -/
def P7398278563465789457.Spec : Prop :=
  ∀ n, P7398278563465789457.a n = A153981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7398278563465789457.correct : P7398278563465789457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153981] [A153981.P7398278563465789457.a, A153981.P8945687476767154746.a] [A000045, A000045.P11838749114346432762.a]

end A153981

/-! ## A153981.P9767688916397588946

`3*a(n-1)-a(n-2)+4` with `a(0)=32, a(1)=68`
-/

namespace A153981.P9767688916397588946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [32, 68] fun n a =>
  3 * a (n - 1) - a (n - 2) + 4

end

end A153981.P9767688916397588946

namespace A153981

/-- `3*a(n-1)-a(n-2)+4` -/
def P9767688916397588946.Spec : Prop :=
  ∀ n, P9767688916397588946.a n = A153981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9767688916397588946.correct : P9767688916397588946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153981] [A153981.P9767688916397588946.a, A153981.P8945687476767154746.a] [A000045, A000045.P11838749114346432762.a]

end A153981

/-! ## A153981.P6293661932439493707

`2*A153819(n)`
-/

namespace A153981.P6293661932439493707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153819 n

end

end A153981.P6293661932439493707

namespace A153981

/-- `2*A153819(n)` -/
def P6293661932439493707.Spec : Prop :=
  ∀ n, P6293661932439493707.a n = A153981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6293661932439493707.correct : P6293661932439493707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153981] [A153981.P6293661932439493707.a, A153981.P8945687476767154746.a] [A000045, A000045.P11838749114346432762.a, A153819, A153819.P10153525068020778191.a]

end A153981

/-! ## A153981.P427827425830871548

`4*A153873(n)`
-/

namespace A153981.P427827425830871548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A153873 n

end

end A153981.P427827425830871548

namespace A153981

/-- `4*A153873(n)` -/
def P427827425830871548.Spec : Prop :=
  ∀ n, P427827425830871548.a n = A153981 n

/-- Found by the tactic `unfold_references`. -/
theorem P427827425830871548.correct : P427827425830871548.Spec := by
  intro n
  simp only [A153981, Nat.add_sub_cancel, A153981.P427827425830871548.a, A153981.P8945687476767154746.a, A000045, A000045.P11838749114346432762.a, A153873, A153873.P2413952631112389765.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153981

/-! ## A153981.P8945687476767154746

`36*A000045(2*n+1)-4`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153981

/-- `36*A000045(2*n+1)-4` -/
def P8945687476767154746.Spec : Prop :=
  ∀ n, P8945687476767154746.a n = A153981 n

theorem P8945687476767154746.correct : P8945687476767154746.Spec := by
  intro n
  simp only [A153981]

end A153981

/-! ## A153981.P2567558155655525082

`2*(A022352(2*n+1)-2)`
-/

namespace A153981.P2567558155655525082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A022352 (2 * n + 1) - 2)

end

end A153981.P2567558155655525082

namespace A153981

/-- `2*(A022352(2*n+1)-2)` -/
def P2567558155655525082.Spec : Prop :=
  ∀ n, P2567558155655525082.a n = A153981 n

/-- Found by the tactic `unfold_references`. -/
theorem P2567558155655525082.correct : P2567558155655525082.Spec := by
  intro n
  simp only [A153981, Nat.add_sub_cancel, A153981.P2567558155655525082.a, A153981.P8945687476767154746.a, A000045, A000045.P11838749114346432762.a, A022352, A022352.P10895253600584194026.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153981

/-! ## A153981.P884978687982308234

`12*A022086(2*n+1)-4`
-/

namespace A153981.P884978687982308234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A022086 (2 * n + 1) - 4

end

end A153981.P884978687982308234

namespace A153981

/-- `12*A022086(2*n+1)-4` -/
def P884978687982308234.Spec : Prop :=
  ∀ n, P884978687982308234.a n = A153981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P884978687982308234.correct : P884978687982308234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153981] [A153981.P884978687982308234.a, A153981.P8945687476767154746.a] [A000045, A000045.P11838749114346432762.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A153981

/-! ## A153981.P4741326631671683102

`4*(Δ[9*A000045(2*n)]-1)`
-/

namespace A153981.P4741326631671683102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A000045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (f1 (n + 1) - f1 n - 1)

end

end A153981.P4741326631671683102

namespace A153981

/-- `4*(Δ[9*A000045(2*n)]-1)` -/
def P4741326631671683102.Spec : Prop :=
  ∀ n, P4741326631671683102.a n = A153981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4741326631671683102.correct : P4741326631671683102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153981] [A153981.P4741326631671683102.f1, A153981.P4741326631671683102.a, A153981.P8945687476767154746.a] [A000045, A000045.P11838749114346432762.a]

end A153981

/-! ## A153981.P11006316174506034977

`2*(A155110(n)+A153388(n))`
-/

namespace A153981.P11006316174506034977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A155110 n + A153388 n)

end

end A153981.P11006316174506034977

namespace A153981

/-- `2*(A155110(n)+A153388(n))` -/
def P11006316174506034977.Spec : Prop :=
  ∀ n, P11006316174506034977.a n = A153981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11006316174506034977.correct : P11006316174506034977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153981] [A153981.P11006316174506034977.a, A153981.P8945687476767154746.a] [A000045, A000045.P11838749114346432762.a, A153388, A153388.P14020568489704575440.a, A155110, A155110.P4227014663594105038.a, A001519, A001519.P3024448327137573148.a]

end A153981

/-! ## A153981.P9157568517150732290

`A153819(A005843(n)/2)+A153819(n)`
-/

namespace A153981.P9157568517150732290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153819 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A153819 n

end

end A153981.P9157568517150732290

namespace A153981

/-- `A153819(A005843(n)/2)+A153819(n)` -/
def P9157568517150732290.Spec : Prop :=
  ∀ n, P9157568517150732290.a n = A153981 n

end A153981

/-! ## A153981.P320277200922241515

`A153819(n)+A153873(n)+A153873(n)`
-/

namespace A153981.P320277200922241515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153819 n + (A153873 n + A153873 n)

end

end A153981.P320277200922241515

namespace A153981

/-- `A153819(n)+A153873(n)+A153873(n)` -/
def P320277200922241515.Spec : Prop :=
  ∀ n, P320277200922241515.a n = A153981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P320277200922241515.correct : P320277200922241515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153981] [A153981.P320277200922241515.a, A153981.P8945687476767154746.a] [A000045, A000045.P11838749114346432762.a, A153819, A153819.P10153525068020778191.a, A153873, A153873.P2413952631112389765.a]

end A153981

/-! ## A153981.P8922509962631593441

`A153819(A005843(n)-n)+A153819(n)`
-/

namespace A153981.P8922509962631593441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153819 (A005843 n - (n : ℤ)).toNat + A153819 n

end

end A153981.P8922509962631593441

namespace A153981

/-- `A153819(A005843(n)-n)+A153819(n)` -/
def P8922509962631593441.Spec : Prop :=
  ∀ n, P8922509962631593441.a n = A153981 n

end A153981

/-! ## A153981.P2841948903250320296

`A153819(n)²/A153873(n)`
-/

namespace A153981.P2841948903250320296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153819 n ^ 2 : ℚ) / (A153873 n : ℚ)

end

end A153981.P2841948903250320296

namespace A153981

/-- `A153819(n)²/A153873(n)` -/
def P2841948903250320296.Spec : Prop :=
  ∀ n, P2841948903250320296.a n = (A153981 n : ℚ)

end A153981

/-!
# A153982: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with every one adjacent to exactly 1 other one.

The programs for A153982, there is no canonical definition to state claims against.
-/

/-! ## A153982.P7500527337155137433

`A332073(A072168(n))`
-/

namespace A153982.P7500527337155137433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332073 (A072168 n).toNat

end

end A153982.P7500527337155137433

/-! ## A153982.P17688522620791660872

`A143999(or(7, A135582(n)))`
-/

namespace A153982.P17688522620791660872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143999 (Int.lor 7 (A135582 n)).toNat

end

end A153982.P17688522620791660872

/-! ## A153982.P4848033910910886335

`A025452(or(12, A077291(n)))`
-/

namespace A153982.P4848033910910886335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 (Int.lor 12 (A077291 n)).toNat

end

end A153982.P4848033910910886335

/-! ## A153982.P5230232493470392764

`row(A109613(col(A059849(n))))`
-/

namespace A153982.P5230232493470392764
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A109613 (SequenceMachineLib.triCol (A059849 n).toNat)).toNat

end

end A153982.P5230232493470392764

/-! ## A153982.P1798033776604684253

`A324078(∑[A324065(n)]+2)`
-/

namespace A153982.P1798033776604684253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324078 (∑ j ∈ Finset.range (n + 1), f1 j + 2).toNat

end

end A153982.P1798033776604684253

/-!
# A153985: Number of planar n X n X n binary triangular grids with every one adjacent to exactly 1 other one.

The programs for A153985, there is no canonical definition to state claims against.
-/

/-! ## A153985.P47466479731527982

`A327146(n)+floor(10^(n/5))²`
-/

namespace A153985.P47466479731527982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327146 n + ⌊(10 : ℝ) ^ ((n : ℚ) / 5 : ℝ)⌋ ^ 2

end

end A153985.P47466479731527982

/-! ## A153985.P4735196845917188946

`A071068(A100404(n))+n`
-/

namespace A153985.P4735196845917188946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071068 (A100404 n).toNat + (n : ℤ)

end

end A153985.P4735196845917188946

/-!
# A153986: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with every one adjacent to exactly 2 other ones.

The programs for A153986, there is no canonical definition to state claims against.
-/

/-! ## A153986.P10454310390273160455

`A211990(∑[a(n-2)+10])` with `a(0)=2, a(1)=0, a(2)=1, a(3)=4, a(4)=0, a(5)=2`
-/

namespace A153986.P10454310390273160455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 1, 4, 0, 2] fun n f1 =>
  f1 (n - 2) + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211990 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A153986.P10454310390273160455

/-! ## A153986.P3629074902198694810

`A360106(A374678(n))`
-/

namespace A153986.P3629074902198694810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360106 (A374678 n).toNat

end

end A153986.P3629074902198694810

/-! ## A153986.P10801929735582473992

`A105224(∑[∑[A105236(n+3)]])`
-/

namespace A153986.P10801929735582473992
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105236 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105224 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A153986.P10801929735582473992

/-! ## A153986.P5384042547292303385

`A254573(or(A057405(n), A287280(n)))`
-/

namespace A153986.P5384042547292303385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254573 (Int.lor (A057405 n) (A287280 n)).toNat

end

end A153986.P5384042547292303385

/-! ## A153986.P18004232549514281694

`A173126(n)+A088192(A120832(n+1))`
-/

namespace A153986.P18004232549514281694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173126 n + A088192 (A120832 (n + 1)).toNat

end

end A153986.P18004232549514281694

/-!
# A153989: Number of planar n X n X n binary triangular grids with every one adjacent to exactly 2 other ones.

The programs for A153989, there is no canonical definition to state claims against.
-/

/-! ## A153989.P15930857715207246225

`A262626(n+1)+A054404(n!)`
-/

namespace A153989.P15930857715207246225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262626 (n + 1) + A054404 (Nat.factorial n)

end

end A153989.P15930857715207246225

/-! ## A153989.P15593813141477656918

`A038722(A111363(a(n-1))+1)-1` with `a(0)=1, a(1)=1`
-/

namespace A153989.P15593813141477656918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A038722 (A111363 (a (n - 1)).toNat + 1).toNat - 1

end

end A153989.P15593813141477656918

/-! ## A153989.P13226361153317946743

`A031346(A120088(n))+A000166(n)`
-/

namespace A153989.P13226361153317946743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 (A120088 n).toNat + A000166 n

end

end A153989.P13226361153317946743

/-!
# A153990: Period 6: repeat [1, 2, 5, 4, 7, 8].

The programs for A153990, the canonical program `A153990.P8826007654690186034` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153990 has offset 0).

The definition of A153990 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A153990.anchor (n : ℕ) : A153990 n = (([1, 2, 5, 4, 7, 8].getD (n % 6) 0 : ℕ) : ℤ)` in `Proof.A153.A153990`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153990.P8826007654690186034

`a(n-6)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=4, a(4)=7, a(5)=8`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153990

/-- `a(n-6)` -/
def P8826007654690186034.Spec : Prop :=
  ∀ n, (P8826007654690186034.a n : ℤ) = A153990 n

theorem P8826007654690186034.correct : P8826007654690186034.Spec := by
  intro n
  simp only [A153990]

end A153990

/-!
# A153991: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with no more than 10 ones in any 5 X 5 X 5 subtriangle.

The programs for A153991, there is no canonical definition to state claims against.
-/

/-! ## A153991.P12713837716814179282

`A379047(A227616(n))`
-/

namespace A153991.P12713837716814179282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379047 (A227616 n).toNat

end

end A153991.P12713837716814179282

/-! ## A153991.P9516410664817520130

`A182972(A088716(n))+round(2^n/3)`
-/

namespace A153991.P9516410664817520130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182972 (A088716 n).toNat + SequenceMachineLib.roundAway ((2 ^ n : ℚ) / 3)

end

end A153991.P9516410664817520130

/-! ## A153991.P7726718997413615181

`A054240(A339781(n)+A078937(n))`
-/

namespace A153991.P7726718997413615181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054240 (A339781 n + A078937 n).toNat

end

end A153991.P7726718997413615181

/-!
# A153992: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 10 ones in any 5 X 5 X 5 subtriangle.

The programs for A153992, there is no canonical definition to state claims against.
-/

/-! ## A153992.P7708887337034328103

`A364346(or(xor(n, n+1)+1, ∑[n]+n²))`
-/

namespace A153992.P7708887337034328103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364346 (Nat.lor (Nat.xor n (n + 1) + 1) (∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2))

end

end A153992.P7708887337034328103

/-! ## A153992.P223311987623568206

`A354220(A004645(n))`
-/

namespace A153992.P223311987623568206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354220 (A004645 n).toNat

end

end A153992.P223311987623568206

/-!
# A153994: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with no more than 11 ones in any 5 X 5 X 5 subtriangle.

The programs for A153994, there is no canonical definition to state claims against.
-/

/-! ## A153994.P16177824896994106320

`A086415(A343350(n)+n+2)`
-/

namespace A153994.P16177824896994106320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086415 (A343350 n + (n + 2 : ℤ)).toNat

end

end A153994.P16177824896994106320

/-! ## A153994.P12049700932350596223

`A081857(n)+A040324(A273398(n))`
-/

namespace A153994.P12049700932350596223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081857 n + A040324 (A273398 n).toNat

end

end A153994.P12049700932350596223

/-! ## A153994.P734227065643590762

`A180227(A285361(n)+A115075(n+1))`
-/

namespace A153994.P734227065643590762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180227 (A285361 n + A115075 (n + 1)).toNat

end

end A153994.P734227065643590762

/-!
# A153995: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 11 ones in any 5 X 5 X 5 subtriangle.

The programs for A153995, there is no canonical definition to state claims against.
-/

/-! ## A153995.P14371853793636169860

`A323902(A000045(3*n+1))+A124562(n)`
-/

namespace A153995.P14371853793636169860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323902 (A000045 (3 * n + 1)).toNat + A124562 n

end

end A153995.P14371853793636169860

/-! ## A153995.P2833121425942441265

`record[A000005(n!)*∏{e}[n+1, 2^#]]`
-/

namespace A153995.P2833121425942441265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.factorial n) * ((∏ p ∈ Nat.primeFactors (f2 n), 2 ^ Nat.factorization (f2 n) p : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153995.P2833121425942441265

/-!
# A153996: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 11 ones in any 5 X 5 X 5 subtriangle.

The programs for A153996, there is no canonical definition to state claims against.
-/

/-! ## A153996.P12486080390392809321

`A317840(A218552(xor(1, p?[2*n+1])/2))+1`
-/

namespace A153996.P12486080390392809321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317840 (A218552 (SequenceMachineLib.roundAway ((Nat.xor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) : ℚ) / 2)).toNat).toNat + 1

end

end A153996.P12486080390392809321

/-!
# A153997: Number of planar n X n X n binary triangular grids symmetric under 120 degree rotation with no more than 12 ones in any 5 X 5 X 5 subtriangle.

The programs for A153997, there is no canonical definition to state claims against.
-/

/-! ## A153997.P11187194653584628231

`A238890(A150699(n))`
-/

namespace A153997.P11187194653584628231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238890 (A150699 n).toNat

end

end A153997.P11187194653584628231

/-! ## A153997.P17516296274920604920

`A172471(A109529(∑[n]))`
-/

namespace A153997.P17516296274920604920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A109529 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A153997.P17516296274920604920

/-! ## A153997.P16396452221150994910

`A002850(A002872(n)+A002783(n))`
-/

namespace A153997.P16396452221150994910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002850 (A002872 n + A002783 n).toNat

end

end A153997.P16396452221150994910

/-!
# A153998: Number of planar n X n X n binary triangular grids with mirror symmetry about one altitude with no more than 12 ones in any 5 X 5 X 5 subtriangle.

The programs for A153998, there is no canonical definition to state claims against.
-/

/-! ## A153998.P84425983772997613

`A333778(∑[A214899(n)])`
-/

namespace A153998.P84425983772997613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214899 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333778 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A153998.P84425983772997613

/-!
# A153999: Number of planar n X n X n binary triangular grids symmetric both under 120 degree rotation and reflection with no more than 12 ones in any 5 X 5 X 5 subtriangle.

The programs for A153999, there is no canonical definition to state claims against.
-/

/-! ## A153999.P16370614903910325341

`A172471(C(A333147(n+2), n))`
-/

namespace A153999.P16370614903910325341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (Nat.choose (A333147 (n + 2)).toNat n)

end

end A153999.P16370614903910325341

/-! ## A153999.P10475450568807961429

`A316706(n)+A074206(A002002(n))`
-/

namespace A153999.P10475450568807961429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316706 n + A074206 (A002002 n).toNat

end

end A153999.P10475450568807961429

/-! ## A153999.P4740234821383078401

`A120126(A093919(n+1)+A088812(n))`
-/

namespace A153999.P4740234821383078401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120126 (A093919 (n + 1) + A088812 n).toNat

end

end A153999.P4740234821383078401

